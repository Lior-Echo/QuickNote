# -*- coding: utf-8 -*-
"""随手记 - 临时笔记

功能：
  - 多篇笔记，标签切换
  - 自动保存（打字停 0.8 秒后写入）
  - 拖到屏幕边缘吸附，鼠标移开自动收纳，碰屏幕边缘再滑出
  - 系统托盘 / 开机自启（可开关）
  - 数据全部本地保存
"""
import json
import os
import sys
import time
import math
import ctypes
import threading
import datetime
import tkinter as tk
from tkinter import font as tkfont

try:
    import pystray
    from PIL import Image
    HAS_TRAY = True
except Exception:
    HAS_TRAY = False

# ---------- 路径 ----------
if getattr(sys, "frozen", False):
    BASE = os.path.dirname(sys.executable)
else:
    BASE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(BASE, "notes.json")
SETTINGS = os.path.join(BASE, "settings.json")
ICON = os.path.join(BASE, "quicknote.ico")
SHOW_FLAG = os.path.join(BASE, "_show.flag")

APP_NAME = "QuickNote"
RUN_KEY = r"Software\Microsoft\Windows\CurrentVersion\Run"
MUTEX_NAME = "Local\\DSH_QuickNote"

# ---------- 配色 ----------
BG = "#fbf6ea"
HEAD = "#f4ecd8"
CARD = "#ffffff"
LINE = "#e8dfca"
FG = "#33312c"
MUTED = "#9a948a"
ACCENT = "#d98e2b"
TITLE_BG = "#2f3542"

FONT = "Microsoft YaHei"
MONO = "Consolas"
WEEK = ["周一", "周二", "周三", "周四", "周五", "周六", "周日"]

WIDTH = 520
MIN_W = 380
MIN_H = 430
DEFAULT_H = 620

EDGE_SNAP = 3
SNAP_DIST = 24      # 松手时离边缘多近就吸附（逻辑像素，会按 DPI 放大）
EDGE_STRIP = 0
HIDE_DELAY = 500
TYPO_GUARD = 2500

FRAME_MS = 8
POLL_MS = 90
SAVE_DELAY = 800


def pick_font():
    """挑一个可用的中文字体（微软雅黑优先）"""
    try:
        import tkinter.font as _tkf
        fams = set(_tkf.families())
        for name in ("Microsoft YaHei", "微软雅黑", "Microsoft YaHei UI",
                     "SimHei", "黑体", "Microsoft JhengHei"):
            if name in fams:
                return name
    except Exception:
        pass
    return "Microsoft YaHei"


class RECT(ctypes.Structure):
    _fields_ = [("left", ctypes.c_long), ("top", ctypes.c_long),
                ("right", ctypes.c_long), ("bottom", ctypes.c_long)]


class MONITORINFO(ctypes.Structure):
    _fields_ = [("cbSize", ctypes.c_ulong),
                ("rcMonitor", RECT),
                ("rcWork", RECT),
                ("dwFlags", ctypes.c_ulong)]


def monitor_bounds(hwnd):
    """窗口所在显示器的范围 (left, top, right, bottom)；多显示器各自算"""
    try:
        u = ctypes.windll.user32
        hmon = u.MonitorFromWindow(hwnd, 2)      # MONITOR_DEFAULTTONEAREST
        mi = MONITORINFO()
        mi.cbSize = ctypes.sizeof(MONITORINFO)
        if u.GetMonitorInfoW(hmon, ctypes.byref(mi)):
            r = mi.rcMonitor
            return r.left, r.top, r.right, r.bottom
    except Exception:
        pass
    return None


def dpi_scale(hwnd):
    """当前窗口所在显示器的缩放比例（100% = 1.0）"""
    try:
        d = ctypes.windll.user32.GetDpiForWindow(hwnd)
        if d:
            return max(1.0, d / 96.0)
    except Exception:
        pass
    return 1.0




def outer_rect(hwnd):
    if not hwnd:
        return None
    try:
        r = RECT()
        if ctypes.windll.user32.GetWindowRect(hwnd, ctypes.byref(r)):
            return r.left, r.top, r.right - r.left, r.bottom - r.top
    except Exception:
        pass
    return None


def foreground_fullscreen(own_hwnd):
    """前台窗口是不是全屏应用（任务栏都被盖住，且不是最大化）"""
    try:
        u = ctypes.windll.user32
        fg = u.GetForegroundWindow()
        if not fg or fg == own_hwnd:
            return False
        style = u.GetWindowLongW(fg, -16) & 0xFFFFFFFF
        if style & 0x01000000:
            return False
        ex = u.GetWindowLongW(fg, -20) & 0xFFFFFFFF
        if ex & (0x00000080 | 0x00200000 | 0x00000008):
            return False
        if not u.IsWindowVisible(fg):
            return False
        r = RECT()
        if not u.GetWindowRect(fg, ctypes.byref(r)):
            return False
        sw = u.GetSystemMetrics(0)
        sh = u.GetSystemMetrics(1)
        return (r.left <= 2 and r.top <= 2 and
                r.right >= sw - 2 and r.bottom >= sh - 2)
    except Exception:
        return False


def today():
    return datetime.date.today()


def now_stamp():
    return datetime.datetime.now().strftime("%Y-%m-%d %H:%M")


class NoteApp:
    def __init__(self, root):
        global FONT
        FONT = pick_font()
        self.root = root
        self.data = self.load()
        self.settings = self.load_settings()
        self.cur = 0
        self.notes = self.data.get("notes") or []
        if not self.notes:
            self.notes = [{"text": "", "updated": now_stamp()}]
        try:
            self.cur = int(self.data.get("current", 0))
        except Exception:
            self.cur = 0
        if not (0 <= self.cur < len(self.notes)):
            self.cur = 0

        try:
            w = int(self.settings.get("width", WIDTH))
        except Exception:
            w = WIDTH
        try:
            h = int(self.settings.get("height", DEFAULT_H))
        except Exception:
            h = DEFAULT_H
        # 夹到当前主显示器范围内（换到小屏也不会超出去）
        sw = root.winfo_screenwidth()
        sh = root.winfo_screenheight()
        w = max(MIN_W, min(w, sw - 40))
        h = max(MIN_H, min(h, sh - 80))

        try:
            px = int(self.settings.get("x", -1))
            py = int(self.settings.get("y", -1))
        except Exception:
            px = py = -1
        # 位置也要保证在当前屏幕里（换电脑后旧坐标可能越界）
        px = max(0, min(px, max(0, sw - w)))
        py = max(0, min(py, max(0, sh - h)))
        if px <= 0 and py <= 0:
            px = max(20, (sw - w) // 2)
            py = 110

        root.title("随手记")
        try:
            root.overrideredirect(True)
        except Exception:
            pass
        try:
            root.iconbitmap(ICON)
        except Exception:
            pass
        root.geometry("%dx%d+%d+%d" % (w, h, px, py))
        root.resizable(True, True)
        root.minsize(MIN_W, MIN_H)
        root.configure(bg=BG)
        root.protocol("WM_DELETE_WINDOW", self.on_close)

        self.dock = None
        self.hidden = False
        self.animating = False
        self.hide_job = None
        self.save_job = None
        self.size_job = None
        self.resize_start = None
        self.last_key = 0
        self.in_tray = False
        self.tray = None
        self.tray_thread = None
        self.settings_win = None
        self.pending = None
        self.dirty = False
        self.loading = False
        self._last_tab_title = ""

        # 编辑器字体（可调）
        try:
            self.font_size = int(self.settings.get("font_size", 10))
        except Exception:
            self.font_size = 10
        self.font_size = max(8, min(self.font_size, 24))
        self.editor_font = tkfont.Font(family=FONT, size=self.font_size)
        self.font_lbl = None

        # ---------- 自绘标题栏 ----------
        tbar = tk.Frame(root, bg=TITLE_BG, height=30)
        tbar.pack(fill="x")
        tbar.pack_propagate(False)

        try:
            from PIL import ImageTk
            _im = Image.open(ICON).resize((18, 18))
            self.tkicon = ImageTk.PhotoImage(_im)
            tk.Label(tbar, image=self.tkicon, bg=TITLE_BG).pack(side="left", padx=(8, 6))
        except Exception:
            self.tkicon = None

        self.ttl = tk.Label(tbar, text="随手记", bg=TITLE_BG, fg="#ffffff",
                            font=(FONT, 9))
        self.ttl.pack(side="left")

        close_btn = tk.Label(tbar, text="\u2715", bg=TITLE_BG, fg="#ffffff",
                             font=(FONT, 10), padx=12, cursor="hand2")
        close_btn.pack(side="right", fill="y")
        close_btn.bind("<Button-1>", lambda e: self.on_close())
        close_btn.bind("<Enter>", lambda e: close_btn.configure(bg="#c0392b"))
        close_btn.bind("<Leave>", lambda e: close_btn.configure(bg=TITLE_BG))

        min_btn = tk.Label(tbar, text="\u2014", bg=TITLE_BG, fg="#ffffff",
                           font=(FONT, 10), padx=12, cursor="hand2")
        min_btn.pack(side="right", fill="y")
        min_btn.bind("<Button-1>", lambda e: self.minimize())
        min_btn.bind("<Enter>", lambda e: min_btn.configure(bg="#4a5366"))
        min_btn.bind("<Leave>", lambda e: min_btn.configure(bg=TITLE_BG))

        for w in (tbar, self.ttl):
            w.bind("<ButtonPress-1>", self.tbar_press)
            w.bind("<B1-Motion>", self.tbar_move)
            w.bind("<ButtonRelease-1>", self.tbar_release)

        # ---------- 顶部 ----------
        head = tk.Frame(root, bg=HEAD)
        head.pack(fill="x")

        self.gear = tk.Label(head, text="\u2699", bg=HEAD, fg=MUTED,
                             font=(FONT, 12), cursor="hand2")
        self.gear.pack(side="left", padx=(10, 0), pady=8)
        self.gear.bind("<Button-1>", lambda e: self.open_settings())

        self.date_lbl = tk.Label(head, text="", bg=HEAD, fg=FG, font=(FONT, 10, "bold"))
        self.date_lbl.pack(side="left", padx=(8, 0), pady=8)
        self.week_lbl = tk.Label(head, text="", bg=HEAD, fg=MUTED, font=(FONT, 9))
        self.week_lbl.pack(side="right", padx=14)

        for w in (head, self.date_lbl, self.week_lbl):
            w.bind("<Double-Button-1>", self.dock_top)

        # ---------- 笔记标签 ----------
        self.tabs = tk.Frame(root, bg=BG)
        self.tabs.pack(fill="x", padx=10, pady=(8, 2))

        self.add_btn = tk.Label(self.tabs, text="+", bg=BG, fg=ACCENT,
                                font=(FONT, 12, "bold"), cursor="hand2", padx=4)
        self.add_btn.pack(side="right", padx=(4, 0))
        self.add_btn.bind("<Button-1>", lambda e: self.new_note())

        self.tab_canvas = tk.Canvas(self.tabs, bg=BG, height=30,
                                    highlightthickness=0, bd=0)
        self.tab_canvas.pack(side="left", fill="x", expand=True)

        self.tab_inner = tk.Frame(self.tab_canvas, bg=BG)
        self.tab_canvas.create_window((0, 0), window=self.tab_inner, anchor="nw")
        self.tab_inner.bind("<Configure>", lambda e: self.tab_canvas.configure(
            scrollregion=self.tab_canvas.bbox("all")))
        for seq in ("<MouseWheel>", "<Shift-MouseWheel>"):
            self.tab_canvas.bind(seq, self.on_tab_wheel)
            self.tab_inner.bind(seq, self.on_tab_wheel)

        # ---------- 底部 ----------
        self.grip = tk.Frame(root, bg=LINE, height=9, cursor="sb_v_double_arrow")
        self.grip.pack(side="bottom", fill="x")
        self.grip.pack_propagate(False)
        self.grip.bind("<ButtonPress-1>", self.resize_begin)
        self.grip.bind("<B1-Motion>", self.resize_move)
        self.grip.bind("<ButtonRelease-1>", self.resize_end)

        bottom = tk.Frame(root, bg=HEAD)
        bottom.pack(side="bottom", fill="x")
        self.count_lbl = tk.Label(bottom, text="", bg=HEAD, fg=MUTED, font=(FONT, 8))
        self.count_lbl.pack(side="left", padx=10, pady=6)
        self.state_lbl = tk.Label(bottom, text="", bg=HEAD, fg=MUTED, font=(FONT, 8))
        self.state_lbl.pack(side="right", padx=10)

        # ---------- 编辑区 ----------
        body = tk.Frame(root, bg=BG)
        body.pack(fill="both", expand=True, padx=10, pady=(2, 4))

        self.text = tk.Text(
            body, bg=CARD, fg=FG, insertbackground=FG, relief="flat",
            font=self.editor_font, wrap="word", undo=True,
            padx=12, pady=10, spacing1=2, spacing3=4,
            highlightthickness=1, highlightbackground=LINE,
            highlightcolor=ACCENT,
        )
        self.scroll = tk.Scrollbar(body, command=self.text.yview, width=10,
                                   bg=BG, troughcolor=BG, relief="flat",
                                   activebackground=LINE)
        self.text.configure(yscrollcommand=self.scroll.set)
        self.scroll.pack(side="right", fill="y")
        self.text.pack(side="left", fill="both", expand=True)

        # 右下角缩放角
        self.corner = tk.Frame(root, bg=BG, width=16, height=16,
                               cursor="size_nw_se")
        self.corner.place(relx=1.0, rely=1.0, anchor="se")
        self.corner.lift()
        self.corner.bind("<ButtonPress-1>", self.corner_press)
        self.corner.bind("<B1-Motion>", self.corner_move)
        self.corner.bind("<ButtonRelease-1>", self.corner_release)
        self.corner_start = None
        self.drag_off = None
        self.armed = False

        self.text.bind("<<Modified>>", self.on_modified)
        self.text.bind("<KeyRelease>", self.on_key)
        self.text.bind("<<Paste>>", lambda e: self.on_key())
        self.text.bind("<Control-z>", lambda e: (self.root.after(30, self.on_key), None)[1])
        self.text.bind("<MouseWheel>", self.on_text_wheel)
        self.text.bind("<Control-s>", lambda e: (self.save_now(), "break")[1])
        self.text.bind("<Control-plus>", lambda e: (self.bump_font(1), "break")[1])
        self.text.bind("<Control-equal>", lambda e: (self.bump_font(1), "break")[1])
        self.text.bind("<Control-minus>", lambda e: (self.bump_font(-1), "break")[1])
        self.text.bind("<Control-n>", lambda e: (self.new_note(), "break")[1])

        self.render_tabs()
        self.load_current()
        self.tick()

        root.bind("<Map>", self.on_map, add="+")
        root.bind("<Configure>", self.on_configure, add="+")
        root.bind("<ButtonRelease-1>", self.on_release, add="+")
        root.bind("<Button-1>", self.on_click, add="+")

        if HAS_TRAY and self.settings.get("tray", True):
            self.start_tray()

        self.root.after(1000, lambda: setattr(self, "armed", True))
        self.root.after(250, self.remove_maximize)
        self.root.after(300, self.apply_taskbar_visibility)
        if self.autostart_enabled():
            self.set_autostart(True)

        self.watch()

    # ================= 数据 =================
    def load(self):
        try:
            with open(DATA, "r", encoding="utf-8") as f:
                d = json.load(f)
            if isinstance(d, dict):
                return d
        except Exception:
            pass
        return {}

    def save_data(self):
        """原子写入：先写临时文件再替换，断电也不会写坏 notes.json"""
        try:
            self.notes[self.cur]["updated"] = now_stamp()
        except Exception:
            pass
        tmp = DATA + ".tmp"
        try:
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump({"notes": self.notes, "current": self.cur},
                          f, ensure_ascii=False, indent=2)
                f.flush()
                try:
                    os.fsync(f.fileno())
                except Exception:
                    pass
            os.replace(tmp, DATA)
            self.dirty = False
        except Exception:
            pass

    def load_settings(self):
        try:
            with open(SETTINGS, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            return {}

    def save_settings(self):
        try:
            with open(SETTINGS, "w", encoding="utf-8") as f:
                json.dump(self.settings, f, ensure_ascii=False, indent=2)
        except Exception:
            pass

    def note_title(self, i):
        """只用你自己起的名字；没起就显示「未命名」，绝不再从正文自动生成"""
        n = self.notes[i]
        t = (n.get("title") or "").strip()
        return t[:12] if t else "未命名"

    def set_font_size(self, size):
        self.font_size = max(8, min(int(size), 24))
        try:
            self.editor_font.configure(size=self.font_size)
        except Exception:
            pass
        self.settings["font_size"] = self.font_size
        self.save_settings()
        try:
            if self.font_lbl and self.font_lbl.winfo_exists():
                self.font_lbl.config(text=str(self.font_size))
        except Exception:
            pass

    def bump_font(self, step):
        self.set_font_size(self.font_size + step)

    def on_text_wheel(self, event):
        """按住 Ctrl 滚轮调字号；平时滚轮是滚动内容"""
        try:
            if event.state & 0x0004:      # Control
                self.bump_font(1 if event.delta > 0 else -1)
                return "break"
        except Exception:
            pass
        return None

    def on_tab_wheel(self, event):
        try:
            step = -1 if event.delta > 0 else 1
            self.tab_canvas.xview_scroll(step, "units")
        except Exception:
            pass
        return "break"

    def ensure_visible(self):
        """把当前选中的标签滚到可见位置"""
        try:
            self.tab_canvas.update_idletasks()
            chips = self.tab_inner.winfo_children()
            if not (0 <= self.cur < len(chips)):
                return
            chip = chips[self.cur]
            total = max(1, self.tab_inner.winfo_width())
            cw = max(1, self.tab_canvas.winfo_width())
            if total <= cw:
                self.tab_canvas.xview_moveto(0)
                return
            x0, x1 = self.tab_canvas.xview()
            left, right = x0 * total, x1 * total
            cx, cwid = chip.winfo_x(), chip.winfo_width()
            if cx < left:
                self.tab_canvas.xview_moveto(max(0.0, (cx - 8) / total))
            elif cx + cwid > right:
                self.tab_canvas.xview_moveto(min(1.0, max(0.0, (cx + cwid + 8 - cw) / total)))
        except Exception:
            pass

    def chip_menu(self, event, i):
        m = tk.Menu(self.root, tearoff=0, bg=CARD, fg=FG, font=(FONT, 9),
                    activebackground=HEAD, activeforeground=FG, bd=0,
                    relief="flat")
        m.add_command(label="重命名", command=lambda: self.rename_note(i))
        m.add_command(label="删除", command=lambda: self.delete_note(i))
        try:
            m.tk_popup(event.x_root, event.y_root)
        finally:
            try:
                m.grab_release()
            except Exception:
                pass

    def rename_note(self, i):
        cur = self.note_title(i)
        win = tk.Toplevel(self.root)
        win.title("重命名")
        win.configure(bg=BG)
        win.resizable(False, False)
        win.attributes("-topmost", True)

        tk.Label(win, text="笔记名称", bg=BG, fg=MUTED,
                 font=(FONT, 8)).pack(anchor="w", padx=16, pady=(12, 4))

        ent = tk.Entry(win, bg=CARD, fg=FG, insertbackground=FG, relief="flat",
                       font=(FONT, 10), highlightthickness=1,
                       highlightbackground=LINE, highlightcolor=ACCENT, width=24)
        ent.pack(padx=16, ipady=5, fill="x")
        ent.insert(0, "" if cur == "未命名" else cur)
        ent.select_range(0, "end")
        ent.focus_set()

        row = tk.Frame(win, bg=BG)
        row.pack(fill="x", padx=16, pady=(10, 12))

        def do(event=None):
            name = ent.get().strip()
            if name:
                self.notes[i]["title"] = name
                self.save_data()
                self.render_tabs()
            win.destroy()

        tk.Button(row, text="保存", command=do, bg=ACCENT, fg="#ffffff",
                  relief="flat", font=(FONT, 9), width=7, cursor="hand2",
                  activebackground="#e8a444").pack(side="right")
        tk.Button(row, text="取消", command=win.destroy, bg=CARD, fg=FG,
                  relief="flat", font=(FONT, 9), width=6, cursor="hand2",
                  activebackground=LINE).pack(side="right", padx=(0, 6))

        ent.bind("<Return>", do)
        ent.bind("<Escape>", lambda e: win.destroy())

        win.update_idletasks()
        w = max(300, win.winfo_reqwidth())
        h = win.winfo_reqheight()
        win.geometry("%dx%d+%d+%d" % (w, h,
                                      self.root.winfo_x() + (self.root.winfo_width() - w) // 2,
                                      self.root.winfo_y() + 90))

    def render_tabs(self):
        for w in self.tab_inner.winfo_children():
            w.destroy()

        for i in range(len(self.notes)):
            active = (i == self.cur)
            chip = tk.Label(
                self.tab_inner, text=self.note_title(i),
                bg=(CARD if active else HEAD),
                fg=(FG if active else MUTED),
                font=(FONT, 9, "bold" if active else "normal"),
                padx=8, pady=3, cursor="hand2",
                highlightthickness=1,
                highlightbackground=(LINE if active else BG),
            )
            chip.pack(side="left", padx=(0, 4))
            chip.bind("<Button-1>", lambda e, i=i: self.switch_note(i))
            chip.bind("<Button-2>", lambda e, i=i: self.chip_menu(e, i))
            chip.bind("<Button-3>", lambda e, i=i: self.chip_menu(e, i))
            for seq in ("<MouseWheel>", "<Shift-MouseWheel>"):
                chip.bind(seq, self.on_tab_wheel)
        self.tab_canvas.configure(scrollregion=self.tab_canvas.bbox("all"))
        try:
            self._last_tab_title = self.note_title(self.cur)
        except Exception:
            pass
        self.root.after(30, self.ensure_visible)

    def load_current(self):
        try:
            text = self.notes[self.cur].get("text", "")
        except Exception:
            text = ""
        self.loading = True
        try:
            self.text.delete("1.0", "end")
            self.text.insert("1.0", text)
            self.text.edit_reset()
            self.text.edit_modified(False)
        finally:
            self.loading = False
        self.update_count()
        self.state_lbl.config(text="")

    def switch_note(self, i):
        if i == self.cur:
            return
        self.save_now()
        self.cur = i
        self.load_current()
        self.render_tabs()
        self.ensure_visible()
        self.save_data()
        self.text.focus_set()

    def new_note(self):
        self.save_now()
        self.notes.append({"text": "", "updated": now_stamp()})
        self.cur = len(self.notes) - 1
        self.load_current()
        self.render_tabs()
        self.ensure_visible()
        self.save_data()
        self.text.focus_set()

    def delete_note(self, i):
        if len(self.notes) <= 1:
            self.state_lbl.config(text="至少留一篇")
            self.root.after(1500, lambda: self.state_lbl.config(text=""))
            return
        win = tk.Toplevel(self.root)
        win.title("删除")
        win.configure(bg=BG)
        win.resizable(False, False)
        win.attributes("-topmost", True)
        tk.Label(win, text="删除「%s」？" % self.note_title(i), bg=BG, fg=FG,
                 font=(FONT, 10)).pack(padx=20, pady=(16, 10))

        row = tk.Frame(win, bg=BG)
        row.pack(pady=(0, 14))

        def do():
            del self.notes[i]
            if self.cur >= len(self.notes):
                self.cur = len(self.notes) - 1
            self.load_current()
            self.render_tabs()
            self.save_data()
            win.destroy()

        tk.Button(row, text="删除", command=do, bg="#c0392b", fg="#fff",
                  relief="flat", font=(FONT, 9), padx=14, cursor="hand2").pack(side="left", padx=4)
        tk.Button(row, text="取消", command=win.destroy, bg=CARD, fg=FG,
                  relief="flat", font=(FONT, 9), padx=14, cursor="hand2").pack(side="left", padx=4)

        win.update_idletasks()
        w = win.winfo_reqwidth()
        h = win.winfo_reqheight()
        win.geometry("%dx%d+%d+%d" % (w, h,
                                      self.root.winfo_x() + (self.root.winfo_width() - w) // 2,
                                      self.root.winfo_y() + 100))

    def update_count(self):
        try:
            t = self.text.get("1.0", "end-1c")
        except Exception:
            t = ""
        n = len(t.replace("\n", "").replace(" ", ""))
        self.count_lbl.config(text="%d 字" % n)

    def on_key(self, event=None):
        """任何改动都立刻落盘（不等松手）"""
        self.last_key = time.time() * 1000
        self.update_count()
        self.dirty = True
        self.save_now()

    def on_modified(self, event=None):
        """Text 内容一变化就保存（打字、粘贴、撤销都算）"""
        if getattr(self, "loading", False):
            return
        try:
            if self.text.edit_modified():
                self.text.edit_modified(False)
                self.on_key()
        except Exception:
            pass

    def save_now(self):
        self.save_job = None
        self.size_job = None
        if not self.dirty:
            return
        try:
            self.notes[self.cur]["text"] = self.text.get("1.0", "end-1c")
        except Exception:
            return
        self.save_data()
        if self.state_lbl.cget("text") != "已保存":
            self.state_lbl.config(text="已保存", fg=MUTED)
        try:
            title = self.note_title(self.cur)
        except Exception:
            title = ""
        if title != self._last_tab_title:
            self._last_tab_title = title
            self.render_tabs()

    # ================= 托盘 =================
    def tray_image(self):
        try:
            return Image.open(ICON)
        except Exception:
            return Image.new("RGB", (64, 64), BG)

    def start_tray(self):
        if not HAS_TRAY or self.tray:
            return
        menu = pystray.Menu(
            pystray.MenuItem("显示 / 隐藏", lambda i, it: self.post("toggle")),
            pystray.MenuItem("设置", lambda i, it: self.post("settings")),
            pystray.MenuItem("退出", lambda i, it: self.post("quit")),
        )
        self.tray = pystray.Icon(APP_NAME, self.tray_image(), "随手记", menu)
        self.tray_thread = threading.Thread(target=self.tray.run, daemon=True)
        self.tray_thread.start()

    def stop_tray(self):
        if self.tray:
            try:
                self.tray.stop()
            except Exception:
                pass
            self.tray = None

    def post(self, action):
        self.pending = action

    def hide_to_tray(self):
        self.save_now()
        self.in_tray = True
        self.root.withdraw()

    def apply_taskbar_visibility(self):
        """无边框窗口：靠 WS_EX_APPWINDOW 让它出现在任务栏"""
        try:
            u = ctypes.windll.user32
            h = self.hwnd()
            GWL_EXSTYLE = -20
            WS_EX_TOOLWINDOW = 0x00000080
            WS_EX_APPWINDOW = 0x00040000
            ex = u.GetWindowLongW(h, GWL_EXSTYLE) & 0xFFFFFFFF
            ex = (ex | WS_EX_APPWINDOW) & ~WS_EX_TOOLWINDOW
            val = ex if ex < 0x80000000 else ex - 0x100000000
            u.SetWindowLongW(h, GWL_EXSTYLE, val)
            u.SetWindowPos(h, None, 0, 0, 0, 0, 0x0001 | 0x0002 | 0x0004 | 0x0010 | 0x0020)
        except Exception:
            pass

    def show_from_tray(self):
        self.in_tray = False
        try:
            if self.dock:
                vx, vy = self.visible_pos()
                self.move_to(vx, vy)
                self.hidden = False
        except Exception:
            pass
        self.root.deiconify()
        self.apply_taskbar_visibility()
        self.root.lift()
        try:
            self.root.focus_force()
        except Exception:
            pass

    def on_close(self):
        self.save_now()
        if HAS_TRAY and self.tray and self.settings.get("tray", True):
            self.hide_to_tray()
        else:
            self.quit_app()

    def quit_app(self):
        self.save_now()
        self.stop_tray()
        try:
            self.root.destroy()
        except Exception:
            pass

    # ================= 设置 =================
    def open_settings(self):
        if self.settings_win and self.settings_win.winfo_exists():
            self.settings_win.lift()
            self.settings_win.focus_force()
            return
        w = tk.Toplevel(self.root)
        self.settings_win = w
        w.title("设置")
        w.configure(bg=BG)
        w.resizable(False, False)
        w.geometry("340x360+%d+%d" % (self.root.winfo_x() + 30, self.root.winfo_y() + 60))
        w.attributes("-topmost", True)

        tk.Label(w, text="设置", bg=BG, fg=FG, font=(FONT, 11, "bold")).pack(
            anchor="w", padx=16, pady=(14, 8))

        self.var_tray = tk.BooleanVar(value=bool(self.settings.get("tray", True)))
        self.var_auto = tk.BooleanVar(value=self.autostart_enabled())

        tk.Checkbutton(w, text="托盘图标（关闭后进托盘）", variable=self.var_tray,
                       bg=BG, fg=FG, activebackground=BG, selectcolor=CARD,
                       font=(FONT, 9), anchor="w",
                       command=self.apply_tray_setting).pack(fill="x", padx=14, pady=4)
        tk.Checkbutton(w, text="开机自动启动", variable=self.var_auto,
                       bg=BG, fg=FG, activebackground=BG, selectcolor=CARD,
                       font=(FONT, 9), anchor="w",
                       command=self.apply_auto_setting).pack(fill="x", padx=14, pady=4)

        frow = tk.Frame(w, bg=BG)
        frow.pack(fill="x", padx=14, pady=(10, 0))
        tk.Label(frow, text="字体大小", bg=BG, fg=FG,
                 font=(FONT, 9)).pack(side="left")

        tk.Button(frow, text="＋", command=lambda: self.bump_font(1), bg=CARD, fg=FG,
                  relief="flat", font=(FONT, 10, "bold"), width=2, cursor="hand2",
                  activebackground=LINE).pack(side="right", padx=(4, 0))

        self.font_lbl = tk.Label(frow, text=str(self.font_size), bg=BG, fg=ACCENT,
                                 font=(FONT, 10, "bold"), width=3)
        self.font_lbl.pack(side="right")

        tk.Button(frow, text="－", command=lambda: self.bump_font(-1), bg=CARD, fg=FG,
                  relief="flat", font=(FONT, 10, "bold"), width=2, cursor="hand2",
                  activebackground=LINE).pack(side="right")

        tk.Label(w, text="Ctrl+S 保存 · Ctrl+N 新建\n右键点标签：重命名 / 删除",
                 bg=BG, fg=MUTED, font=(FONT, 8), wraplength=290,
                 justify="left").pack(anchor="w", padx=16, pady=(12, 4))

        tk.Button(w, text="关闭", command=w.destroy, bg=CARD, fg=FG,
                  relief="flat", font=(FONT, 9), cursor="hand2",
                  activebackground=LINE).pack(pady=10, ipadx=12)

    def apply_tray_setting(self):
        on = bool(self.var_tray.get())
        self.settings["tray"] = on
        self.save_settings()
        if on:
            self.start_tray()
        else:
            self.stop_tray()
        self.apply_taskbar_visibility()

    def apply_auto_setting(self):
        on = bool(self.var_auto.get())
        self.settings["autostart"] = on
        self.save_settings()
        self.set_autostart(on)

    def autostart_enabled(self):
        try:
            import winreg
            k = winreg.OpenKey(winreg.HKEY_CURRENT_USER, RUN_KEY)
            winreg.QueryValueEx(k, APP_NAME)
            return True
        except Exception:
            return False

    def set_autostart(self, enable):
        try:
            import winreg
            k = winreg.OpenKey(winreg.HKEY_CURRENT_USER, RUN_KEY, 0, winreg.KEY_SET_VALUE)
            if enable:
                winreg.SetValueEx(k, APP_NAME, 0, winreg.REG_SZ, self.startup_cmd())
            else:
                try:
                    winreg.DeleteValue(k, APP_NAME)
                except OSError:
                    pass
        except Exception:
            pass

    def startup_cmd(self):
        if getattr(sys, "frozen", False):
            return '"%s"' % sys.executable
        pyw = sys.executable.replace("python.exe", "pythonw.exe")
        return '"%s" "%s"' % (pyw, os.path.abspath(__file__))

    # ================= 拖动高度 =================
    def resize_begin(self, event):
        self.resize_start = (event.y_root, self.root.winfo_height())

    def resize_move(self, event):
        if not self.resize_start:
            return
        y0, h0 = self.resize_start
        new_h = h0 + (event.y_root - y0)
        new_h = max(MIN_H, min(new_h, self.root.winfo_screenheight() - 120))
        self.root.geometry("%dx%d+%d+%d" % (self.root.winfo_width(), new_h,
                                            self.root.winfo_x(), self.root.winfo_y()))

    def resize_end(self, event):
        self.resize_start = None
        self.settings["height"] = self.root.winfo_height()
        self.settings["width"] = self.root.winfo_width()
        self.save_settings()

    def tbar_press(self, event):
        self.drag_off = (event.x_root - self.root.winfo_x(),
                         event.y_root - self.root.winfo_y())

    def tbar_move(self, event):
        if not getattr(self, "drag_off", None):
            return
        dx, dy = self.drag_off
        self.root.geometry("+%d+%d" % (event.x_root - dx, event.y_root - dy))

    def tbar_release(self, event):
        self.drag_off = None
        self.snap_to_edge()
        self.save_pos()
        self.update_dock()
        # 拖完先暂停收纳，0.7 秒后恢复（否则松手瞬间就会缩起来）
        self.armed = False
        self.root.after(700, lambda: setattr(self, "armed", True))

    def snap_to_edge(self):
        """松手时离边缘够近就贴上去（真正的「吸附」）"""
        try:
            left, top, right, bottom, sc = self.screen_box()
            x, y = self.root.winfo_x(), self.root.winfo_y()
            ow, oh = self.outer_size()
            d = int(round(SNAP_DIST * sc))
            if abs(y - top) <= d:
                self.dock = "top"
                self.move_to(x, top)
            elif abs(x - left) <= d:
                self.dock = "left"
                self.move_to(left, y)
            elif abs((x + ow) - right) <= d:
                self.dock = "right"
                self.move_to(right - ow, y)
            else:
                self.dock = None
        except Exception:
            pass

    def save_pos(self):
        try:
            self.settings["x"] = self.root.winfo_x()
            self.settings["y"] = self.root.winfo_y()
            self.save_settings()
        except Exception:
            pass

    def minimize(self):
        """无边框窗口用 Win32 最小化（Tk 的 iconify 对 override-redirect 无效）"""
        self.save_now()
        try:
            ctypes.windll.user32.ShowWindow(self.hwnd(), 6)   # SW_MINIMIZE
        except Exception:
            pass

    def on_map(self, event=None):
        try:
            if not self.root.overrideredirect():
                self.root.overrideredirect(True)
                self.apply_taskbar_visibility()
        except Exception:
            pass

    def corner_press(self, event):
        self.corner_start = (event.x_root, event.y_root,
                             self.root.winfo_width(), self.root.winfo_height())

    def corner_move(self, event):
        if not self.corner_start:
            return
        x0, y0, w0, h0 = self.corner_start
        nw = w0 + (event.x_root - x0)
        nh = h0 + (event.y_root - y0)
        nw = max(MIN_W, min(nw, self.root.winfo_screenwidth() - 20))
        nh = max(MIN_H, min(nh, self.root.winfo_screenheight() - 60))
        self.root.geometry("%dx%d" % (nw, nh))

    def corner_release(self, event):
        self.corner_start = None
        self.drag_off = None
        self.armed = False
        self.settings["width"] = self.root.winfo_width()
        self.settings["height"] = self.root.winfo_height()
        self.save_settings()

    def on_configure(self, event=None):
        """窗口尺寸变化后延时保存（拖动边框时不会每帧都写盘）"""
        if event is not None and event.widget is not self.root:
            return
        if self.size_job:
            try:
                self.root.after_cancel(self.size_job)
            except Exception:
                pass
        self.size_job = self.root.after(600, self.save_geometry)

    def save_geometry(self):
        self.size_job = None
        try:
            w = self.root.winfo_width()
            h = self.root.winfo_height()
            if w > 1 and h > 1:
                self.settings["width"] = w
                self.settings["height"] = h
                self.save_settings()
        except Exception:
            pass

    # ================= 位置 =================
    def hwnd(self):
        try:
            rid = self.root.winfo_id()
            p = ctypes.windll.user32.GetParent(rid)
            return p or rid
        except Exception:
            return 0

    def outer_size(self):
        r = outer_rect(self.hwnd())
        if r:
            return r[2], r[3]
        return self.root.winfo_width(), self.root.winfo_height()

    def visible_pos(self):
        x, y = self.root.winfo_x(), self.root.winfo_y()
        ow, _ = self.outer_size()
        left, top, right, bottom, sc = self.screen_box()
        if self.dock == "left":
            return left, y
        if self.dock == "right":
            return right - ow, y
        if self.dock == "top":
            return x, top
        return x, y

    def hidden_pos(self):
        x, y = self.root.winfo_x(), self.root.winfo_y()
        ow, oh = self.outer_size()
        left, top, right, bottom, sc = self.screen_box()
        strip = int(round(EDGE_STRIP * sc))
        if self.dock == "left":
            return left - (ow - strip), y
        if self.dock == "right":
            return right - strip, y
        if self.dock == "top":
            return x, top - (oh - strip)
        return x, y

    # ================= 事件 =================
    def on_click(self, event=None):
        try:
            self.text.focus_set()
        except Exception:
            pass

    def dock_top(self, event=None):
        self.dock = "top"
        self.move_to(self.root.winfo_x(), 0)

    def on_release(self, event=None):
        if self.animating or self.hidden or self.resize_start:
            return
        try:
            if self.root.state() == "zoomed":
                self.root.state("normal")
        except Exception:
            pass
        self.update_dock()

    def update_dock(self):
        if self.hidden or self.animating or self.resize_start or self.in_tray:
            return
        self.dock = self.real_dock()

    def screen_box(self):
        """(左, 上, 右, 下, 缩放) —— 全部按当前窗口所在屏幕实时算"""
        mb = monitor_bounds(self.hwnd())
        if not mb:
            sw = self.root.winfo_screenwidth()
            sh = self.root.winfo_screenheight()
            mb = (0, 0, sw, sh)
        left, top, right, bottom = mb
        sc = dpi_scale(self.hwnd())
        return left, top, right, bottom, sc

    def real_dock(self):
        """按窗口真实位置判断有没有贴边；没贴边就返回 None"""
        try:
            x, y = self.root.winfo_x(), self.root.winfo_y()
            ow, _ = self.outer_size()
        except Exception:
            return None
        left, top, right, bottom, sc = self.screen_box()
        snap = max(2, int(round(EDGE_SNAP * sc)))
        if y <= top + snap:
            return "top"
        if x <= left + snap:
            return "left"
        if x + ow >= right - snap:
            return "right"
        return None

    def remove_maximize(self):
        """去掉最大化的按钮和双击标题栏放大的能力"""
        try:
            u = ctypes.windll.user32
            h = self.hwnd()
            GWL_STYLE = -16
            WS_MAXIMIZEBOX = 0x00010000
            WS_THICKFRAME = 0x00040000
            st = u.GetWindowLongW(h, GWL_STYLE) & 0xFFFFFFFF
            st = st & ~WS_MAXIMIZEBOX & ~WS_THICKFRAME
            val = st if st < 0x80000000 else st - 0x100000000
            u.SetWindowLongW(h, GWL_STYLE, val)
            u.SetWindowPos(h, None, 0, 0, 0, 0, 0x0001 | 0x0002 | 0x0004 | 0x0010 | 0x0020)
        except Exception:
            pass

    def undo_maximize(self):
        """万一被最大化（Win+上 之类），立刻恢复"""
        try:
            u = ctypes.windll.user32
            h = self.hwnd()
            if u.GetWindowLongW(h, -16) & 0x01000000:
                u.ShowWindow(h, 9)      # SW_RESTORE
                w = int(self.settings.get("width", WIDTH))
                hh = int(self.settings.get("height", DEFAULT_H))
                self.root.geometry("%dx%d" % (w, hh))
        except Exception:
            pass

    # ================= 动画 =================
    def raise_above(self):
        try:
            self.root.attributes("-topmost", True)
            self.root.attributes("-topmost", False)
            self.root.lift()
        except Exception:
            try:
                self.root.lift()
            except Exception:
                pass

    def move_to(self, x, y, norepaint=False):
        try:
            u = ctypes.windll.user32
            flags = 0x0001 | 0x0004 | 0x0010
            if norepaint:
                flags |= 0x0008
            if u.SetWindowPos(self.hwnd(), None, int(x), int(y), 0, 0, flags):
                return True
        except Exception:
            pass
        try:
            self.root.geometry("+%d+%d" % (x, y))
            return True
        except Exception:
            return False

    def repaint(self):
        try:
            u = ctypes.windll.user32
            u.RedrawWindow(self.hwnd(), None, None, 0x0001 | 0x0100 | 0x0080 | 0x0400)
        except Exception:
            pass

    def slide_to(self, tx, ty, hide=None):
        if self.animating:
            return
        self.animating = True
        self.anim_start = time.time()
        cx, cy = self.root.winfo_x(), self.root.winfo_y()

        frames = 7
        dx, dy = tx - cx, ty - cy
        sx = 0 if dx == 0 else (int(math.ceil(abs(dx) / frames)) * (1 if dx > 0 else -1))
        sy = 0 if dy == 0 else (int(math.ceil(abs(dy) / frames)) * (1 if dy > 0 else -1))

        def finish():
            try:
                self.move_to(tx, ty)
                self.root.update_idletasks()
                self.move_to(tx, ty)
            except Exception:
                pass
            self.repaint()
            self.animating = False
            if hide is None:
                self.hidden = (tx, ty) != self.visible_pos()
            else:
                self.hidden = bool(hide)
            if not self.hidden:
                self.raise_above()

        def anim():
            try:
                nonlocal cx, cy
                done_x = (tx == cx) if sx == 0 else (abs(tx - cx) <= abs(sx))
                done_y = (ty == cy) if sy == 0 else (abs(ty - cy) <= abs(sy))
                if done_x and done_y:
                    finish()
                    return
                if not done_x:
                    cx += sx
                if not done_y:
                    cy += sy
                self.move_to(cx, cy, norepaint=True)
                self.root.after(FRAME_MS, anim)
            except Exception:
                finish()

        anim()

    def schedule_hide(self):
        if not getattr(self, "armed", False):
            return
        if self.hide_job or self.hidden or self.resize_start:
            return
        if not self.real_dock():
            self.dock = None
            return
        self.hide_job = self.root.after(HIDE_DELAY, self.do_hide)

    def cancel_hide(self):
        if self.hide_job:
            try:
                self.root.after_cancel(self.hide_job)
            except Exception:
                pass
            self.hide_job = None

    def do_hide(self):
        self.hide_job = None
        self.save_now()
        if time.time() * 1000 - self.last_key < TYPO_GUARD:
            return
        # 真正检查一次位置：没贴边就不收
        self.dock = self.real_dock()
        if not self.dock:
            return
        if not self.hidden and not self.animating:
            hx, hy = self.hidden_pos()
            self.slide_to(hx, hy, hide=True)

    # ================= 主循环 =================
    def watch(self):
        try:
            if self.animating and time.time() - getattr(self, "anim_start", 0) > 1.2:
                self.animating = False
                if self.dock:
                    self.hidden = self.root.winfo_y() != self.visible_pos()[1]

            self.undo_maximize()

            if self.pending:
                act, self.pending = self.pending, None
                if act == "toggle":
                    if self.in_tray:
                        self.show_from_tray()
                    else:
                        self.hide_to_tray()
                elif act == "settings":
                    self.show_from_tray()
                    self.open_settings()
                elif act == "quit":
                    self.quit_app()
                    return
                elif act == "show":
                    self.show_from_tray()

            if os.path.exists(SHOW_FLAG):
                try:
                    os.remove(SHOW_FLAG)
                except Exception:
                    pass
                self.show_from_tray()

            if not self.in_tray:
                self.update_dock()
                if self.dock and not self.animating and not self.resize_start:
                    px = self.root.winfo_pointerx()
                    py = self.root.winfo_pointery()
                    sw = self.root.winfo_screenwidth()
                    x, y = self.root.winfo_x(), self.root.winfo_y()
                    ow, oh = self.outer_size()

                    if self.hidden:
                        left, top, right, bottom, sc = self.screen_box()
                        rev = max(4, int(round(12 * sc)))
                        if self.dock == "top":
                            in_zone = py <= top + rev and (x <= px <= x + ow)
                        elif self.dock == "left":
                            in_zone = px <= left + rev and (y <= py <= y + oh)
                        else:
                            in_zone = px >= right - rev and (y <= py <= y + oh)
                        if in_zone and not foreground_fullscreen(self.hwnd()):
                            if not self.animating and self.hidden:
                                self.raise_above()
                                vx, vy = self.visible_pos()
                                self.slide_to(vx, vy, hide=False)
                    else:
                        inside = (x <= px <= x + ow) and (y <= py <= y + oh)
                        if inside:
                            self.cancel_hide()
                        else:
                            self.schedule_hide()
            else:
                if self.dock:
                    px = self.root.winfo_pointerx()
                    py = self.root.winfo_pointery()
                    sw = self.root.winfo_screenwidth()
                    x, y = self.root.winfo_x(), self.root.winfo_y()
                    ow, oh = self.outer_size()
                    left, top, right, bottom, sc = self.screen_box()
                    rev = max(4, int(round(12 * sc)))
                    if self.dock == "top":
                        in_zone = py <= top + rev and (x <= px <= x + ow)
                    elif self.dock == "left":
                        in_zone = px <= left + rev and (y <= py <= y + oh)
                    else:
                        in_zone = px >= right - rev and (y <= py <= y + oh)
                    if in_zone and not foreground_fullscreen(self.hwnd()):
                        self.show_from_tray()
                        self.raise_above()
        except Exception:
            pass
        self.root.after(POLL_MS, self.watch)

    # ================= 日期 =================
    def tick(self):
        t = today()
        self.date_lbl.config(text=t.strftime("%Y-%m-%d"))
        self.week_lbl.config(text=WEEK[t.weekday()])
        self.root.after(60000, self.tick)


def single_instance():
    try:
        ctypes.windll.kernel32.CreateMutexW(None, False, MUTEX_NAME)
        if ctypes.windll.kernel32.GetLastError() == 183:
            try:
                with open(SHOW_FLAG, "w", encoding="utf-8") as f:
                    f.write("1")
            except Exception:
                pass
            return False
    except Exception:
        pass
    return True


def main():
    if not single_instance():
        return
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        pass
    root = tk.Tk()
    NoteApp(root)
    root.mainloop()


if __name__ == "__main__":
    main()
