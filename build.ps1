# 版本：v1.3（2026-12-13）
# 打包成单文件 exe
$ErrorActionPreference = "Stop"
python -m PyInstaller --noconfirm --clean --onefile --windowed `
  --name QuickNote --icon quicknote.ico `
  --hidden-import pystray._win32 --hidden-import PIL.Image `
  --add-data "quicknote.ico;." quicknote.py
Write-Host "生成文件: dist\QuickNote.exe"