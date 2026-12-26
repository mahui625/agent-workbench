@echo off
setlocal
title Agent Workbench Stopper

rem ---- Usage: stop-workbench.bat [port]   default 8765, or set WB_PORT ----
if not defined WB_PORT set "WB_PORT=8765"
if not "%~1"=="" set "WB_PORT=%~1"

echo ============================================
echo   Agent Workbench Stopper  [port %WB_PORT%]
echo ============================================

powershell -NoProfile -Command "$port=%WB_PORT%; $c=Get-NetTCPConnection -LocalPort $port -State Listen -ErrorAction SilentlyContinue; if(-not $c){ Write-Host '[OK] Not running on port ' $port; exit 0 }; $hit=0; foreach($x in ($c | ForEach-Object { $_.OwningProcess } | Select-Object -Unique)){ $pr=Get-CimInstance Win32_Process -Filter ('ProcessId='+$x); if($pr -and $pr.CommandLine -like '*workbench.py*'){ Write-Host ('[STOP] PID '+$x+'  workbench.py'); Stop-Process -Id $x -Force; $hit++ } else { Write-Host ('[SKIP] PID '+$x+' is not workbench.py, left alone') } }; Write-Host ('[DONE] stopped='+$hit)"
if errorlevel 1 (
  echo [ERROR] Stop check failed.
  exit /b 1
)

echo Verifying port %WB_PORT% is free ...
netstat -ano | findstr ":%WB_PORT%" | findstr "LISTENING" >nul
if not errorlevel 1 (
  echo [WARN] Port %WB_PORT% is still listening, stop it manually.
  exit /b 1
)
echo [OK] Workbench stopped. Ledgers are append-only and kept; run start-workbench.bat to resume.
exit /b 0
