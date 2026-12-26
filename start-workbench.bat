@echo off
setlocal EnableDelayedExpansion
title Agent Workbench Launcher
cd /d "%~dp0"

rem ---- Defaults; override with environment variables (WB_PY for custom Python) ----
if defined WB_PY (set "PY=%WB_PY%") else (set "PY=python")
if not defined WB_APP set "WB_APP=%~dp0workbench.py"
if not defined WB_PORT set "WB_PORT=8765"
if not defined WB_ARGS set "WB_ARGS=--live --start"
rem WB_BACKEND=cli starts directly with the local CLIs; needs /login and reg.exe allowed first
if /i "%WB_BACKEND%"=="cli" set "WB_ARGS=--live --start --cli"

echo ============================================
echo   Agent Workbench Launcher  [port %WB_PORT%]
echo ============================================

if not exist "%PY%" (
  where python >nul 2>nul
  if errorlevel 1 (
    echo [ERROR] Python not found: %PY%
    echo Edit PY at the top of this script.
    pause
    exit /b 1
  )
  set "PY=python"
)
if not exist "%WB_APP%" (
  echo [ERROR] workbench.py not found: %WB_APP%
  pause
  exit /b 1
)

echo [1/3] Checking port %WB_PORT% ...
netstat -ano | findstr ":%WB_PORT%" | findstr "LISTENING" >nul
if not errorlevel 1 (
  echo [OK] Already running on port %WB_PORT%, no duplicate start.
  goto :open
)

echo [2/3] Starting workbench in LIVE mode ...
start "Agent Workbench" /min "%PY%" "%WB_APP%" --port %WB_PORT% %WB_ARGS%

set /a n=0
:wait
ping -n 2 127.0.0.1 >nul
netstat -ano | findstr ":%WB_PORT%" | findstr "LISTENING" >nul
if not errorlevel 1 goto :ready
set /a n+=1
if !n! LSS 20 goto :wait
echo [ERROR] Workbench did not become ready within 20s.
echo Check the minimized Agent Workbench window for details.
pause
exit /b 1

:ready
echo [OK] Workbench is up on port %WB_PORT%.

:open
if "%WB_NO_BROWSER%"=="1" (
  echo [3/3] Browser auto-open skipped - WB_NO_BROWSER=1
) else (
  echo [3/3] Opening dashboard http://127.0.0.1:%WB_PORT% ...
  start "" "http://127.0.0.1:%WB_PORT%"
)
echo Done. Closing the dashboard window stops the service and frees the port.
ping -n 3 127.0.0.1 >nul
exit /b 0
