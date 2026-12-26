@echo off
rem Compatibility shim - the real stopper is stop-workbench.bat
call "%~dp0stop-workbench.bat" %*
exit /b %ERRORLEVEL%
