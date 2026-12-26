@echo off
rem Compatibility shim - the real launcher is start-workbench.bat
call "%~dp0start-workbench.bat" %*
exit /b %ERRORLEVEL%
