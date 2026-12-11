# Native Windows entry point. The Python runner holds the shared proving locks.
$ErrorActionPreference = 'Stop'
& python (Join-Path $PSScriptRoot 'run_wrapper.py') @args
if ($LASTEXITCODE -ne 0) {
    throw "Repaired wrapper runner exited with status $LASTEXITCODE; attempt logs were retained."
}
