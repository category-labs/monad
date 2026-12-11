# Task-scoped WSL memory settings. Run only after every WSL job has exited.
# Reference: https://learn.microsoft.com/en-us/windows/wsl/wsl-config
param(
    [Parameter(Mandatory=$true)][ValidateSet('apply','restore')][string]$Stage,
    [string]$ReceiptDirectory = 'C:\Users\peter\Documents\zisk-wrapper-private\rebuild-2026-12-03\wsl-resources',
    [int]$MemoryGiB = 24,
    [int]$SwapGiB = 24
)
$ErrorActionPreference = 'Stop'
$running = @(wsl.exe --list --running --quiet) | ForEach-Object { ($_ -replace "`0", '').Trim() } | Where-Object { $_ }
if ($LASTEXITCODE -ne 0 -or $running.Count -ne 0) {
    throw 'All WSL distributions must be stopped by the scheduler before changing these settings.'
}
$configPath = Join-Path $env:USERPROFILE '.wslconfig'
$cacheRoot = [IO.Path]::GetFullPath((Join-Path $env:USERPROFILE '.cache\zisk-wrapper-rebuild'))
$swapPath = Join-Path $cacheRoot 'task-swap.vhdx'
$receiptPath = Join-Path $ReceiptDirectory 'receipt.json'
if ($Stage -eq 'apply') {
    if ($MemoryGiB -lt 16 -or $MemoryGiB -gt 28 -or $SwapGiB -lt 16 -or $SwapGiB -gt 48) {
        throw 'Memory/swap values are outside this local rebuild plan.'
    }
    # This machine had no pre-existing config. Refuse to replace unrelated settings.
    if ((Test-Path -LiteralPath $configPath) -or (Test-Path -LiteralPath $ReceiptDirectory) -or
        (Test-Path -LiteralPath $swapPath)) {
        throw 'Configuration, receipt, or task swap already exists; inspect it instead of overwriting.'
    }
    New-Item -ItemType Directory -Force -Path $cacheRoot | Out-Null
    New-Item -ItemType Directory -Path $ReceiptDirectory | Out-Null
    $escapedSwap = $swapPath.Replace('\', '\\')
    $content = "[wsl2]`nmemory=${MemoryGiB}GB`nswap=${SwapGiB}GB`nswapFile=$escapedSwap`n"
    [IO.File]::WriteAllText($configPath, $content, [Text.UTF8Encoding]::new($false))
    Copy-Item -LiteralPath $configPath -Destination (Join-Path $ReceiptDirectory 'applied.wslconfig')
    Copy-Item -LiteralPath $PSCommandPath -Destination (Join-Path $ReceiptDirectory 'wsl_memory.ps1')
    $receipt = [ordered]@{
        format = 'local-zisk-wsl-resources-v1'; original_config_existed = $false
        config_path = $configPath; config_sha256 = (Get-FileHash -Algorithm SHA256 -LiteralPath $configPath).Hash.ToLowerInvariant()
        memory_gib = $MemoryGiB; swap_gib = $SwapGiB; swap_path = $swapPath
        applied_utc = [DateTime]::UtcNow.ToString('o'); restore_required = $true
    }
    $receipt | ConvertTo-Json | Set-Content -LiteralPath $receiptPath -Encoding utf8
} else {
    $receipt = Get-Content -LiteralPath $receiptPath -Raw | ConvertFrom-Json
    if ($receipt.config_path -ne $configPath -or $receipt.swap_path -ne $swapPath -or $receipt.original_config_existed) {
        throw 'Unexpected resource receipt; refusing restoration.'
    }
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath $configPath).Hash.ToLowerInvariant() -ne $receipt.config_sha256) {
        throw 'WSL configuration changed since this task applied it; refusing restoration.'
    }
    # Both removals are literal, nonrecursive, task-owned paths; WSL is stopped.
    Remove-Item -LiteralPath $configPath
    if (Test-Path -LiteralPath $swapPath) { Remove-Item -LiteralPath $swapPath }
    [ordered]@{ restored_utc = [DateTime]::UtcNow.ToString('o'); original_config_absence_restored = $true
        task_swap_removed = -not (Test-Path -LiteralPath $swapPath) } |
        ConvertTo-Json | Set-Content -LiteralPath (Join-Path $ReceiptDirectory 'restored.json') -Encoding utf8
}
