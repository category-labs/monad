param(
    [string]$Repository = 'C:/Users/peter/repo/plonky2',
    [Parameter(Mandatory = $true)][string]$OutputDirectory
)

$ErrorActionPreference = 'Stop'
$taskRepo = (Resolve-Path -LiteralPath $Repository).Path
$taskExe = Join-Path $taskRepo 'target/release/examples/size_probe.exe'
if (!(Test-Path -LiteralPath $taskExe)) { throw 'Build the release size_probe example first.' }
if (Get-Process size_probe -ErrorAction SilentlyContinue) { throw 'A size_probe process is already running.' }
if (Test-Path -LiteralPath $OutputDirectory) { throw 'Choose a new output directory to preserve existing evidence.' }
New-Item -ItemType Directory -Path $OutputDirectory | Out-Null
$taskOutput = (Resolve-Path -LiteralPath $OutputDirectory).Path
$env:RAYON_NUM_THREADS = '8'
$taskCases = @(
    @{ Name = 'zk-leaf-rate8'; Options = @() },
    @{ Name = 'no-zk-leaf-rate8'; Options = @('--no-leaf-zk') },
    @{ Name = 'zk-leaf-rate7'; Options = @('--final-rate-bits', '7', '--final-queries', '12') },
    @{ Name = 'zk-leaf-rate9'; Options = @('--final-rate-bits', '9', '--final-queries', '9') },
    @{ Name = 'large-zk-leaf-rate8'; Options = @('--leaf-noops', '16000', '--standard-rounds', '2') }
)
Push-Location $taskRepo
try {
    $taskEnvironment = [ordered]@{
        repository = 'https://github.com/0xPolygonZero/plonky2'
        revision = (git rev-parse HEAD)
        branch = (git branch --show-current)
        rustc = (rustc +nightly --version)
        cargo = (cargo +nightly --version)
        rayon_num_threads = 8
        cpu = (Get-CimInstance Win32_Processor | Select-Object Name, NumberOfCores, NumberOfLogicalProcessors)
        os = (Get-CimInstance Win32_OperatingSystem | Select-Object Caption, Version, TotalVisibleMemorySize)
        clock = [DateTime]::UtcNow.ToString('o')
        build_note = 'Runner uses the existing executable; follow README build command and retain its build log.'
    }
    $taskEnvironment | ConvertTo-Json -Depth 5 | Set-Content -Encoding utf8 (Join-Path $taskOutput 'environment.json')
    Copy-Item -LiteralPath (Join-Path $taskRepo 'Cargo.lock') -Destination $taskOutput
    Copy-Item -LiteralPath (Join-Path $taskRepo 'plonky2/examples/size_probe.rs') -Destination $taskOutput
    Copy-Item -LiteralPath (Join-Path $PSScriptRoot 'collect.py') -Destination $taskOutput
    foreach ($taskCase in $taskCases) {
        $taskCaseDirectory = Join-Path $taskOutput $taskCase.Name
        $taskArgs = @($taskCase.Options) + @('--out', $taskCaseDirectory)
        & $taskExe @taskArgs *> (Join-Path $taskOutput ($taskCase.Name + '.log'))
        if ($LASTEXITCODE -ne 0) { throw "Proving failed: $($taskCase.Name)" }
        & $taskExe --verify-only $taskCaseDirectory | Set-Content -Encoding utf8 (Join-Path $taskCaseDirectory 'replay.json')
        if ($LASTEXITCODE -ne 0) { throw "Public replay failed: $($taskCase.Name)" }
        Write-Output "Proved and verified $($taskCase.Name)"
    }
    python (Join-Path $taskOutput 'collect.py')
    if ($LASTEXITCODE -ne 0) { throw 'Artifact validation failed.' }
} finally {
    Pop-Location
}
