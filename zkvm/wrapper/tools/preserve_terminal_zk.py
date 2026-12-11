#!/usr/bin/env python3
"""Snapshot terminal source and private replay evidence; verify every zip member."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import zipfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def command(root, *args):
    return subprocess.check_output(args, cwd=root, text=True).strip()


INNER_STAGES = ('leaf', 'standard_1', 'standard_2', 'standard_3', 'high_rate')


def read_report(directory):
    path = directory / 'report.json'
    if not path.is_file():
        raise ValueError(f'Missing report: {path}')
    contents = json.loads(path.read_text(encoding='utf-8'))
    if not isinstance(contents, dict):
        raise ValueError(f'Expected a report object: {path}')
    return contents


def require_artifact(path, reported_size=None):
    if not path.is_file() or path.stat().st_size == 0:
        raise ValueError(f'Missing or empty saved artifact: {path}')
    if reported_size is not None and path.stat().st_size != reported_size:
        raise ValueError(f'Saved artifact does not match the reported byte count: {path}')


def positive_reported_size(report, key, directory):
    value = report.get(key)
    if type(value) is not int or value <= 0:
        raise ValueError(f'Invalid {key} in {directory / "report.json"}')
    return value


def validate_affine_degree_schedule(stage, run):
    rows = positive_reported_size(stage, 'padded_rows', run)
    folds = stage.get('folds')
    if (not isinstance(folds, list) or not folds
            or not all(type(bits) is int and 1 <= bits <= 6 for bits in folds)):
        raise ValueError(f'Invalid affine fold schedule for {run.name}/{stage["stage"]}')
    product = 1
    shift = 0
    for bits in folds:
        product <<= bits
        shift += bits * product
    minimum = rows + 9
    degree = minimum + (-minimum - shift) % product
    expected = [degree]
    for bits in folds:
        degree = (degree >> bits) + bits
        expected.append(degree)
    schedule = stage.get('degree_schedule')
    if (not isinstance(schedule, list)
            or not all(type(entry) is int for entry in schedule) or schedule != expected):
        raise ValueError(f'Invalid affine degree schedule for {run.name}/{stage["stage"]}')


def validate_evidence(evidence):
    smokes = sorted(path for path in evidence.glob('smoke-*') if path.is_dir())
    inner_runs = sorted(path for path in evidence.glob('inner-*') if path.is_dir())
    if not smokes and not inner_runs:
        raise ValueError('At least one saved smoke proof or inner-retune run is required')
    for smoke in smokes:
        report = read_report(smoke)
        parameters = report.get('parameters')
        if not isinstance(parameters, dict):
            raise ValueError(f'Missing proof parameters in {smoke / "report.json"}')
        mode = parameters.get('batching', 'powers')
        if mode not in ('powers', 'affine'):
            raise ValueError(f'Unsupported saved proof mode: {mode}')
        if parameters.get('fixed_columns', 'merkle') not in ('merkle', 'derived'):
            raise ValueError('Unsupported saved fixed-column mode')
        reported_size = None
        if 'payload_bytes' in report:
            reported_size = positive_reported_size(report, 'payload_bytes', smoke)
        require_artifact(smoke / 'packet.bin', reported_size)
    for run in inner_runs:
        report = read_report(run)
        repetitions = report.get('inner_repetitions')
        degree_bits = report.get('requested_leaf_degree_bits_before_blinding')
        if type(repetitions) is not int or repetitions not in (2, 3):
            raise ValueError(f'Invalid inner repetition profile in {run / "report.json"}')
        if type(degree_bits) is not int or not 0 <= degree_bits <= 16:
            raise ValueError(f'Invalid leaf degree in {run / "report.json"}')
        slots = report.get('terminal_constant_slots', 2)
        if type(slots) is not int or slots not in (2, 4, 8, 16):
            raise ValueError(f'Invalid terminal constant slots in {run / "report.json"}')
        affine = report.get('affine_inner', False)
        if type(affine) is not bool:
            raise ValueError(f'Invalid affine-inner setting in {run / "report.json"}')
        public_words = report.get('public_words', 2)
        if type(public_words) is not int or public_words not in (2, 68):
            raise ValueError(f'Invalid public word count in {run / "report.json"}')
        if public_words != 2 or affine:
            statement = report.get('statement')
            if (not isinstance(statement, list)
                    or not all(type(word) is int for word in statement)
                    or statement != [42, 13] + [0] * (public_words - 2)):
                raise ValueError(f'Invalid synthetic statement in {run / "report.json"}')
        profile = f'inner-{repetitions}'
        if affine:
            profile += '-affine'
        if slots != 2:
            profile += f'-c{slots}'
        if public_words != 2:
            profile += f'-p{public_words}'
        if run.name != profile:
            raise ValueError(f'Evidence directory {run.name} does not match profile {profile}')
        stages = report.get('stages')
        if (not isinstance(stages, list) or not all(isinstance(stage, dict) for stage in stages)
                or [stage.get('stage') for stage in stages] != [*INNER_STAGES, 'terminal']):
            raise ValueError(f'Invalid stage sequence in {run / "report.json"}')
        for name, stage in zip(INNER_STAGES, stages[:-1]):
            if type(stage.get('repetitions')) is not int or stage['repetitions'] != repetitions:
                raise ValueError(f'Wrong repetition count for {run.name}/{name}')
            if affine:
                validate_affine_degree_schedule(stage, run)
            raw_size = positive_reported_size(stage, 'raw_proof_bytes', run)
            require_artifact(run / f'{name}.proof.bin', raw_size)
            require_artifact(run / f'{name}.verifier.bin')
        terminal = stages[-1]
        if slots != 2:
            for key in ('constant_targets_before_build', 'existing_constant_slots_before_build'):
                count = terminal.get(key)
                if type(count) is not int or count < 0:
                    raise ValueError(f'Invalid {key} in {run / "report.json"}')
            positive_reported_size(terminal, 'constant_width', run)
        payload_size = positive_reported_size(terminal, 'payload_bytes', run)
        require_artifact(run / 'terminal.packet.bin', payload_size)


REPLAY = r'''param([switch]$RunTests)
$ErrorActionPreference = 'Stop'
$source = Join-Path $PSScriptRoot 'source'
$configDir = Join-Path $source '.cargo'
New-Item -ItemType Directory -Force -Path $configDir | Out-Null
$config = Join-Path $configDir 'config.toml'
$vendorConfig = @'

[source.crates-io]
replace-with = "terminal-vendor"
[source.terminal-vendor]
directory = "../evidence/vendor"
'@
if (-not (Test-Path -LiteralPath $config) -or
    -not ([System.IO.File]::ReadAllText($config).Contains('[source.terminal-vendor]'))) {
    Add-Content -LiteralPath $config -Value $vendorConfig
}
Push-Location $source
try {
    if ($RunTests) {
        cargo test --locked --offline --release -p plonky2 -- --test-threads=1
        if ($LASTEXITCODE -ne 0) { throw 'Plonky2 backend tests failed' }
    }
    $evidence = Join-Path $PSScriptRoot 'evidence'
    $manifest = Get-Content -LiteralPath (Join-Path $PSScriptRoot 'MANIFEST.json') -Raw | ConvertFrom-Json
    foreach ($entry in $manifest.PSObject.Properties) {
        if ($entry.Name -match '^evidence/(smoke-|inner-)[^/]+/report\.json$' -and
            -not (Test-Path -LiteralPath (Join-Path $PSScriptRoot $entry.Name) -PathType Leaf)) {
            throw "Missing saved evidence report: $($entry.Name)"
        }
    }
    $smokes = @(Get-ChildItem -LiteralPath $evidence -Directory -Filter 'smoke-*' | Sort-Object Name)
    $innerRuns = @(Get-ChildItem -LiteralPath $evidence -Directory -Filter 'inner-*' | Sort-Object Name)
    if ($smokes.Count -eq 0 -and $innerRuns.Count -eq 0) {
        throw 'No saved smoke proofs or inner-retune runs found'
    }
    foreach ($smoke in $smokes) {
        $report = Get-Content -LiteralPath (Join-Path $smoke.FullName 'report.json') -Raw | ConvertFrom-Json
        if ($null -eq $report.parameters) { throw "Missing proof parameters: $($smoke.Name)" }
        $modeArgs = @()
        switch ($report.parameters.batching) {
            'affine' { $modeArgs = @('--affine') }
            'powers' { }
            $null { }
            default { throw "Unknown saved batching mode: $($report.parameters.batching)" }
        }
        switch ($report.parameters.fixed_columns) {
            'derived' { $modeArgs += '--derived-fixed' }
            'merkle' { }
            $null { }
            default { throw "Unknown fixed-column mode: $($report.parameters.fixed_columns)" }
        }
        cargo run --locked --offline --release -p plonky2 --example terminal_zk_smoke -- verify $smoke.FullName @modeArgs
        if ($LASTEXITCODE -ne 0) { throw "Saved terminal proof failed verification: $($smoke.Name)" }
    }
    foreach ($run in $innerRuns) {
        $report = Get-Content -LiteralPath (Join-Path $run.FullName 'report.json') -Raw | ConvertFrom-Json
        $repetitions = $report.inner_repetitions
        $degreeBits = $report.requested_leaf_degree_bits_before_blinding
        if (($repetitions -isnot [int] -and $repetitions -isnot [long]) -or
            $repetitions -notin @(2, 3)) {
            throw "Invalid saved inner repetition profile: $($run.Name)"
        }
        if (($degreeBits -isnot [int] -and $degreeBits -isnot [long]) -or
            $degreeBits -lt 0 -or $degreeBits -gt 16) {
            throw "Invalid saved leaf degree: $($run.Name)"
        }
        $slots = 2
        if ($null -ne $report.PSObject.Properties['terminal_constant_slots']) {
            $slots = $report.terminal_constant_slots
        }
        if (($slots -isnot [int] -and $slots -isnot [long]) -or $slots -notin @(2, 4, 8, 16)) {
            throw "Invalid saved terminal constant slots: $($run.Name)"
        }
        $affine = $false
        if ($null -ne $report.PSObject.Properties['affine_inner']) {
            $affine = $report.affine_inner
        }
        if ($affine -isnot [bool]) {
            throw "Invalid saved affine-inner setting: $($run.Name)"
        }
        $publicWords = 2
        if ($null -ne $report.PSObject.Properties['public_words']) {
            $publicWords = $report.public_words
        }
        if (($publicWords -isnot [int] -and $publicWords -isnot [long]) -or
            $publicWords -notin @(2, 68)) {
            throw "Invalid saved public word count: $($run.Name)"
        }
        $profile = "inner-$repetitions"
        $probeArgs = @()
        if ($affine) {
            $profile += '-affine'
            $probeArgs += '--affine-inner'
        }
        if ($slots -ne 2) {
            $profile += "-c$slots"
            $probeArgs += '--terminal-constant-slots', $slots
        }
        if ($publicWords -ne 2) {
            $profile += "-p$publicWords"
            $probeArgs += '--public-words', $publicWords
        }
        if ($run.Name -cne $profile) {
            throw "Saved evidence directory $($run.Name) does not match profile $profile"
        }
        $required = @('terminal.packet.bin')
        foreach ($stage in @('leaf', 'standard_1', 'standard_2', 'standard_3', 'high_rate')) {
            $required += "${stage}.proof.bin", "${stage}.verifier.bin"
        }
        foreach ($name in $required) {
            if (-not (Test-Path -LiteralPath (Join-Path $run.FullName $name) -PathType Leaf)) {
                throw "Missing saved run artifact: $($run.Name)/$name"
            }
        }
        cargo run --locked --offline --release -p plonky2 --example inner_retune_probe -- --repetitions $repetitions --leaf-degree-bits $degreeBits --out $run.FullName @probeArgs --verify
        if ($LASTEXITCODE -ne 0) { throw "Saved inner-retune run failed verification: $($run.Name)" }
    }
} finally {
    Pop-Location
}
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', required=True, type=Path)
    parser.add_argument('--evidence', required=True, type=Path)
    parser.add_argument('--docs', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--vendor-source', type=Path,
                        help='Archive these dependency sources under evidence/vendor without a second disk copy')
    args = parser.parse_args()
    source, evidence, docs, output = [p.resolve() for p in
        (args.source, args.evidence, args.docs, args.output)]
    if output.exists() or output.with_suffix('.zip.receipt.json').exists():
        raise ValueError('Snapshot and receipt paths must be new')
    if output.is_relative_to(evidence):
        raise ValueError('Archive must be outside its evidence input')
    validate_evidence(evidence)
    names = subprocess.check_output(
        ['git', 'ls-files', '-z', '--cached', '--others', '--exclude-standard'],
        cwd=source).decode().split('\0')
    source_names = {name for name in names if name}
    source_names.add('Cargo.lock')
    members = {}
    for name in sorted(source_names):
        path = source / name
        if not path.is_file():
            raise ValueError(f'Missing tracked source file: {name}')
        members['source/' + name] = path
    for path in sorted(evidence.rglob('*')):
        if path.is_file():
            members['evidence/' + path.relative_to(evidence).as_posix()] = path
    if args.vendor_source:
        if (evidence / 'vendor').exists():
            raise ValueError('Use either evidence/vendor or --vendor-source, not both')
        vendor = args.vendor_source.resolve()
        if not vendor.is_dir():
            raise ValueError('Vendor source must be an existing directory')
        for path in sorted(vendor.rglob('*')):
            if path.is_file():
                members['evidence/vendor/' + path.relative_to(vendor).as_posix()] = path
    for pattern in ('PLONKY2*.md', 'tools/*.py', 'results/*.json'):
        for path in sorted(docs.glob(pattern)):
            members['documentation/' + path.relative_to(docs).as_posix()] = path
    if not any(name.startswith('evidence/vendor/') for name in members):
        raise ValueError('Vendored dependency sources are required')
    generated = {
        'replay.ps1': REPLAY.encode(),
        'SOURCE_PROVENANCE.json': (json.dumps({
            'head': command(source, 'git', 'rev-parse', 'HEAD'),
            'branch': command(source, 'git', 'branch', '--show-current'),
            'status': command(source, 'git', 'status', '--short'),
            'rustc': command(source, 'rustc', '--version', '--verbose'),
            'cargo': command(source, 'cargo', '--version'),
            'scope': 'Synthetic experimental proofs and fresh-process replay for the terminal protocol and inner recursion profiles. No ZisK application proof or complete security certificate.',
        }, indent=2) + '\n').encode(),
    }
    manifest = {}
    output.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(output, 'x', compression=zipfile.ZIP_DEFLATED, compresslevel=6) as archive:
        for name, path in members.items():
            data = path.read_bytes()
            manifest[name] = {'sha256': digest(data), 'bytes': len(data)}
            archive.writestr(name, data)
        for name, data in generated.items():
            manifest[name] = {'sha256': digest(data), 'bytes': len(data)}
            archive.writestr(name, data)
        encoded = (json.dumps(manifest, indent=2, sort_keys=True) + '\n').encode()
        archive.writestr('MANIFEST.json', encoded)
    with zipfile.ZipFile(output) as archive:
        restored = json.loads(archive.read('MANIFEST.json'))
        assert restored == manifest
        for name, record in restored.items():
            data = archive.read(name)
            if len(data) != record['bytes'] or digest(data) != record['sha256']:
                raise ValueError(f'Read-back mismatch: {name}')
    receipt = {
        'archive': str(output),
        'sha256': digest(output.read_bytes()),
        'archive_bytes': output.stat().st_size,
        'manifest_sha256': digest(encoded),
        'members_verified': len(manifest),
        'uncompressed_bytes': sum(r['bytes'] for r in manifest.values()),
        'readback_verified': True,
        'storage_scope': 'Local disk; not an off-machine backup',
    }
    with output.with_suffix('.zip.receipt.json').open('x', encoding='utf-8') as handle:
        json.dump(receipt, handle, indent=2)
        handle.write('\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
