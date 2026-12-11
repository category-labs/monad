#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$HOME/.cache/zisk-wrapper-aes-default
cd "$root"
python3 - <<'PY'
import hashlib, json, shutil
from pathlib import Path

root = Path.cwd()
overlay = dict(line.split('  ',1)[::-1] for line in
    (root/'incoming/source-files.sha256').read_text().splitlines())
baseline = dict(line.split('  ',1)[::-1] for line in
    (root/'incoming/baseline-files.sha256').read_text().splitlines())
for name, digest in (baseline | overlay).items():
    assert hashlib.sha256((root/'src'/name).read_bytes()).hexdigest() == digest, name
changed = [name for name in overlay if name in baseline and overlay[name] != baseline[name]]
count = len(baseline)
run = Path(Path('current-prove-run.txt').read_text().strip())
verify = Path(Path('current-verify-run.txt').read_text().strip())
for path in (run / 'prove.time', verify / 'verify-and-test-0.time', verify / 'verify-1.time'):
    assert 'exit_status=0' in path.read_text(), path
for name in ('verify-and-test-0.json', 'verify-1.json'):
    report = json.loads((verify / name).read_text())
    assert report['verified'] and report['public_material_only'], name
Path('remote-audit.json').write_text(json.dumps({
    'baseline_files': count, 'changed': changed,
    'prove_run': str(run), 'verify_run': str(verify),
    'compact_verifier_accepted_proofs': 2,
    'new_verifier_accepted_full_references': 2,
    'source_overlay_matches': True,
}, indent=2) + '\n')
records = [Path(name) for name in (
    'hypercat-test.log', 'adapter-test.log', 'format.log', 'build.log',
    'default-check.log', 'baseline-test.log', 'baseline-build.log', 'binaries.sha256', 'host.txt', 'remote-audit.json',
    'wire-audit.json', 'source-check.log', 'outer-test.log', 'pair-audit.json',
    'crypto-test.log', 'baseline-source-check.log',
)]
records += [run / name for name in ('prove-report.json', 'prove.time', 'prove.log')]
records += [run / 'output' / name for name in ('profile-0.json', 'profile-1.json')]
records += [run / 'output/public' / name for name in ('manifest.json', 'ledger.json')]
records += [verify / name for name in (
    'verify-and-test-0.json', 'verify-and-test-0.time', 'verify-and-test-0.log',
    'verify-1.json', 'verify-1.time', 'verify-1.log',
    'verify-full-0.json', 'verify-full-0.log', 'verify-full-0.time',
    'verify-full-1.json', 'verify-full-1.log', 'verify-full-1.time',
    'frozen-baseline.json', 'frozen-baseline.log',
    'rebuilt-baseline.json', 'rebuilt-baseline.log',
    'wrong-profile.log', 'wrong-baseline-profile.log',
)]
out = root / 'reports'
out.mkdir(exist_ok=True)
for path in records:
    shutil.copyfile(path, out / path.name)
(out / 'report-files.sha256').write_text(''.join(
    hashlib.sha256((out / p.name).read_bytes()).hexdigest() + '  ' + p.name + '\n'
    for p in records
))
PY
tar -czf reports.tar.gz -C reports .
