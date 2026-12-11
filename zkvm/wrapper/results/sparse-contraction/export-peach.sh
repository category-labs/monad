#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$HOME/.cache/zisk-wrapper-sparse-contraction
cd "$root"
python3 - <<'PY'
import hashlib, json
from pathlib import Path

root = Path.cwd()
provenance = Path.home() / '.cache/zisk-wrapper-phase3-profile/src/provenance'
expected = {
    'hypercat/hypercat/src/lib.rs',
    'hypercat/hypercat/src/ml_plonk.rs',
    'hypercat/hypercat/src/ml_plonk/hyper.rs',
    'hypercat/hypercat/src/ml_plonk/hyper/mulperm.rs',
}
changed = []
count = 0
for file in ('hypercat-source-tree.sha256', 'adapter-full-source-tree.sha256'):
    for line in (provenance / file).read_text().splitlines():
        sha, name = line.split('  ', 1)
        count += 1
        if hashlib.sha256((root / 'src' / name).read_bytes()).hexdigest() != sha:
            changed.append(name)
assert set(changed) == expected, changed
records = [json.loads(line) for line in Path('actual.jsonl').read_text().splitlines()]
checked = [row for row in records if row['stage'] == 'checked']
assert len(checked) == 3 and all(row['verified'] for row in checked)
assert [row['checked_scalar'] for row in checked] == [True, False, False]
assert 'exit_status=0' in Path('actual.time').read_text()
receipt = json.loads(Path('mapping-receipt.json').read_text())
with open('actual.map', 'rb') as source:
    assert hashlib.file_digest(source, 'sha256').hexdigest() == receipt['mapping_sha256']
Path('remote-audit.json').write_text(json.dumps({
    'baseline_files': count, 'changed': changed,
    'samples_verified': 3, 'mapping_hash_verified_after_run': True,
}, indent=2) + '\n')
PY
sha256sum build.log test.log export-build.log binaries.sha256 host.txt mapping-receipt.json export.time actual.jsonl actual.time remote-audit.json > report-files.sha256
tar -czf reports.tar.gz build.log test.log export-build.log binaries.sha256 host.txt mapping-receipt.json export.time actual.jsonl actual.time remote-audit.json report-files.sha256
