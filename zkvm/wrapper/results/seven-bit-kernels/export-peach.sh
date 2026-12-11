#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$HOME/.cache/zisk-wrapper-seven-bit
cd "$root"
python3 - <<'PY'
import hashlib
import json
from pathlib import Path

root = Path.cwd()
baseline = Path.home() / '.cache/zisk-wrapper-phase3-profile/src'
manifest = baseline / 'provenance/hypercat-source-tree.sha256'
expected = {
    'hypercat/hypercat/src/lib.rs',
    'hypercat/hypercat/src/ml_plonk.rs',
    'hypercat/hypercat/src/ml_plonk/hyper.rs',
    'hypercat/hypercat/src/ml_plonk/hyper/mulperm.rs',
}
changed = []
count = 0
for line in manifest.read_text().splitlines():
    sha, name = line.split('  ', 1)
    count += 1
    actual = hashlib.sha256((root / name).read_bytes()).hexdigest()
    if actual != sha:
        changed.append(name)
assert set(changed) == expected, changed
full = [json.loads(line) for line in (root / 'full.jsonl').read_text().splitlines()]
assert len(full) == 3 and all(row['verified'] for row in full[1:])
assert 'exit_status=0' in (root / 'full.time').read_text()
(root / 'remote-audit.json').write_text(json.dumps({
    'baseline_files': count, 'changed': changed,
    'full_samples_verified': 2,
}, indent=2) + '\n')
PY
sha256sum build.log test.log default-check.log binary.sha256 host.txt reduced.jsonl full.jsonl full.time remote-audit.json > report-files.sha256
tar -czf reports.tar.gz build.log test.log default-check.log binary.sha256 host.txt reduced.jsonl full.jsonl full.time remote-audit.json report-files.sha256
