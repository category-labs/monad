"""Check the local measured source overlay against the accepted profile base."""
import hashlib
import json
import tarfile
from pathlib import Path

root = Path(__file__).resolve().parent
repos = root.parents[4]
changed = []
count = 0
manifests = {}
for name in ('hypercat-source-tree.sha256', 'adapter-full-source-tree.sha256'):
    path = root.parent / 'profile' / name
    manifests[name] = hashlib.sha256(path.read_bytes()).hexdigest()
    for line in path.read_text().splitlines():
        sha, source = line.split('  ', 1)
        count += 1
        if hashlib.sha256((repos / source).read_bytes()).hexdigest() != sha:
            changed.append(source)
overlay = {}
for line in (root / 'source-files.sha256').read_text().splitlines():
    sha, name = line.split('  ', 1)
    assert hashlib.sha256((repos / name).read_bytes()).hexdigest() == sha, name
    overlay[name] = sha
assert set(changed) <= set(overlay), changed
with tarfile.open(root / 'source-overlay.tar.gz') as archive:
    assert set(archive.getnames()) == set(overlay)
    for name, sha in overlay.items():
        assert hashlib.sha256(archive.extractfile(name).read()).hexdigest() == sha, name
result = {
    'baseline_files': count,
    'baseline_manifests': manifests,
    'changed': changed,
    'source_overlay_files': len(overlay),
    'source_overlay_sha256': hashlib.sha256((root / 'source-overlay.tar.gz').read_bytes()).hexdigest(),
    'local_sources_match_overlay': True,
}
previous = dict(line.split('  ', 1)[::-1] for line in
    (root.parent / 'latency-size-experiment/source-files.sha256').read_text().splitlines())
result['delta_from_latency_size_overlay'] = {
    'changed': [name for name, sha in overlay.items() if name in previous and sha != previous[name]],
    'added': [name for name in overlay if name not in previous],
}
(root / 'source-audit.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
