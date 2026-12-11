"""Freeze only the selector experiment overlay; the base is compact-values."""
import hashlib
import tarfile
from pathlib import Path

root = Path(__file__).resolve().parent
repos = root.parents[4]
names = [
    'monad/zkvm/wrapper/adapter/src/lib.rs',
    'monad/zkvm/wrapper/adapter/src/public_selectors.rs',
    'monad/zkvm/wrapper/adapter/src/bin/selector_probe.rs',
]
with tarfile.open(root / 'source-overlay.tar.gz', 'w:gz') as archive:
    for name in names:
        archive.add(repos / name, arcname=name)
(root / 'source-files.sha256').write_text(''.join(
    hashlib.sha256((repos / name).read_bytes()).hexdigest() + '  ' + name + '\n'
    for name in names
))
digest = hashlib.sha256((root / 'source-overlay.tar.gz').read_bytes()).hexdigest()
(root / 'archive.sha256').write_text(digest + '  incoming/source-overlay.tar.gz\n')
print(digest)
