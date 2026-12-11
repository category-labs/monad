"""Create the measured overlay from the previous integration's file list."""
import hashlib
import tarfile
from pathlib import Path

root = Path(__file__).resolve().parent
repos = root.parents[4]
names = [line.split('  ', 1)[1] for line in (root.parent / 'x-message-full/source-files.sha256').read_text().splitlines()]
names += [
    'hypercat/hypercat/src/ml_plonk/hyper/mulperm/first_messages.rs',
    'hypercat/hypercat/src/ml_plonk/hyper/mulperm/first_actual.rs',
    'hypercat/hypercat/examples/mulperm_first_actual.rs',
    'hypercat/hypercat/src/ml_plonk/hyper/profiling.rs',
]
with tarfile.open(root / 'source-overlay.tar.gz', 'w:gz') as archive:
    for name in names:
        archive.add(repos / name, arcname=name)
(root / 'source-files.sha256').write_text(''.join(
    hashlib.sha256((repos / name).read_bytes()).hexdigest() + '  ' + name + '\n'
    for name in names
))
print(hashlib.sha256((root / 'source-overlay.tar.gz').read_bytes()).hexdigest())
