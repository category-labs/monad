"""Create the measured overlay from the previous integration's file list."""
import hashlib
import tarfile
from pathlib import Path

root = Path(__file__).resolve().parent
repos = root.parents[4]
names = [line.split('  ', 1)[1] for line in (root.parent / 'latency-size-experiment/source-files.sha256').read_text().splitlines()]
names += [
    "monad/zkvm/wrapper/adapter/src/bin/size_sweep.rs",
    "monad/zkvm/wrapper/adapter/Cargo.toml",
    "hypercat/hypercat/src/pcs/whir/profiling.rs",
    "hypercat/hypercat/src/ml_plonk/hyper/zk_snark/selectors.rs",
    "monad/zkvm/wrapper/adapter/src/lib.rs",
    "monad/zkvm/wrapper/adapter/src/public_selectors.rs",
    "monad/zkvm/wrapper/adapter/src/bin/selector_probe.rs",
    'hypercat/hypercat/src/pcs/whir/zk/base_case.rs',
    'hypercat/hypercat/src/ml_plonk/hyper/zk_snark/goldilocks_codec.rs',
    'hypercat/hypercat/src/pcs/whir/zk.rs',
    'hypercat/hypercat/src/pcs/whir/zk/pcs.rs',
    'hypercat/hypercat/src/pcs/whir/zk/verifier.rs',
    'hypercat/hypercat/src/pcs/whir/zk/codec.rs',
]
names = sorted(set(names))
with tarfile.open(root / 'source-overlay.tar.gz', 'w:gz') as archive:
    for name in names:
        archive.add(repos / name, arcname=name)
(root / 'source-files.sha256').write_text(''.join(
    hashlib.sha256((repos / name).read_bytes()).hexdigest() + '  ' + name + '\n'
    for name in names
))
print(hashlib.sha256((root / 'source-overlay.tar.gz').read_bytes()).hexdigest())
(root / 'archive.sha256').write_text(hashlib.sha256((root / 'source-overlay.tar.gz').read_bytes()).hexdigest() + '  incoming/source-overlay.tar.gz\n')
