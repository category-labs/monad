"""Pin the complete overlay on the accepted BLAKE3 grinding-margin sources."""
import hashlib
import json
import tarfile
from pathlib import Path

root = Path(__file__).resolve().parent
repos = root.parents[4]
baseline = {}
for file in ('profile/hypercat-source-tree.sha256',
             'profile/adapter-full-source-tree.sha256',
             'grinding-margin/source-files.sha256'):
    for line in (root.parent / file).read_text().splitlines():
        digest, name = line.split('  ', 1)
        baseline[name] = digest
changed = [name for name, digest in baseline.items()
           if hashlib.sha256((repos/name).read_bytes()).hexdigest() != digest]
added = ['hypercat/hypercat/src/crypto/aes_grinding.rs',
         'hypercat/hypercat/src/crypto/aes_grinding/x86.rs']
names = sorted(set(changed + added))
with tarfile.open(root/'source-overlay.tar.gz', 'w:gz') as archive:
    for name in names:
        archive.add(repos/name, arcname=name)
(root/'source-files.sha256').write_text(''.join(
    hashlib.sha256((repos/name).read_bytes()).hexdigest()+'  '+name+'\n'
    for name in names), newline='\n')
(root/'baseline-files.sha256').write_text(''.join(
    digest+'  '+name+'\n' for name, digest in sorted(baseline.items())), newline='\n')
(root/'archive.sha256').write_text(
    hashlib.sha256((root/'source-overlay.tar.gz').read_bytes()).hexdigest()
    +'  incoming/source-overlay.tar.gz\n', newline='\n')
(root/'source-audit.json').write_text(json.dumps({
    'baseline_files':len(baseline), 'changed':changed, 'added':added,
    'base':'accepted grinding-margin sources plus exact overlay',
}, indent=2)+'\n')
print(json.dumps({'changed': changed, 'added': added}, indent=2))
