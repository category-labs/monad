#!/usr/bin/env bash
# Extract already downloaded, receipted public inputs. No build/setup/proof.
set -euo pipefail
downloads="${1:-/mnt/c/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03/downloads}"
work="${2:-/root/zisk-wrapper-rebuild-2026-12-03}"
mkdir -p "$work/upstream"
python3 - "$downloads" "$work/upstream" <<'PY'
import hashlib, json, pathlib, tarfile
import copy
import sys
downloads, root = map(pathlib.Path, sys.argv[1:])
entries = [
 ('zisk-306a9c934ba4947b1d586d69b67120f8b4c41466.tar.gz', 'zisk', True),
 ('pil2-proofman-8db05c95d94d40ddb08547afc6b96d36a541a869.tar.gz', 'pil2-proofman', True),
 ('blst-806515251de5cfb9761ad12eb2f2f151b1ad0277.tar.gz', 'pil2-proofman/pil2-stark/external/blst', True),
 ('sppark-a0c37757c9320823a0cba5922a7f5401599062e8.tar.gz', 'pil2-proofman/pil2-stark/external/sppark', True),
 ('pil2-compiler-503862ca92a7493623bca1bc331cdbfb9398e435.tar.gz', 'pil2-compiler', True),
 ('cargo_zisk_linux_amd64-v1.3.1-alpha.tar.gz', 'zisk-bundle', False),
 ('rust-toolchain-x86_64-unknown-linux-gnu-zisk-4.0.0.tar.gz', 'guest-toolchain', False),
]
for filename, relative, strip in entries:
    source = downloads / filename
    receipt = json.loads(source.with_name(source.name + '.receipt.json').read_text())
    with source.open('rb') as f:
        actual = hashlib.file_digest(f, 'sha256').hexdigest()
    if actual != receipt['sha256'] or source.stat().st_size != receipt['bytes']:
        raise ValueError(f'archive no longer matches receipt: {source}')
    target = root / relative
    marker = target / '.rebuild-extracted.json'
    if marker.is_file():
        if json.loads(marker.read_text())['archive_sha256'] != actual:
            raise ValueError(f'extraction marker mismatch: {target}')
        print('Already extracted:', target, flush=True)
        continue
    if target.exists() and any(target.iterdir()):
        raise ValueError(f'refusing to overwrite unmarked nonempty directory: {target}')
    target.mkdir(parents=True, exist_ok=True)
    with tarfile.open(source) as archive:
        members = []
        for original in archive:
            item = copy.copy(original)
            parts = pathlib.PurePosixPath(item.name).parts
            if strip:
                parts = parts[1:]
            if not parts:
                continue
            item.name = '/'.join(parts)
            if relative == 'zisk-bundle' and item.name in ('bin/cargo-zisk-gpu', 'bin/cargo-zisk-dev-gpu', 'bin/zisk-worker-gpu'):
                continue
            members.append(item)
        archive.extractall(target, members=members, filter='data')
    marker.write_text(json.dumps({'archive':filename, 'archive_sha256':actual, 'gpu_binaries_omitted':relative=='zisk-bundle'}, indent=2)+'\n')
    print('Extracted:', target, flush=True)
bundle = root / 'zisk-bundle' / 'bin'
for link, destination in [('cargo-zisk','cargo-zisk-cpu'), ('cargo-zisk-dev','cargo-zisk-dev-cpu')]:
    path = bundle / link
    if not path.exists(): path.symlink_to(destination)
print('Ready: no installed global defaults were changed.', flush=True)
PY
