"""Preserve an already completed DMA compiler, without its build objects.

The archive retains absolute symlinks and configured xPack paths. It is not a
standalone relocatable toolchain: restore xPack and the prefix at recorded paths.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import stat
import subprocess
import sys
import tarfile

sys.dont_write_bytecode = True
from wrapper_receipts import copy_verified, inventory, json_new, outside_git, preserve_tree, sha

NAMES = ['riscv.h','riscv.md','riscv.opt','riscv-protos.h','riscv-string.cc']
XPACK_SHA = 'aaaa8060c914851a3e5ee1ba82cc3d6f80972f90638a05c6e823a37557a33758'


def prefix_inventory(prefix, xpack):
    records = []
    for directory, children, names in os.walk(prefix, followlinks=False):
        for path in [Path(directory), *(Path(directory) / n for n in sorted(children + names))]:
            if path != Path(directory) and path.is_dir() and not path.is_symlink():
                continue
            item = path.lstat()
            record = {'path':str(path.relative_to(prefix.parent)), 'mode':stat.S_IMODE(item.st_mode),
                      'mtime_ns':item.st_mtime_ns}
            if stat.S_ISLNK(item.st_mode):
                target = os.readlink(path)
                resolved = path.resolve(strict=True)
                if not (resolved.is_relative_to(prefix) or resolved.is_relative_to(xpack)):
                    raise ValueError(f'unexpected external symlink: {path} -> {target}')
                record.update(kind='symlink', target=target, resolved_path=str(resolved))
            elif stat.S_ISDIR(item.st_mode):
                record.update(kind='directory')
            elif stat.S_ISREG(item.st_mode):
                record.update(kind='file', bytes=item.st_size, sha256=sha(path))
            else:
                raise ValueError(f'unsupported toolchain member: {path}')
            records.append(record)
    return sorted(records, key=lambda x:x['path'])


def archive_prefix(prefix, records, archive):
    partial = archive.with_name(archive.name + '.partial')
    with tarfile.open(partial, 'w', format=tarfile.PAX_FORMAT) as tar:
        for record in records:
            info = tarfile.TarInfo(record['path'])
            info.mode = record['mode']
            info.mtime = record['mtime_ns'] // 1_000_000_000
            if record['kind'] == 'symlink':
                info.type = tarfile.SYMTYPE
                info.linkname = record['target']
                tar.addfile(info)
            elif record['kind'] == 'directory':
                info.type = tarfile.DIRTYPE
                tar.addfile(info)
            else:
                info.size = record['bytes']
                with (prefix.parent / record['path']).open('rb') as source:
                    tar.addfile(info, source)
    with partial.open('rb') as stream:
        os.fsync(stream.fileno())
    expected = {record['path']:record for record in records}
    seen = set()
    with tarfile.open(partial, 'r') as tar:
        for item in tar:
            if item.name in seen or item.name not in expected or '..' in PurePosixPath(item.name).parts:
                raise ValueError('unexpected archive member')
            seen.add(item.name)
            record = expected[item.name]
            if item.mode != record['mode']:
                raise ValueError('archive mode mismatch')
            if record['kind'] == 'file':
                if not item.isfile() or item.size != record['bytes']:
                    raise ValueError('archive regular-file mismatch')
                with tar.extractfile(item) as stream:
                    if hashlib.file_digest(stream, 'sha256').hexdigest() != record['sha256']:
                        raise ValueError('archive member failed read-back hash')
            elif record['kind'] == 'symlink':
                if not item.issym() or item.linkname != record['target']:
                    raise ValueError('archive symlink mismatch')
            elif not item.isdir():
                raise ValueError('archive directory mismatch')
    if seen != set(expected):
        raise ValueError('archive omitted a member')
    os.replace(partial, archive)
    return {'bytes':archive.stat().st_size, 'sha256':sha(archive), 'all_members_read_back_verified':True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dma-work', type=Path, required=True)
    parser.add_argument('--private', type=Path, required=True)
    parser.add_argument('--monad-source', type=Path, required=True)
    args = parser.parse_args()
    os.umask(0o077)
    work = args.dma_work.resolve(strict=True)
    private = outside_git(args.private)
    prefix = work / 'zisk-dma-gcc-15.2.0'
    xpack = work / 'xpack-riscv-none-elf-gcc-15.2.0-1'
    if not (work / 'compiler.sha256').is_file():
        raise ValueError('completed compiler receipt is missing')
    output = private / 'dma/installed-toolchain'
    output.mkdir(mode=0o700)
    for name in ['compiler.sha256','patched-sources.sha256','patches.sha256']:
        checked = subprocess.run(['sha256sum','--check','--strict',str(work / name)], capture_output=True)
        (output / (name + '.check.log')).write_bytes(checked.stdout + checked.stderr)
        if checked.returncode:
            raise ValueError(f'{name} does not verify')
    reference_archive = private / 'dma/downloads/xpack-riscv-none-elf-gcc-15.2.0-1-linux-x64.tar.gz'
    if sha(reference_archive) != XPACK_SHA:
        raise ValueError('preserved xPack archive differs from authenticated download')
    before = prefix_inventory(prefix, xpack)
    json_new(output / 'prefix-members.json', before)
    archive = archive_prefix(prefix, before, output / 'zisk-dma-gcc-15.2.0.tar')
    if before != prefix_inventory(prefix, xpack):
        raise ValueError('installed compiler changed while preserving')
    for name in ['forward-port','failed-prepare-before-forwardport','logs']:
        preserve_tree(work / name, output / name)
    for name in ['compiler.sha256','patched-sources.sha256','patches.sha256','dma-probe.cpp','dma-probe.s']:
        copy_verified(work / name, output / name)
    for name in NAMES:
        copy_verified(work / 'src/gcc-15.2.0/gcc/config/riscv' / name, output / 'patched-source' / name)
    build = work / 'build-gcc-15.2.0'
    for directory, _, names in os.walk(build):
        for name in names:
            if name in ('config.log','config.status','config.cache','configargs.h'):
                source = Path(directory) / name
                copy_verified(source, output / 'configure' / source.relative_to(build))
    patch_dir = args.monad_source / 'zkvm/toolchain/zisk-dma-gcc'
    for path in sorted(patch_dir.glob('000[123]-*')):
        copy_verified(path, output / 'input-patches' / path.name)
    for name in ['monad_fixture_dma.sh','monad_fixture_forward_port.py','preserve_dma.py','wrapper_receipts.py']:
        copy_verified(Path(__file__).with_name(name), output / 'scripts' / name)
    for name in ['bin/riscv-none-elf-gcc','bin/riscv-none-elf-g++','libexec/gcc/riscv-none-elf/15.2.0/cc1plus']:
        result = subprocess.run(['ldd',str(prefix / name)], capture_output=True)
        (output / ('ldd-' + Path(name).name + '.txt')).write_bytes(result.stdout + result.stderr)
        if result.returncode:
            raise ValueError('runtime dependency inventory failed')
    restore = f'''Restore on Linux at the recorded absolute paths; this tar is not standalone.
1. Verify the archive hashes in manifest.json.
2. Extract the authenticated xPack archive {reference_archive} into {work}.
3. Extract zisk-dma-gcc-15.2.0.tar into {work} with symlinks preserved.
4. Verify prefix-members.json regular-file hashes and symlink targets before use.
5. Install the host runtime dependencies recorded in the ldd reports.

The compiler was configured with absolute --with-as/--with-ld xPack paths.
Its RV64 include/library/bin grafts and compiler aliases contain absolute links.
Relocation to a different directory has not been validated. The source download,
forward-port patch, configure logs, successful DMA assembly probe and build logs
are retained; disposable GCC object files are intentionally absent.
The root task confirmed the build exited zero before this preservation run.
'''
    (output / 'RESTORE.txt').write_text(restore)
    json_new(output / 'manifest.json', {'format':'preserved-zisk-dma-toolchain-v1',
        'installed_prefix':str(prefix),'xpack_prefix':str(xpack),'archive':archive,
        'xpack_archive':{'path':str(reference_archive),'sha256':XPACK_SHA},
        'monad_revision':subprocess.check_output(['git','-C',str(args.monad_source),'rev-parse','HEAD'],text=True).strip(),
        'prefix_stable_during_preservation':True,'standalone_toolchain':False,
        'source_script_snapshot_scope':'Current checked-in orchestration plus preserved executed shell traces and forward-port receipt.',
        'disposable_build_objects_preserved':False,'off_machine_backup':False,'files':inventory(output)})
    print(json.dumps({'manifest':str(output / 'manifest.json'),'archive':archive,'members':len(before)}))


if __name__ == '__main__':
    main()
