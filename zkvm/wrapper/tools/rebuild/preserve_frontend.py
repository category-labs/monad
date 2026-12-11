"""Preserve the completed pinned frontend; never builds or proves anything."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True
from wrapper_receipts import copy_verified, inventory, json_new, outside_git, preserve_tree, sha

REVISION = '8db05c95d94d40ddb08547afc6b96d36a541a869'


def capture(output, name, argv, cwd=None):
    result = subprocess.run(list(map(str, argv)), cwd=cwd, capture_output=True)
    (output / (name + '.stdout')).write_bytes(result.stdout)
    (output / (name + '.stderr')).write_bytes(result.stderr)
    record = {'argv':list(map(str, argv)), 'exit_code':result.returncode}
    json_new(output / (name + '.json'), record)
    if result.returncode:
        raise RuntimeError(f'{name} failed; preserved its output')
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work', type=Path, required=True)
    parser.add_argument('--preserve', type=Path, required=True)
    args = parser.parse_args()
    os.umask(0o077)
    source = args.work / 'upstream/pil2-proofman'
    private = outside_git(args.preserve)
    output = private / 'frontend-tools'
    output.mkdir(mode=0o700)
    commands = output / 'commands'
    commands.mkdir()
    revision = capture(commands, 'git-head', ['git','-C',source,'rev-parse','HEAD']).decode().strip()
    if revision != REVISION:
        raise ValueError('unexpected ProofMan revision')
    patch = Path(__file__).resolve().parent.parent / 'final_compressed/proofman-frontend-only.patch'
    copy_verified(patch, output / patch.name)
    changed = capture(commands, 'git-changed-files', ['git','-C',source,'diff','--name-only','HEAD']).decode().splitlines()
    expected_paths = re.findall(r'^\+\+\+ b/(.+)$', patch.read_text(), re.MULTILINE)
    if sorted(changed) != sorted(expected_paths):
        raise ValueError('tracked source changes are not exactly the frontend patch paths')
    # Reapply the exact patch to clean Git blobs in a private directory, then
    # byte-compare every modified current source against those expected files.
    expected = output / 'expected-patched-source'
    for name in expected_paths:
        content = subprocess.check_output(['git','-C',str(source),'show',f'HEAD:{name}'])
        target = expected / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(content)
    capture(commands, 'apply-to-clean-blobs', ['git','apply','--no-index',patch], cwd=expected)
    for name in expected_paths:
        if sha(expected / name) != sha(source / name):
            raise ValueError(f'additional source modification: {name}')
    (output / 'source.diff').write_bytes(capture(commands, 'git-diff', ['git','-C',source,'diff','--binary','HEAD']))
    capture(commands, 'git-status', ['git','-C',source,'status','--porcelain'])
    for name in ['Cargo.toml','Cargo.lock','provers/starks-lib-c/build.rs','pil2-stark/Makefile',
                 'setup/pil2-stark/Cargo.toml','setup/circom/Makefile']:
        copy_verified(source / name, output / 'source-inputs' / name)
    binary = output / 'proofman-setup'
    binary_record = copy_verified(args.work / 'cargo-target/release/proofman-setup', binary)
    binary.chmod(0o755)
    copy_verified(source / 'setup/circom/circom', output / 'circom')
    (output / 'circom').chmod(0o755)
    capture(commands, 'frontend-help', [binary,'--help'])
    frontend_help = capture(commands, 'frontend-only-help', [binary,'setup-compressed-final','--help'])
    if b'--frontend-only' not in frontend_help:
        raise ValueError('preserved executable lacks frontend-only mode')
    capture(commands, 'circom-version', [output / 'circom','--version'])
    dynamic = capture(commands, 'ldd', ['ldd',binary]).decode()
    runtime = []
    for library in sorted(set(re.findall(r'(?:=>\s+|^\s*)(/\S+)\s+\(', dynamic, re.MULTILINE))):
        path = Path(library).resolve(strict=True)
        runtime.append({'path':library,'resolved_path':str(path),'bytes':path.stat().st_size,'sha256':sha(path)})
    for name, argv in [('g++-version',['g++','--version']),('gcc-version',['gcc','--version']),
                       ('nasm-version',['nasm','--version']),('protoc-version',['protoc','--version']),
                       ('mpi-version',['mpicc','--showme:version']),('packages',['dpkg-query','-W'])]:
        capture(commands, name, argv)
    stage = preserve_tree(private / 'stages/frontend-build-03', output / 'successful-build-stage')
    # The global log may receive later extractor entries. Preserve one byte
    # snapshot, without claiming that this live source remained unchanged.
    make_log = private / 'build-logs/native-make.jsonl'
    (output / 'native-make-snapshot.jsonl').write_bytes(make_log.read_bytes())
    copy_verified(Path(__file__).resolve(), output / 'preservation-driver.py')
    copy_verified(Path(__file__).with_name('wrapper_receipts.py'), output / 'wrapper_receipts.py')
    json_new(output / 'manifest.json', {
        'format':'preserved-zisk-frontend-tools-v1','proofman_revision':revision,
        'frontend_patch_only':True,'modified_source_files':expected_paths,
        'binary':binary_record,'binary_path':str(binary),'runtime_libraries':runtime,
        'successful_build_receipt':stage,'native_build_scheduling':'shared process-local make lock; two native jobs',
        'source_patch_changes_protocol_parameters':False,'help_smokes_passed':True,
        'captured_unix':time.time(),'files':inventory(output),'off_machine_backup':False})
    print(json.dumps({'manifest':str(output / 'manifest.json'),'binary':binary_record,'frontend_patch_only':True}))


if __name__ == '__main__':
    main()
