#!/usr/bin/env python3
"""Install the pinned PIL2 compiler's locked Node dependencies with receipts.

Runs npm ci only. No Rust/native build, setup, or proof is started. Output logs
and downloaded npm cache stay in the supplied private preservation directory.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess

COMPILER_COMMIT='503862ca92a7493623bca1bc331cdbfb9398e435'


def sha(path):
    with path.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work',type=Path,default=Path('/root/zisk-wrapper-rebuild-2026-12-03'))
    parser.add_argument('--preserve',type=Path,default=Path('/mnt/c/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03'))
    args=parser.parse_args()
    compiler=args.work/'upstream/pil2-compiler'
    commit=subprocess.check_output(['git','-C',str(compiler),'rev-parse','HEAD'],text=True).strip()
    if commit!=COMPILER_COMMIT: raise ValueError('unexpected compiler revision')
    subprocess.run(['git','-C',str(compiler),'diff','--exit-code','HEAD','--','package.json','package-lock.json','src/pil_parser.js'],check=True)
    paths=[compiler/'package.json',compiler/'package-lock.json',compiler/'src/pil_parser.js']
    before={str(path.relative_to(compiler)):sha(path) for path in paths}
    output=args.preserve/'prerequisites'/datetime.datetime.now(datetime.timezone.utc).strftime('npm-%Y%m%dT%H%M%SZ')
    output.mkdir(parents=True,exist_ok=False)
    cache=args.preserve/'npm-cache'
    env=dict(os.environ,NPM_CONFIG_CACHE=str(cache),NPM_CONFIG_AUDIT='false',NPM_CONFIG_FUND='false')
    command=['npm','ci','--no-audit','--no-fund']
    receipt={'schema':'zisk-pil2-npm-prerequisites-v1','compiler_revision':commit,'command':command,
             'cwd':str(compiler),'cache':str(cache),'node_version':subprocess.check_output(['node','--version'],text=True).strip(),
             'npm_version':subprocess.check_output(['npm','--version'],text=True).strip(),
             'inputs':before,'driver_sha256':sha(Path(__file__)),'success':False}
    (output/'command.json').write_text(json.dumps(receipt,indent=2)+'\n')
    with (output/'npm-ci.log').open('wb') as log:
        completed=subprocess.run(command,cwd=compiler,env=env,stdout=log,stderr=subprocess.STDOUT)
    after={str(path.relative_to(compiler)):sha(path) for path in paths}
    receipt.update(exit_code=completed.returncode,inputs_after=after,inputs_unchanged=before==after,
                   log_sha256=sha(output/'npm-ci.log'),success=completed.returncode==0 and before==after)
    # npm records every resolved dependency and integrity string here.
    installed=compiler/'node_modules/.package-lock.json'
    if installed.is_file():
        copy=output/'installed-package-lock.json'
        copy.write_bytes(installed.read_bytes())
        receipt['installed_lock_sha256']=sha(copy)
    (output/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({'receipt':str(output/'receipt.json'),**receipt},indent=2),flush=True)
    if not receipt['success']: raise SystemExit(1)


if __name__=='__main__':main()
