"""Build offline, then run only full-source lowering with a memory limit."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import resource
import subprocess


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--root',type=Path,required=True)
    ap.add_argument('--attempt',required=True)
    ap.add_argument('--address-space-gib',type=int,default=6)
    a=ap.parse_args()
    if not a.attempt.isalnum() or not 2<=a.address_space_gib<=12:
        raise ValueError('Invalid attempt name or memory limit')
    root=a.root.resolve()
    out=root/a.attempt
    if out.exists():
        raise RuntimeError('Preserve prior attempts; use a new name')
    source=root/'source'
    receipt=json.loads((root/'SOURCE.json').read_text())
    for name,record in receipt['assembled_unmodified_source'].items():
        expected=receipt['application_overlay'].get(name,record['sha256'])
        if sha256((source/name).read_bytes()).hexdigest()!=expected:
            raise RuntimeError('Prepared source changed: '+name)
    for name,expected in receipt['application_overlay'].items():
        if sha256((source/name).read_bytes()).hexdigest()!=expected:
            raise RuntimeError('Overlay changed: '+name)
    deps=root/'dependencies'
    if (deps/'FAILED.json').exists():
        raise RuntimeError('Dependency restoration failed')
    restored=json.loads((deps/'RESTORE.json').read_text())
    for name,record in restored['files'].items():
        if sha256((deps/name).read_bytes()).hexdigest()!=record['sha256']:
            raise RuntimeError('Dependency changed: '+name)
    out.mkdir(mode=0o700)
    env=dict(os.environ)
    env.update(restored['build_environment'])
    env['CARGO_TARGET_DIR']=str(root/'target')
    bridge=source/'monad/zkvm/wrapper/plonky2_bridge'
    cargo=Path(restored['toolchain_root'])/'bin/cargo'
    command=[str(cargo),'build','--locked','--offline','--release','--bin','foundation_direct_preflight']
    print('Building the authenticated direct compiler offline',flush=True)
    with (out/'build.log').open('w') as log:
        p=subprocess.run(command,cwd=bridge,env=env,stdout=log,stderr=subprocess.STDOUT)
    if p.returncode:
        print((out/'build.log').read_text()[-12000:],flush=True)
        p.check_returncode()
    binary=root/'target/release/foundation_direct_preflight'
    binary_hash=sha256(binary.read_bytes()).hexdigest()
    report=out/'preflight.json'
    command=['/usr/bin/time','-v','-o',str(out/'resources.txt'),str(binary),
        str(root/'inputs/source.r1cs'),str(root/'inputs/profile.json'),str(report)]
    def limit():
        cap=a.address_space_gib*2**30
        resource.setrlimit(resource.RLIMIT_AS,(cap,cap))
    print('Constructing the full source circuit; fixed preprocessing is disabled',flush=True)
    with (out/'preflight.log').open('w') as log:
        p=subprocess.run(command,cwd=bridge,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=limit)
    if p.returncode:
        print((out/'preflight.log').read_text()[-12000:],flush=True)
        p.check_returncode()
    result=json.loads(report.read_text())
    actual_lock=sha256((bridge/'Cargo.lock').read_bytes()).hexdigest()
    if actual_lock!=receipt['application_overlay']['monad/zkvm/wrapper/plonky2_bridge/Cargo.lock']:
        raise RuntimeError('Locked build changed its lock file')
    result_receipt={'status':'full_source_lowered','cargo_locked':True,'cargo_offline':True,
        'binary_sha256':binary_hash,'report_sha256':sha256(report.read_bytes()).hexdigest(),
        'address_space_limit_bytes':a.address_space_gib*2**30,
        'padded_rows':result['compiler']['leaf_row_prediction']['padded_rows'],
        'source_witness_read':False,'proof_generated':False,'full_registration_constructed':False,
        'backend_modified':False,'goal_closed':False}
    (out/'receipt.json').write_text(json.dumps(result_receipt,indent=2)+'\n')
    print(json.dumps(result_receipt,indent=2),flush=True)


if __name__=='__main__':
    main()
