"""Prepare a source-only direct compiler from authenticated preserved sources.

Run on Linux for the preserved Hypercat native dependencies. The backend is
copied exactly; only the application's configuration and row predictor change.
No private application witness is read.
"""
import argparse
import difflib
from hashlib import sha256
import json
from pathlib import Path
import tomllib


def checked(path, record):
    data=path.read_bytes()
    if len(data)!=record['bytes'] or sha256(data).hexdigest()!=record['sha256']:
        raise RuntimeError('Source differs: '+str(path))
    return data


def once(text, old, new):
    if text.count(old)!=1:
        raise RuntimeError('Unexpected source anchor: '+old[:80])
    return text.replace(old,new)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--frozen-root',type=Path,required=True)
    ap.add_argument('--inventory',type=Path,required=True)
    ap.add_argument('--backend-root',type=Path,required=True)
    ap.add_argument('--artifacts',type=Path,required=True)
    ap.add_argument('--output',type=Path,required=True)
    a=ap.parse_args()
    docs=Path(__file__).resolve().parent.parent
    authority=json.loads((docs/'results/plonky2-foundation-v1-compiler-certificate.json').read_text())
    if sha256(a.inventory.read_bytes()).hexdigest()!=authority['source_inventory_sha256']:
        raise RuntimeError('Frozen inventory differs')
    if a.output.exists():
        raise RuntimeError('Use a new private output directory')
    inventory=json.loads(a.inventory.read_text())
    originals={r['path']:checked(a.frozen_root/r['path'],r) for r in inventory}
    backend=json.loads((docs/'results/plonky2-foundation-v1-source.json').read_text())['source_files']
    backend_data={name:checked(a.backend_root/name,record) for name,record in backend.items()}
    a.output.mkdir(parents=True,mode=0o700)
    source=a.output/'source'
    records={}
    for name,data in originals.items():
        if name.startswith('plonky2/'):
            continue
        target=source/name
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(data)
        records[name]={'bytes':len(data),'sha256':sha256(data).hexdigest()}
    for name,data in backend_data.items():
        target=source/'plonky2'/name
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(data)
        records['plonky2/'+name]={'bytes':len(data),'sha256':sha256(data).hexdigest()}
    bridge=source/'monad/zkvm/wrapper/plonky2_bridge'
    compiler=bridge/'src/compiler.rs'
    before=compiler.read_text()
    after=once(before,'CircuitBuilder::new(CircuitConfig::standard_recursion_zk_config())',
        'CircuitBuilder::new(foundation_config())')
    after=once(after,'        leaf_zero_knowledge: true,','        leaf_zero_knowledge: false,')
    start=after.index('fn predict_leaf_rows(')
    end=after.index('\n#[inline]\nfn convert(',start)
    after=after[:start]+'''fn foundation_config() -> CircuitConfig {
    let mut config = CircuitConfig::standard_recursion_config();
    config.num_routed_wires = 37;
    config.fri_config.rate_bits = 11;
    config.fri_config.cap_height = 0;
    config.fri_config.num_query_rounds = 13;
    config.fri_config.proof_of_work_bits = 32;
    config.fri_config.reduction_strategy =
        plonky2::fri::reduction_strategies::FriReductionStrategy::Fixed(vec![4, 3]);
    config
}

fn predict_leaf_rows(builder: &CircuitBuilder<F, D>) -> Result<LeafRowPrediction> {
    ensure!(builder.config == foundation_config()
        && builder.num_public_inputs() == PUBLIC_WORDS && builder.num_luts() == 0,
        "row prediction requires the foundation direct configuration");
    let (distinct_constant_targets, existing_constant_slots) = builder.constant_target_counts();
    ensure!(existing_constant_slots == 0, "unexpected preallocated constant slots");
    let public_input_hash_rows = PUBLIC_WORDS.div_ceil(8);
    let public_input_gate_rows = 1;
    let constant_rows = distinct_constant_targets.div_ceil(builder.config.num_constants);
    let rows_before_blinding = builder.num_gates()
        .checked_add(public_input_hash_rows + public_input_gate_rows)
        .and_then(|n| n.checked_add(constant_rows))
        .ok_or_else(|| anyhow!("row prediction overflow"))?;
    // The separate terminal builder appends 32 ordinary rows and 240 pairs.
    // This legacy field name records terminal masks here, never stock blinding.
    let zero_knowledge_blinding_rows = 32 + 2 * 240;
    let padded_rows = rows_before_blinding.checked_add(zero_knowledge_blinding_rows)
        .and_then(|n| n.checked_next_power_of_two())
        .ok_or_else(|| anyhow!("row prediction overflow"))?;
    Ok(LeafRowPrediction {
        distinct_constant_targets, constant_rows, public_input_hash_rows,
        public_input_gate_rows, rows_before_blinding, zero_knowledge_blinding_rows,
        padded_rows, degree_bits: padded_rows.ilog2() as usize,
    })
}
''' + after[end:]
    compiler.write_text(after)
    (a.output/'compiler.patch').write_text(''.join(difflib.unified_diff(
        before.splitlines(True),after.splitlines(True),fromfile='preserved/compiler.rs',tofile='foundation/compiler.rs')))
    binpath=bridge/'src/bin/foundation_direct_preflight.rs'
    binpath.parent.mkdir(parents=True,exist_ok=True)
    binpath.write_bytes((docs/'tools/foundation_direct_preflight.rs').read_bytes())
    lock=bridge/'Cargo.lock'
    oldlock=lock.read_text()
    (a.output/'original-bridge.Cargo.lock').write_bytes(lock.read_bytes())
    parts=oldlock.split('[[package]]')
    count=0
    for i,part in enumerate(parts):
        if part.startswith('\nname = "plonky2"\n'):
            if '\n "tiny-keccak",\n' not in part:
                parts[i]=once(part,'\n "static_assertions",\n','\n "static_assertions",\n "tiny-keccak",\n')
            count+=1
    if count!=1:
        raise RuntimeError('Expected one locked Plonky2 package')
    newlock='[[package]]'.join(parts)
    # Only add the new backend's already-locked direct dependency edge.
    oldpackages=tomllib.loads(oldlock)['package']
    newpackages=tomllib.loads(newlock)['package']
    for old,new in zip(oldpackages,newpackages,strict=True):
        expected=dict(old)
        if old['name']=='plonky2':
            expected['dependencies']=sorted([*old['dependencies'],'tiny-keccak'])
        if new!=expected:
            raise RuntimeError('Unexpected lock change')
    lock.write_text(newlock)
    (a.output/'bridge-lock.patch').write_text(''.join(difflib.unified_diff(
        oldlock.splitlines(True),newlock.splitlines(True),fromfile='preserved/Cargo.lock',tofile='foundation/Cargo.lock')))
    inputs=a.output/'inputs'
    inputs.mkdir()
    for name,outname in [('phase1/final-compressed-export/build/vadcop_final_compressed.r1cs','source.r1cs'),
                         ('registration/20261208/profile.json','profile.json')]:
        (inputs/outname).write_bytes(checked(a.artifacts/name,authority['artifacts'][name]))
    modified={'monad/zkvm/wrapper/plonky2_bridge/src/compiler.rs':sha256(compiler.read_bytes()).hexdigest(),
        'monad/zkvm/wrapper/plonky2_bridge/Cargo.lock':sha256(lock.read_bytes()).hexdigest(),
        'monad/zkvm/wrapper/plonky2_bridge/src/bin/foundation_direct_preflight.rs':sha256(binpath.read_bytes()).hexdigest()}
    receipt={'original_source_files_verified':len(inventory),'backend_source_files_verified':len(backend),
        'assembled_unmodified_source':records,'application_overlay':modified,
        'backend_modified':False,'private_witness_read':False,'full_registration_constructed':False}
    (a.output/'SOURCE.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({k:v for k,v in receipt.items() if k!='assembled_unmodified_source'},indent=2),flush=True)


if __name__=='__main__':
    main()
