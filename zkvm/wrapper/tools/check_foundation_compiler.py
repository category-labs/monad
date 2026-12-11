#!/usr/bin/env python3
"""Check preserved compiler provenance and all public R1CS structure; no witness.

The companion note proves semantic projection. This inventory establishes
which source and public artifact that proof addresses, not its logical steps.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import struct

import r1cs_census

DOCS = Path(__file__).resolve().parents[1]
INVENTORY_HASH = 'd7ce67f23e8a10eec4e1ca7264026fed5e807a3808e1c7f82d4f6f32933d9c0e'
R1CS_HASH = '6f0e13ff0c7e7d655bf8681fa03ed8a366be99a6688d80cc168835314f541312'
PROFILE_HASH = '439f3931e799a7c54d9cd46108b352d9472520ae718fa5e2f20bf8ebc3da6755'
PROGRAM = [8194579440936376595, 16253681800075274608, 3966714102746242643, 12563738594351712436]
ARITIES = {'CMul': 9, 'Poseidon2_16': 32, 'CustPoseidon2_16': 34,
           'EvPol4': 27, 'FFT4': 24, 'TreeSelector4': 17, 'SelectValueArity4': 22}
EXPECTED_COUNTS = {'CMul': 8524, 'Poseidon2_16': 1446, 'CustPoseidon2_16': 2430,
                   'EvPol4': 756, 'FFT4': 1536, 'TreeSelector4': 1458, 'SelectValueArity4': 2052}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--frozen-root', type=Path, required=True)
    parser.add_argument('--inventory', type=Path, required=True)
    parser.add_argument('--backend-root', type=Path, required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    require(not args.output.exists(), 'select a new output path')
    require(digest(args.inventory) == INVENTORY_HASH, 'frozen source inventory pin')
    selected = {}
    prefixes = ('monad/zkvm/wrapper/plonky2_bridge/', 'monad/zkvm/wrapper/adapter/')
    extra = {'plonky2/plonky2/src/plonk/circuit_data.rs'}
    for record in json.loads(args.inventory.read_text()):
        name = record['path']
        if not (name in extra or (name.startswith(prefixes)
                                 and (name.endswith('.rs') or Path(name).name in ('Cargo.toml', 'Cargo.lock')))):
            continue
        data = (args.frozen_root/name).read_bytes()
        require(len(data) == record['bytes'] and sha256(data).hexdigest() == record['sha256'],
                'frozen source differs: '+name)
        selected[name] = {'bytes': len(data), 'sha256': record['sha256']}
    require('monad/zkvm/wrapper/plonky2_bridge/src/compiler.rs' in selected, 'compiler source selected')
    manifest_path = DOCS/'results/plonky2-foundation-v1-source.json'
    manifest = json.loads(manifest_path.read_text())
    for name, record in manifest['source_files'].items():
        data = (args.backend_root/name).read_bytes()
        require(len(data) == record['bytes'] and sha256(data).hexdigest() == record['sha256'],
                'foundation backend differs: '+name)
    r1cs_path = args.artifacts/'phase1/final-compressed-export/build/vadcop_final_compressed.r1cs'
    profile_path = args.artifacts/'registration/20261208/profile.json'
    report_path = args.artifacts/'recursive-proof-001/report.json'
    require(digest(r1cs_path) == R1CS_HASH, 'registered R1CS bytes')
    require(digest(profile_path) == PROFILE_HASH, 'registered profile bytes')
    profile = json.loads(profile_path.read_text())
    require(profile['r1cs_sha256'] == R1CS_HASH and profile['leaf_flag_raw_wire'] == 85
            and profile['leaf_flag'] == 1 and profile['application_bytes'] == 209
            and profile['application_output_slots'] == 64 and profile['public_words'] == 69,
            'profile relation interface')
    require(list(map(int, profile['expected_program_key_decimal'])) == PROGRAM, 'registered program limbs')
    with r1cs_path.open('rb') as source:
        census = r1cs_census.census(source)
        sections = r1cs_census.read_sections(source)
        require(set(sections) == {1, 2, 3, 4, 5}, 'all extended-R1CS sections')
        source.seek(sections[3][0]+85*8)
        flag_label = struct.unpack('<Q', source.read(8))[0]
    header = census['header']
    require(header['wire_count'] == 336368 and header['ordinary_constraint_count'] == 167454
            and header['public_output_count'] == 68 and header['public_input_count'] == 0
            and header['private_input_count'] == 46240 and flag_label == 149629, 'source interface')
    require(census['custom_gate_definition_count'] == 23
            and census['custom_gate_application_count'] == 18202, 'custom gate totals')
    require(sum(v['stored_terms'] for v in census['ordinary_linear_combinations'].values()) == 386632,
            'linear term count')
    counts = Counter()
    for row in census['custom_gate_histogram']:
        name = row['template_name']
        require(name in ARITIES, 'unsupported family')
        params = list(map(int, row['parameters']))
        if name == 'FFT4':
            require(len(params) == 4 and params[-1] in (2, 4), 'FFT4 parameters')
        else:
            require(not params, 'unexpected parameters')
        for shape in row['signal_arities']:
            require(shape['signal_arity'] == ARITIES[name], 'application arity')
            counts[name] += shape['application_count']
    require(dict(counts) == EXPECTED_COUNTS, 'full source family counts')
    recorded = json.loads(report_path.read_text())
    require(recorded['compiler']['custom_applications_by_family'] == EXPECTED_COUNTS
            and recorded['compiler']['leaf_row_prediction']['padded_rows'] == 524288,
            'historical measured compilation')
    compiler = (args.frozen_root/'monad/zkvm/wrapper/plonky2_bridge/src/compiler.rs').read_text()
    config = (args.frozen_root/'plonky2/plonky2/src/plonk/circuit_data.rs').read_text()
    require('CircuitBuilder::new(CircuitConfig::standard_recursion_zk_config())' in compiler
            and 'num_routed_wires: 80' in config, 'stock leaf configuration source')
    artifacts = {str(path.relative_to(args.artifacts)).replace('\\', '/'):
                 {'bytes': path.stat().st_size, 'sha256': digest(path)}
                 for path in (r1cs_path, profile_path, report_path)}
    result = {
        'status': 'Full preserved source relation inventoried; foundation registration integration remains open',
        'scope': 'Provenance and complete public structure only; semantic implications are in the companion written proof',
        'registration_id': profile['registration_id'], 'r1cs_sha256': R1CS_HASH,
        'source_inventory_sha256': INVENTORY_HASH, 'frozen_source_files': selected,
        'foundation_backend_files_matched': len(manifest['source_files']),
        'foundation_backend_manifest_sha256': digest(manifest_path), 'artifacts': artifacts,
        'census': census, 'flag_wire_label': flag_label, 'registered_program_limbs': PROGRAM,
        'source_custom_family_counts': dict(counts),
        'historical_leaf': {'routed_wires': 80, 'rows': 524288, 'stock_blinding': True},
        'foundation_required': {'routed_wires': 37, 'stock_blinding': False,
                                'terminal_mask_rows': 512, 'actual_registration_certified': False},
        'checker_sha256': digest(Path(__file__)),
        'census_helper_sha256': digest(Path(r1cs_census.__file__)),
        'no_witness_read': True, 'no_native_proof_or_benchmark': True,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({k: result[k] for k in ('status', 'registration_id', 'source_custom_family_counts',
                                            'historical_leaf', 'foundation_required')}))


if __name__ == '__main__':
    main()
