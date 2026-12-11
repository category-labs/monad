"""Authenticate the layout-transfer premises and check the derived row bounds.

The universal packing/cache argument is in the companion mathematical note.
This program does not construct the full foundation registration.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path

DOCS = Path(__file__).resolve().parent.parent
FILES = [
    'plonky2/src/gadgets/arithmetic.rs',
    'plonky2/src/gates/arithmetic_base.rs',
    'plonky2/src/iop/target.rs',
    'plonky2/src/gadgets/arithmetic_extension.rs',
    'plonky2/src/gadgets/select.rs',
    'plonky2/src/plonk/circuit_builder.rs',
]


def require(ok, why):
    if not ok:
        raise ValueError(why)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--frozen-root', type=Path, required=True)
    ap.add_argument('--inventory', type=Path, required=True)
    ap.add_argument('--backend-root', type=Path, required=True)
    ap.add_argument('--report', type=Path, required=True)
    ap.add_argument('--output', type=Path, required=True)
    a = ap.parse_args()
    compiler = json.loads((DOCS/'results/plonky2-foundation-v1-compiler-certificate.json').read_text())
    require(sha256(a.inventory.read_bytes()).hexdigest() == compiler['source_inventory_sha256'], 'source inventory')
    inventory = {r['path']: r for r in json.loads(a.inventory.read_text())}
    backend = json.loads((DOCS/'results/plonky2-foundation-v1-source.json').read_text())['source_files']
    evidence, comparisons = {}, {}
    for name in FILES:
        old_name = 'plonky2/'+name
        old = (a.frozen_root/old_name).read_bytes()
        new = (a.backend_root/name).read_bytes()
        require(len(old) == inventory[old_name]['bytes'] and sha256(old).hexdigest() == inventory[old_name]['sha256'], 'old source '+name)
        require(len(new) == backend[name]['bytes'] and sha256(new).hexdigest() == backend[name]['sha256'], 'new source '+name)
        evidence[old_name] = {'bytes': len(old), 'sha256': sha256(old).hexdigest()}
        if name != FILES[-1]:
            require(old == new, 'arithmetic helper changed: '+name)
            comparisons[name] = 'byte-identical'
        else:
            left, right = old.decode().replace('\r\n','\n'), new.decode().replace('\r\n','\n')
            for label, start, end in [
                ('find_slot', '    pub fn find_slot<', '    fn fri_params('),
                ('constant', '    pub fn constant(', '    pub fn constants('),
                ('target_as_constant', '    pub fn target_as_constant(', '    pub fn target_as_constant_ext('),
                ('add_virtual_target', '    pub fn add_virtual_target(', '    pub fn add_virtual_targets('),
            ]:
                x = left[left.index(start):left.index(end,left.index(start))]
                y = right[right.index(start):right.index(end,right.index(start))]
                require(x == y, 'builder method changed: '+label)
                comparisons[name+'::'+label] = {'normalized_sha256': sha256(x.encode()).hexdigest(), 'identical': True}
    expected_report = compiler['artifacts']['recursive-proof-001/report.json']
    report_bytes = a.report.read_bytes()
    require(len(report_bytes) == expected_report['bytes'] and sha256(report_bytes).hexdigest() == expected_report['sha256'], 'preserved report')
    stats = json.loads(report_bytes)['compiler']
    require(stats['builder_gates_before_build'] == 423585, 'preserved arithmetic rows')
    require(stats['leaf_row_prediction']['distinct_constant_targets'] == 1904, 'preserved constants')
    require(stats['public_inputs'] == 68, 'preserved public arity')
    r = stats['builder_gates_before_build']
    overhead = (1904+1)//2 + (68+7)//8 + 1 + 512
    low, high = r+overhead, 3*r+overhead
    possibilities = [1<<k for k in range((low-1).bit_length(), (high-1).bit_length()+1)]
    require(possibilities == [2**19,2**20,2**21], 'padded size range')
    domains = []
    for n in possibilities:
        ds = [n+64,n//16+8,n//128+4]
        ns = [2048*n,128*n,16*n]
        require(ns[0] <= 2**32 and all(d < v for d,v in zip(ds,ns)), 'native domains')
        require(ds[0]%16 == ds[1]%8 == 0 and ds[1] == ds[0]//16+4 and ds[2] == ds[1]//8+3, 'degree schedule')
        require(n >= 8*(13+2) and (2**64-2**32)//n >= 37, 'mask and label domains')
        domains.append({'n': n, 'domains': ns, 'strict_degrees': ds})
    result = {'status': 'Layout transfer bound; full foundation registration not constructed',
        'historical_arithmetic_rows': r, 'new_arithmetic_rows_lower': r,
        'new_arithmetic_rows_upper': 3*r, 'prepadding_rows': [low,high],
        'possible_profiles': domains, 'source_comparisons': comparisons,
        'preserved_source_files': evidence, 'report': expected_report,
        'full_registration_constructed': False, 'larger_f2_budgets_established': False,
        'frozen_worked_profile_changed': False}
    a.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ['preserved_source_files','source_comparisons']},indent=2))


if __name__ == '__main__':
    main()
