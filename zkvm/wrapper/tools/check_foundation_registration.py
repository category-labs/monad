"""Check all exported rows, fixed coefficients, copy classes and mask cells.

The checker uses a separate integer NTT and disjoint-set implementation.
It checks a concrete registration's premises, not the security theorem or
the semantics of Rust compilation. Read the accompanying registration proof.
"""
import argparse
from array import array
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import struct
import sys

Q = 2**64 - 2**32 + 1


def require(ok, description):
    if not ok:
        raise ValueError(description)


def words(path, code):
    result = array(code)
    result.frombytes(path.read_bytes())
    if sys.byteorder != 'little':
        result.byteswap()
    return result


def ntt(coeffs, root):
    """Radix-two evaluation in natural subgroup order, using integer arithmetic."""
    a = list(coeffs)
    n = len(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    size = 2
    while size <= n:
        step = pow(root, n // size, Q)
        for start in range(0, n, size):
            w = 1
            for j in range(start, start + size // 2):
                v = a[j + size // 2] * w % Q
                u = a[j]
                a[j] = (u + v) % Q
                a[j + size // 2] = (u - v) % Q
                w = w * step % Q
        size *= 2
    return a


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--registration', type=Path, required=True)
    ap.add_argument('--output', type=Path, required=True)
    args = ap.parse_args()
    src = args.registration
    meta = json.loads((src/'registration.json').read_text())
    builder = json.loads((src/'builder.json').read_text())
    require(meta['rows'] == 8192 and meta['wires'] == 135 and meta['routed_wires'] == 37,
            'frozen geometry')
    require(meta['parameters'] == {'rate_bits': 11, 'queries': 13, 'work_bits': 32,
        'folds': [4, 3], 'batching': 'affine', 'fixed_columns': 'derived'}, 'frozen parameters')
    require(meta['degree_schedule'] == [8256, 520, 68], 'strict degree schedule')
    require(meta['constants'] == 4 and meta['num_gate_constraints'] == 123, 'actual gate dimensions')
    require(meta['public_input_count'] == 68, 'public arity')
    n, c = 8192, 4
    coefficients = words(src/'fixed-coefficients.bin', 'Q')
    values = words(src/'fixed-row-values.bin', 'Q')
    require(len(coefficients) == len(values) == (c+37)*n, 'complete fixed columns')
    require(all(v < Q for v in coefficients) and all(v < Q for v in values), 'canonical fixed field elements')
    g = meta['subgroup_generator']
    require(pow(g, n, Q) == 1 and pow(g, n//2, Q) != 1, 'subgroup order')
    for column in range(c+37):
        require(ntt(coefficients[column*n:(column+1)*n], g) == list(values[column*n:(column+1)*n]),
                'fixed polynomial interpolation column '+str(column))
    require(len(builder['rows']) == n, 'all trace rows exported')
    gates = meta['gates']
    require(len(gates) == 5 and [g['degree'] for g in gates] == [0, 1, 1, 3, 7], 'five proved gate families')
    require(gates[0]['id'] == 'NoopGate' and gates[1]['id'].startswith('ConstantGate')
        and gates[2]['id'] == 'PublicInputGate' and gates[3]['id'].startswith('ArithmeticGate')
        and gates[4]['id'].startswith('PoseidonGate'), 'gate identity order')
    groups = meta['selectors']['groups']
    require(groups == [{'start': 0, 'end': 4}, {'start': 4, 'end': 5}], 'selector groups')
    require(meta['selectors']['selector_indices'] == [0, 0, 0, 0, 1], 'selector indices')
    for row, item in enumerate(builder['rows']):
        gate = item['gate']
        require(0 <= gate < 5 and len(item['constants']) <= 2, 'gate/constant indices')
        for selector, group in enumerate(groups):
            expected = gate if group['start'] <= gate < group['end'] else 2**32-1
            require(values[selector*n+row] == expected, 'selector matches row')
        for slot in range(2):
            expected = item['constants'][slot] if slot < len(item['constants']) else 0
            require(values[(2+slot)*n+row] == expected, 'local constant matches row')
    # Reconstruct components independently, using union by rank rather than the
    # backend's directed root choice. Compare partitions, not representative IDs.
    reps = words(src/'representatives.bin', 'I')
    require(len(reps) >= 135*n and all(r < len(reps) for r in reps), 'representative range')
    parent = list(range(len(reps)))
    rank = bytearray(len(reps))
    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    for a, b in builder['copy_edges']:
        require(0 <= a < len(reps) and 0 <= b < len(reps), 'copy target range')
        require((a >= 135*n or a % 135 < 37) and (b >= 135*n or b % 135 < 37), 'copy target routability')
        a, b = find(a), find(b)
        if a != b:
            if rank[a] < rank[b]:
                a, b = b, a
            parent[b] = a
            if rank[a] == rank[b]:
                rank[a] += 1
    components = defaultdict(list)
    forward, backward = {}, {}
    for i, r in enumerate(reps):
        root = find(i)
        require(forward.setdefault(root, r) == r and backward.setdefault(r, root) == root, 'same copy partition')
        require(reps[r] == r, 'fully compressed representative')
        components[r].append(i)
    ks = meta['coset_shifts']
    require(len(ks) == 37 and len({pow(k, n, Q) for k in ks}) == 37, 'disjoint label cosets')
    subgroup = [1]
    for _ in range(1, n):
        subgroup.append(subgroup[-1]*g % Q)
    routed = defaultdict(list)
    for row in range(n):
        for col in range(37):
            routed[reps[row*135+col]].append((row, col))
    for cells in routed.values():
        for i, (row, col) in enumerate(cells):
            next_row, next_col = cells[(i+1) % len(cells)]
            require(values[(c+col)*n+row] == ks[next_col]*subgroup[next_row] % Q,
                    'sigma successor matches exact copy component')
    start = builder['mask_start']
    require(0 <= start and start+512 <= n, 'mask range')
    for row in range(start, start+512):
        require(builder['rows'][row] == {'gate': 0, 'constants': []}, 'mask row is unconstrained Noop')
    for row in range(start, start+32):
        for col in range(135):
            i = row*135+col
            require(components[reps[i]] == [i], 'ordinary mask cell isolated')
    for pair in range(240):
        row = start+32+2*pair
        for col in range(37):
            a, b = row*135+col, (row+1)*135+col
            require(components[reps[a]] == [a, b], 'paired mask component isolated')
    projection = []
    for target in meta['public_target_indices']:
        require(0 <= target < len(reps) and reps[target] in routed, 'public target has routed representative')
        cells = routed[reps[target]]
        require(all(row < start for row, _ in cells), 'public target disjoint from masks')
        projection.append(cells[0])
    require(len(projection) == 68, 'public projection length')
    require(builder['rows'][0] == {'gate': 3, 'constants': [1, 0]}
        and builder['rows'][1] == {'gate': 3, 'constants': [1, 1]}, 'arithmetic relation rows')
    require(meta['private_target_indices'] == [135*n, 135*n+1], 'private target identities')
    x, y = meta['private_target_indices']
    require(reps[x] == reps[0] == reps[2] == reps[135]
        and reps[y] == reps[1] == reps[137], 'multiplication and addition input copies')
    const_rows = [i for i,r in enumerate(builder['rows']) if r['gate'] == 1]
    require(len(const_rows) == 1 and builder['rows'][const_rows[0]]['constants'] == [0, 1], 'zero and one constants')
    zero, one = const_rows[0]*135, const_rows[0]*135+1
    require(reps[136] == reps[one], 'addition multiplicand is one')
    require([reps[t] for t in meta['public_target_indices']]
        == [reps[3], reps[138]]+[reps[zero]]*66, 'exact worked public projection')
    common = (src/'common.bin').read_bytes()
    params = (src/'parameters.bin').read_bytes()
    expected_params = b'\xffDERIVED\x01\xffAFFINE\x01'+struct.pack('<IIIIII', 11, 13, 32, 2, 4, 3)
    require(params == expected_params, 'parameter encoding')
    preimage = b'monad-terminal-zk-v1'+params+common+struct.pack('<QQ', c+37, n)+(src/'fixed-coefficients.bin').read_bytes()
    require(preimage == (src/'registration-preimage.bin').read_bytes(), 'complete registration preimage')
    comparison = json.loads((src/'discarded-tree-comparison.json').read_text())
    require(comparison == {'rows': 1024, 'rate_bits': 3, 'common_equal': True,
        'fixed_coefficients_equal': True, 'registration_digest_equal': True}, 'native comparison receipt')
    inventory = {p.name: {'bytes': p.stat().st_size, 'sha256': sha256(p.read_bytes()).hexdigest()}
        for p in sorted(src.iterdir()) if p.is_file()}
    result = {
        'status': 'Concrete worked registration premises checked; application and quantitative hash claim remain open',
        'relation': meta['relation'], 'registration_digest': meta['registration_digest'],
        'rows': n, 'fixed_columns': c+37, 'fixed_evaluations_checked': (c+37)*n,
        'copy_vertices': len(reps), 'copy_edges': len(builder['copy_edges']),
        'routed_cells_checked': 37*n, 'ordinary_mask_cells': 32*135,
        'paired_mask_components': 240*37, 'mask_start': start,
        'gate_rows': dict(Counter(gates[r['gate']]['id'] for r in builder['rows'])),
        'public_projection': projection, 'filtered_degree_max': 8,
        'f7_finite_profile_unchanged': True, 'full_zisk_registration': False,
        'native_comparison': comparison, 'files': inventory,
        'relation_check_operations_cap': 2**20*(n+1),
        'all_candidate_relation_checks_cap': 180*2**20*(n+1),
        'additional_reduction_operations_cap': 2**112,
        'additional_reduction_bytes_cap': 2**102,
        'numeric_poseidon_advantage_established': False,
    }
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ('files', 'public_projection')}, indent=2))


if __name__ == '__main__':
    main()
