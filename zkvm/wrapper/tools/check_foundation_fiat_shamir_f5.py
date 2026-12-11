#!/usr/bin/env python3
"""Check F5 accounting, sampler laws and framing; no extractor or proof generator."""

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

DOCS = Path(__file__).resolve().parents[1]
PROFILE = b"plonky2/terminal-zk/size37/v1"
Q_BASE = (1 << 64) - (1 << 32) + 1
PINS = {
    "affine": "f0a93112082492a627296c3f75e417a8840b2c0230120364b5ae05519a6bba9b",
    "algebra": "d3efbee3c2d67f016084740728e3aaf38c72d6dd622d6640985b534742c2c10e",
    "acceptance": "8b3a1144e28bff5df65bb9cb2f55fd773ad01e3109a59a47afa6e6b7aa63f3ff",
}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def le(value, size):
    return value.to_bytes(size, 'little')

def record(tag, kind, payload):
    require(kind == 0 or len(payload) % 8 == 0, "field record alignment")
    count = len(payload) if kind == 0 else len(payload) // 8
    return le(tag, 4) + bytes([kind]) + le(count, 8) + payload

def frame(kind, prefix, suffix):
    return PROFILE + bytes([kind]) + le(len(prefix), 8) + prefix + suffix

def classify(address):
    require(address.startswith(PROFILE), "profile tag")
    kind = address[len(PROFILE)]
    at = len(PROFILE) + 1
    size = int.from_bytes(address[at:at+8], 'little')
    prefix = address[at+8:at+8+size]
    suffix = address[at+8+size:]
    if kind in (3, 4):
        role = int.from_bytes(suffix[:4], 'little')
        ordinal = int.from_bytes(suffix[4:8], 'little')
        require(len(suffix) == (17 if kind == 3 else 25), "field address length")
        require(int.from_bytes(suffix[-8:], 'little') < 8, "rejection counter")
        if kind == 3:
            require(role == 101 and ordinal in (0, 1) and suffix[8] == 0, "base role")
            return ('comb', prefix)
        retry = int.from_bytes(suffix[8:16], 'little')
        require(suffix[16] in (0, 1), "extension coordinate")
        require(retry < 8 if role == 102 else retry == 0, "candidate index")
        if role == 100:
            require(ordinal in (0, 1), "permutation ordinal")
            if ordinal == 1:
                require(prefix[-29:-16] == le(1100, 4) + b'\x01' + le(2, 8), "gamma beta record")
                prefix = prefix[:-29]
            return ('perm', prefix)
        require(role in (102, 103, 104), "extension role")
        return ({102: 'deep', 103: 'batch', 104: 'fold'}[role], prefix)
    if kind == 5:
        require(len(suffix) == 12, "work address length")
        return ('trial', prefix, int.from_bytes(suffix[4:], 'little'))
    require(kind == 6 and len(suffix) == 8, "query address")
    require(prefix[-21:-8] == le(7, 4) + b'\x00' + le(8, 8), "query work record")
    return ('trial', prefix[:-21], int.from_bytes(prefix[-8:], 'little'))

def framing_checks(folds, final_degree, queries, work, log_size):
    addresses = {}
    counts = Counter()
    def add(address, expected):
        require(address not in addresses, "canonical addresses overlap")
        require(classify(address) == expected, "normalization changes group")
        addresses[address] = expected
        counts[expected[0]] += 1
    def ext(prefix, role, ordinals, expected, retries=1):
        for ordinal, retry, coord, reject in product(ordinals, range(retries), range(2), range(8)):
            suffix = le(role, 4) + le(ordinal, 4) + le(retry, 8) + bytes([coord]) + le(reject, 8)
            add(frame(4, prefix, suffix), expected)
    # Synthetic framing values only: these bytes are never hashed or submitted
    # as a proof. The arity/constant count are explicit illustrative dimensions.
    prefix = bytes(32) + bytes([1]) * 32 + le(2, 8) + le(3, 8) + le(5, 8)
    prefix += record(1, 0, bytes([11]) * 25)
    perm_key = ('perm', prefix)
    ext(prefix, 100, [0], perm_key)
    beta_prefix = prefix + record(1100, 1, le(7, 8) + le(9, 8))
    ext(beta_prefix, 100, [1], perm_key)
    alternate_beta = prefix + record(1100, 1, le(13, 8) + le(9, 8))
    speculative = frame(4, alternate_beta, le(100, 4) + le(1, 4) + le(0, 8) + b'\x01' + le(7, 8))
    require(classify(speculative) == perm_key and speculative not in addresses, "off-branch gamma group")
    prefix = beta_prefix + record(1100, 1, bytes(16)) + record(2, 0, bytes([12]) * 25)
    for ordinal, reject in product(range(2), range(8)):
        add(frame(3, prefix, le(101, 4) + le(ordinal, 4) + b'\x00' + le(reject, 8)), ('comb', prefix))
    prefix += record(1101, 1, bytes(16)) + record(3, 0, bytes([13]) * 25)
    ext(prefix, 102, [0], ('deep', prefix), retries=8)
    prefix += record(1102, 1, bytes(16)) + record(4, 1, bytes(16 * (19 + 202)))
    ext(prefix, 103, range(29), ('batch', prefix))
    prefix += record(1103, 1, bytes(8 * 58))
    for i, bits in enumerate(folds):
        prefix += record(5, 0, bytes([20+i]) * 25)
        ext(prefix, 104, range(32*i, 32*i+3*bits), ('fold', prefix))
        prefix += record(1104, 1, bytes(8 * 6 * bits))
    prefix += record(6, 1, bytes(16 * final_degree))
    native_fields = len(addresses)
    for trial in [0, 1, (128 << work) - 1]:
        key = ('trial', prefix, trial)
        add(frame(5, prefix, le(work, 4) + le(trial, 8)), key)
        queried = prefix + record(7, 0, le(trial, 8))
        for ordinal in range(queries):
            add(frame(6, queried, le(ordinal, 4) + le(log_size, 4)), key)
    return {'canonical_addresses_checked': len(addresses), 'native_field_addresses': native_fields,
            'addresses_by_type': dict(counts), 'off_branch_gamma_normalizes': True,
            'trials_checked': 3, 'statement_arity_for_framing_only': 2,
            'constant_columns_for_framing_only': 19}

def sampler_checks():
    # Exhaustive finite analogue: four raw symbols, three accepted symbols,
    # two rejection trials. This preserves the native stopping/abort order.
    raw_size, field_size, retries = 4, 3, 2
    distribution = Counter()
    for draws in product(range(raw_size), repeat=retries):
        output = next((x for x in draws if x < field_size), None)
        distribution[output] += 1
    rho = Fraction(raw_size-field_size, raw_size)
    per_value = (1-rho**retries) / field_size
    require(all(Fraction(distribution[a], raw_size**retries) == per_value for a in range(field_size)),
            "coordinate subprobability is not uniform")
    pair_distribution = Counter()
    for a, b in product(distribution, repeat=2):
        pair_distribution[None if a is None or b is None else (a, b)] += distribution[a]*distribution[b]
    denominator = raw_size ** (2 * retries)
    allowed = {(a, b) for a, b in product(range(field_size), repeat=2) if a != 0}
    selected = Counter()
    for first, second in product(pair_distribution, repeat=2):
        if first is None:
            out = None
        elif first in allowed:
            out = first
        else:
            out = second if second in allowed else None
        selected[out] += pair_distribution[first] * pair_distribution[second]
    c = (1-rho**retries)**2
    eta = Fraction(field_size**2 - len(allowed), field_size**2)
    predicted = c / field_size**2 * (1+c*eta)
    require(all(Fraction(selected[a], denominator**2) == predicted for a in allowed), "DEEP stopped law")
    require(sum(selected.values()) == denominator**2, "DEEP mass lost")
    actual_rho = Fraction((1 << 64) - Q_BASE, 1 << 64)
    require(sum(actual_rho**j / (1 << 64) for j in range(8)) == (1-actual_rho**8)/Q_BASE,
            "native eight-trial coordinate identity")
    return {'base_raw_sequences': raw_size**retries, 'deep_pair_outcome_patterns': len(pair_distribution)**2,
            'coordinate_and_DEEP_subprobabilities_uniform': True,
            'native_coordinate_abort_exact': str(actual_rho**8), 'soundness_rejection_surcharge': 0}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--source-root', type=Path, required=True)
    args = parser.parse_args()
    require(not args.output.exists(), 'preserve existing certificates; choose a new output path')
    certificates = {}
    for name, expected in PINS.items():
        path = DOCS / f'results/plonky2-foundation-v1-{name}-certificate.json'
        require(digest(path) == expected, f'{name} dependency changed')
        certificates[name] = json.loads(path.read_text(encoding='utf-8'))
    f2, f3, f4 = (certificates[name] for name in ['affine', 'algebra', 'acceptance'])
    require(f2['fold_bits'] == f4['fold_bits'], 'fold dependency mismatch')
    folds, domains = f2['fold_bits'], f2['domains']
    queries, work = f4['queries_with_replacement'], f4['work_bits']
    require(1 <= queries <= 15 and 0 <= work <= 48, 'sampling limits')
    require(all(1 <= b <= 6 for b in folds), 'fold bounds')
    logs = [v.bit_length()-1 for v in domains]
    require(all((1 << k) == v for k, v in zip(logs, domains)) and logs[0] <= 32, 'power-of-two domain')
    field_cap = 640 + 48 * sum(folds)
    auth_cap = queries * (3*(1+logs[0]) + sum(1+k for k in logs[1:]))
    framing = framing_checks(folds, f2['strict_degrees'][-1], queries, work, logs[0])
    require(framing['native_field_addresses'] == field_cap, 'native field cap mismatch')
    manifest_path = DOCS / 'results/plonky2-foundation-v1-source.json'
    manifest = json.loads(manifest_path.read_text(encoding='utf-8'))
    for name, expected in manifest['source_files'].items():
        path = args.source_root / name
        require(path.is_file() and path.stat().st_size == expected['bytes'] and digest(path) == expected['sha256'],
                f'pinned source differs: {name}')
    errors = dict(f3['errors_exact'])
    errors.update(f2['group_errors_exact'])
    errors['trial'] = f4['one_trial_joint_coefficient_exact']
    report = {
        'status': 'F5 accounting and finite supporting checks passed',
        'scope': 'Classical ROM, one trusted well-formed registration; no complete security level',
        'parameter_search': False, 'backend_changes': False,
        'dependencies_sha256': PINS, 'checker_sha256': digest(Path(__file__)),
        'fold_bits': folds, 'root_count': 3+len(folds),
        'target_bound': 'T <= 2*M + (3+s)*G',
        'merkle_error_bound': '(M*(M-1)/2 + M*T) / 2^200',
        'per_group_errors_exact': errors,
        'budget_rule': 'Use prior deterministic group caps; sum each cap times its coefficient, plus Merkle and separate PI terms',
        'actual_gate_slot_scope': f3['gate_slot_scope'],
        'verification_caps': {'field_coordinate_samplers': 80+6*sum(folds), 'field_raw_calls': field_cap,
                              'work_and_query_raw_calls': 1+queries, 'structured_authentication_calls': auth_cap,
                              'byte_authentication_calls': 2*auth_cap,
                              'structured_total_calls': field_cap+1+queries+auth_cap,
                              'byte_total_calls': field_cap+1+queries+2*auth_cap},
        'framing_checks': framing, 'sampler_checks': sampler_checks(),
        'source_check': {'files_matched': len(manifest['source_files']),
                         'manifest_sha256': digest(manifest_path), 'archive_sha256': manifest['archive_sha256']},
        'not_claimed': ['Concrete Keccak security without ROM', 'Quantum random oracle security',
                        'Poseidon collision-resistance proof', 'ZK simulation', 'Approved total adversary budget',
                        'Whole-code formal verification', 'Direct ZisK application correspondence'],
    }
    args.output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({key: report[key] for key in ['status', 'verification_caps', 'framing_checks', 'source_check']}, indent=2))

if __name__ == '__main__':
    main()
