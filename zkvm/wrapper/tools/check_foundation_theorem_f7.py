#!/usr/bin/env python3
"""Check F7 theorem budgets; no prover, decoder, extractor, or simulator."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import factorial, log2
from pathlib import Path

DOCS = Path(__file__).resolve().parents[1]
PINS = {
    'affine': 'f0a93112082492a627296c3f75e417a8840b2c0230120364b5ae05519a6bba9b',
    'algebra': 'd3efbee3c2d67f016084740728e3aaf38c72d6dd622d6640985b534742c2c10e',
    'acceptance': '8b3a1144e28bff5df65bb9cb2f55fd773ad01e3109a59a47afa6e6b7aa63f3ff',
    'fiat-shamir': 'c49d8ab14fdf6054f537713756a14dcf8fc813e1b5ebf11e0846d60638efbab5',
    'zero-knowledge': '5d86e94214dcc528dabbcad6ca1a8dff43cf281f8fc0f607352bfbcc0410ef96',
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def record(value):
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    if value > Fraction(2) ** exponent:
        exponent += 1
    require(value <= Fraction(2) ** exponent, 'dyadic upper bound')
    return {'exact': str(value), 'upper_bound_power_of_two': exponent,
            'log2_approx': log2(value.numerator) - log2(value.denominator)}


def ceil_log2(value):
    require(value > 0, 'positive log argument')
    return (value - 1).bit_length()


def decoder_budget(N, A, e, n, list_bound, q):
    # Fixed proof-algorithm choices, not a search or protocol retuning.
    width, mu, kappa = 163, 8, 256
    D = mu * A - 1
    ell = D // e
    constraints = N * mu * (mu + 1) // 2
    variables = sum(D - e * j + 1 for j in range(ell + 1))
    require(variables > constraints and D < mu * A, 'interpolation has a nonzero solution and enough roots')
    require(A * A > N * e and list_bound == N * (A - e) // (A * A - N * e), 'Johnson tuple-list bound')
    require(1 < ell < q and mu < q, 'finite field decoder conditions')
    split_failure = Fraction(1, q * q) + 2 * Fraction(q - 1, 2 * q) ** 2
    require(split_failure < Fraction(1, 2), 'quadratic-character splitting trial')
    # Validate the algebraic maximization identity used for M+G<=R.
    # 5MR-(5/2)M^2=(5/2)R^2-(5/2)(R-M)^2.
    for R in range(1, 20):
        for M in range(R + 1):
            require(5 * M * R - Fraction(5 * M * M, 2)
                    == Fraction(5 * R * R, 2) - Fraction(5 * (R - M) ** 2, 2),
                    'Merkle budget identity')
    W = D + (e + 1) * ell + 1
    nodes = 1 + (e + 1) * ell
    root = 128 * kappa * q.bit_length() * (ell + 1) ** 3
    interpolate = 8 * (constraints + variables + N + D + ell + mu + 1) ** 3
    expand = nodes * (8 * W * (ell + 1) ** 2 + root)
    filtering = 8 * (ell + 1) ** 2 * W ** 2 + 8 * ell * N * (e + 1)
    joining = 8 * width * list_bound ** 2 * N
    total = width * (interpolate + expand + filtering) + joining
    trace = 8 * list_bound * width * n * (e + 1)
    timeout = Fraction(width * nodes * ell, 1 << kappa)
    # Explicit storage components, each deliberately overprovisioned:
    # dense elimination, a depth-first polynomial stack, all supports,
    # root/candidate coefficients, and row-generation power tables.
    workspace = (16 * (constraints + 1) * (variables + 1)
                 + 16 * (e + 2) * (ell + 1) * W
                 + 16 * width * list_bound * N
                 + 16 * width * (ell + 1) * (e + 1)
                 + 16 * N * (D + ell + 2))
    require(total < 1 << 102 and timeout < Fraction(1, 1 << 218), 'documented decoder bounds')
    require(workspace < 1 << 65, 'decoder workspace allowance')
    return {'decoded_columns': width, 'multiplicity': mu, 'cutoff_trials': kappa,
            'weighted_degree': D, 'Y_degree': ell, 'interpolation_constraints': constraints,
            'interpolation_variables': variables, 'root_node_cap_per_column': nodes,
            'dense_X_width': W, 'field_operation_cap': total, 'trace_evaluation_cap': trace,
            'workspace_bytes_cap': workspace, 'timeout': record(timeout),
            'split_failure_bound': record(split_failure)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-root', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    require(not args.output.exists(), 'preserve certificates; choose a new output path')
    certs = {}
    for name, expected in PINS.items():
        path = DOCS / f'results/plonky2-foundation-v1-{name}-certificate.json'
        require(digest(path) == expected, f'{name} certificate changed')
        certs[name] = json.loads(path.read_text(encoding='utf-8'))
    f2, f3, f4, f5, f6 = [certs[k] for k in PINS]
    n, N, e, A, Lambda, q = [f3[k] for k in ['trace_rows', 'evaluation_points',
        'inclusive_raw_degree', 'common_support', 'tuple_list_bound', 'base_field_order']]
    t, w = f4['queries_with_replacement'], f4['work_bits']
    require((n, N, e, A, Lambda, t, w) == (8192, 16777216, 8245, 420148, 180, 13, 32), 'fixed saved profile')
    require(f2['fold_bits'] == [4, 3] and f2['strict_degrees'] == [8256, 520, 68], 'fixed folds/degrees')
    require(f3['illustrative_gate_slots'] == 123 and f3['scalar_constraint_slots'] == 135, 'illustrative gate cap')
    require(f6['trace_rows'] == n and f6['queries'] == t, 'F6 profile correspondence')
    decoder = decoder_budget(N, A, e, n, Lambda, q)
    timeout = Fraction(decoder['timeout']['exact'])
    coefficients = {key: Fraction(value) for key, value in f5['per_group_errors_exact'].items()}
    largest = max(coefficients, key=coefficients.get)
    require(largest == 'trial', 'largest coefficient changed')
    rows = []
    for bits in [32, 40, 48, 64]:
        R = 1 << bits
        merkle = Fraction(5 * R * R, 1 << 201)
        groups = R * coefficients[largest]
        total = merkle + groups + timeout
        require(total < Fraction(2) ** (bits - 101), 'documented total-call dyadic ceiling')
        rows.append({'raw_call_cap': R, 'call_cap_bits': bits, 'merkle': record(merkle),
                     'groups': record(groups), 'digest_relation_failure': record(total),
                     'exact_input_binding_term': 'Add Adv_PI(T_E,S_E); no numerical bound established'})
    rho, eta = Fraction((1 << 64) - q, 1 << 64), Fraction(n + N, q * q)
    # e > sum_{j=0}^20 1/j!, hence exp(-128)<2^-184 by this rational check.
    exp_lower = sum((Fraction(1, factorial(j)) for j in range(21)), Fraction())
    require(exp_lower ** 128 > (1 << 184), 'dyadic grinding-abort bound')
    work_abort = Fraction(1, 1 << 184)
    coordinate_count = f5['verification_caps']['field_coordinate_samplers']
    denominator = Fraction(37 * n, q * q)
    require(str(denominator) == f6['denominator_abort_bound_exact'], 'F6 denominator term')
    completeness = denominator + coordinate_count * rho ** 8 + eta ** 8 + work_abort
    R, B = 1 << 64, 1 << 80
    privacy = denominator + Fraction(1, 1 << 139) + Fraction(R, 1 << 256) + Fraction(R, q ** 4)
    require(completeness < Fraction(1, 1 << 109) and privacy < Fraction(1, 1 << 109), 'honest/ZK dyadic ceilings')
    h_R = 1 + ceil_log2(466 * R + 1)
    log_cost = (1 << 17) * (B + R) * h_R + (1 << 16) * R * N * h_R
    extra_cost = log_cost + decoder['field_operation_cap'] + decoder['trace_evaluation_cap']
    extra_memory = (1 << 16) * (B + R) + 4096 * R * N + (1 << 65)
    require(extra_cost < (1 << 111) and extra_memory < (1 << 101), 'complete reduction budget')
    v1, v2 = f2['domains'][1:]
    tree_calls = 3 * (2 * N - 1) + (2 * v1 - 1) + (2 * v2 - 1)
    caps = f5['verification_caps']
    fixed_calls = tree_calls + caps['field_raw_calls'] + t + caps['structured_total_calls'] + caps['byte_total_calls']
    prover_cap, prover_expected = fixed_calls + 128 * (1 << w), fixed_calls + (1 << w)
    require(prover_cap < (1 << 40), 'honest maximum fits 2^40 calls')
    d0, c, h = f2['strict_degrees'][0], 55, t + 2
    sim_fields = 145 * n + 16 * h + 2 * d0 + 12 * t
    sim_ops = (1 << 16) * N * (d0 + n + c + 1) + (1 << 12) * n * 145 * (t + 4)
    require(sim_ops < (1 << 55), 'simulator field budget')
    manifest_path = DOCS / 'results/plonky2-foundation-v1-source.json'
    manifest = json.loads(manifest_path.read_text(encoding='utf-8'))
    for name, expected in manifest['source_files'].items():
        path = args.source_root / name
        require(path.is_file() and path.stat().st_size == expected['bytes'] and digest(path) == expected['sha256'],
                f'pinned source differs: {name}')
    report = {
        'status': 'F7 fixed-profile theorem arithmetic and source pins passed',
        'scope': 'Conditional standalone theorem; numerical exact-input PI security and F8-F9 application correspondence remain unestablished',
        'backend_changes': False, 'parameter_search': False,
        'checker_sha256': digest(Path(__file__)), 'dependencies_sha256': PINS,
        'registration_numerical_gate_slot_cap': 123, 'actual_application_gate_cap_audited': False,
        'per_group_coefficients': {key: record(value) for key, value in coefficients.items()},
        'largest_group': largest, 'adversary_budget_rows': rows,
        'decoder': decoder, 'completeness_bound': record(completeness),
        'work_abort_dyadic_bound': record(work_abort),
        'ZK_bound_for_each_observer_phase_at_most_2_pow_64_calls': record(privacy),
        'reduction_example': {'raw_call_cap': R, 'log_byte_cap': B, 'lookup_height_cap': h_R,
            'oracle_table_entry_cap': 465 * R, 'extra_primitive_operations_before_relation_checks': extra_cost,
            'relation_checks_cap': Lambda, 'extra_memory_bytes_excluding_readonly_registration': extra_memory,
            'PI_advantage_evaluated_at': 'T_A + stated overhead + 180*C_relation; S_A + |C| + stated memory'},
        'honest_generation_encoding_verification_calls': {'tree_calls': tree_calls,
            'encoder_structured_verification': caps['structured_total_calls'],
            'byte_verification': caps['byte_total_calls'], 'maximum': prover_cap, 'expectation_upper_bound': prover_expected},
        'simulator': {'sampled_base_field_elements': sim_fields, 'nonce_bits': 256,
            'initial_label_count': 3 * N, 'initial_label_bits': 200, 'polynomial_field_operation_cap': sim_ops,
            'polynomial_tree_workspace_bytes_cap': (1 << 12) * N + 8 * c * n,
            'additional_public_work': 'C_public(C,x): registered gates, PI hash, public codec/verifier checks',
            'additional_input_storage': '16*(|C|+|x|+1) bytes',
            'local_oracle_storage_if_materialized': '2^10*(B_oracle+V_oracle+1) bytes; dictionary processing charged separately',
            'oracle_and_programming_operation_cap': prover_cap + 3 * t},
        'source_check': {'files_matched': len(manifest['source_files']), 'manifest_sha256': digest(manifest_path),
                         'archive_sha256': manifest['archive_sha256']},
        'not_claimed': ['128-bit security', 'Numerical concrete Poseidon binding', 'Concrete Keccak theorem',
            'Whole-code formal verification', 'Audited application registration', 'Direct ZisK projection',
            'Recursive security', 'Practical extractor performance', 'Multi-attempt or side-channel privacy'],
    }
    args.output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({'status': report['status'], 'source_check': report['source_check'],
        'decoder_field_operations': decoder['field_operation_cap'],
        'main_budget_failure_log2': rows[-1]['digest_relation_failure']['log2_approx'],
        'completeness_log2': report['completeness_bound']['log2_approx'],
        'ZK_log2': report['ZK_bound_for_each_observer_phase_at_most_2_pow_64_calls']['log2_approx'],
        'honest_call_caps': report['honest_generation_encoding_verification_calls']}, indent=2))


if __name__ == '__main__':
    main()
