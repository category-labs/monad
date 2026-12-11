#!/usr/bin/env python3
"""Check F6 numerical bounds and kernel ranks; no prover or simulator."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt, log2
from pathlib import Path

DOCS = Path(__file__).resolve().parents[1]
Q_BASE = (1 << 64) - (1 << 32) + 1
PINS = {
    'affine': 'f0a93112082492a627296c3f75e417a8840b2c0230120364b5ae05519a6bba9b',
    'algebra': 'd3efbee3c2d67f016084740728e3aaf38c72d6dd622d6640985b534742c2c10e',
    'acceptance': '8b3a1144e28bff5df65bb9cb2f55fd773ad01e3109a59a47afa6e6b7aa63f3ff',
    'fiat-shamir': 'c49d8ab14fdf6054f537713756a14dcf8fc813e1b5ebf11e0846d60638efbab5',
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def bound_record(value):
    # Large powers stay exact internally. A dyadic ceiling is a compact,
    # exact certificate; the logarithm is only a human-readable estimate.
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    power = Fraction(2) ** exponent
    if value > power:
        exponent += 1
        power *= 2
    require(value <= power and value > power / 2, 'dyadic ceiling')
    return {'upper_bound_power_of_two': exponent,
            'log2_rational_bound_approx': log2(value.numerator) - log2(value.denominator)}


def evaluation_bound(t):
    q, h = Q_BASE, t + 2
    m, k = 2 * h, 130 - 2 * h
    root = isqrt(q)
    require(root * root <= q < (root + 1) ** 2, 'integer square root')
    # (1+2 sqrt(q))/(q-2) <= 3/sqrt(q), by sqrt(q) <= q-6.
    require(q - 6 > 0 and q <= (q - 6) ** 2, 'character coefficient simplification')
    require(33 - h > 0 and k > 0, 'positive active row budgets')
    q_half_upper = q ** (h // 2) * ((root + 1) if h % 2 else 1)
    terms = {
        'wire': Fraction(135, 2) * q_half_upper * Fraction(2, q - 2) ** (33 - h),
        'chunk': Fraction(600 * 3 ** 7, q ** 2 * root),
        'accumulator_K': Fraction(q ** (5 * m), 2) * Fraction(5, q * q - 1) ** k,
        'accumulator_F': Fraction(q ** (5 * m // 2), 2) * Fraction(10, q - 1) ** k,
    }
    total = sum(terms.values(), Fraction())
    require(total < Fraction(1, 1 << 139), 'evaluation masking budget')
    return {'queries': t, 'quotient_dimension_cap': h,
            'grand_dimension_cap': m, 'retained_contributing_pairs': k,
            'terms': {key: bound_record(value) for key, value in terms.items()},
            'sum': bound_record(total), 'sum_strictly_below_2_pow_minus_139': True}


def rank(matrix, p):
    rows = [row[:] for row in matrix]
    at = 0
    for col in range(len(rows[0])):
        pivot = next((j for j in range(at, len(rows)) if rows[j][col] % p), None)
        if pivot is None:
            continue
        rows[at], rows[pivot] = rows[pivot], rows[at]
        inverse = pow(rows[at][col] % p, -1, p)
        rows[at] = [(x * inverse) % p for x in rows[at]]
        for j in range(len(rows)):
            if j != at:
                multiple = rows[j][col]
                rows[j] = [(a - multiple * b) % p for a, b in zip(rows[j], rows[at])]
        at += 1
        if at == len(rows):
            break
    return at


def kernel_check():
    # A = F_5[X]/(X(X-1)(X^2-2)), representing zero, a base-field point,
    # and a quadratic point. This finite check supplements the universal
    # backward-substitution argument; it does not replace that proof.
    p, modulus, h, n = 5, [0, 2, 3, 4, 1], 4, 32
    d = len(modulus) - 1
    offsets = [j * (n - h) for j in range(8)] + [7 * n]

    def x_power(exponent):
        result = [1] + [0] * (d - 1)
        for _ in range(exponent):
            high = result[-1]
            result = [0] + result[:-1]
            result = [(a - high * b) % p for a, b in zip(result, modulus)]
        return result

    boundary = [[0] * (8 * d) for _ in range(9 * d)]
    reconstruct = [[0] * (9 * d) for _ in range(d)]
    for j in range(8):
        gap = offsets[j + 1] - offsets[j]
        require(gap + h <= n, 'boundary mask fits chunk')
        for a in range(d):
            for b, value in enumerate(x_power(gap + a)):
                boundary[j * d + b][j * d + a] = value
            boundary[(j + 1) * d + a][j * d + a] = p - 1
    for j in range(9):
        for a in range(d):
            for b, value in enumerate(x_power(offsets[j] + a)):
                reconstruct[b][j * d + a] = value
    require(all(sum(reconstruct[i][j] * boundary[j][k] for j in range(9 * d)) % p == 0
                for i in range(d) for k in range(8 * d)), 'mask reconstruction vanishes')
    rb, rr = rank(boundary, p), rank(reconstruct, p)
    require(rb == 8 * d and rr == d and rb == 9 * d - rr, 'full reconstruction kernel')
    monomials = [31] + [(1 << r) - 1 for r in range(1, 5)] + [31 ^ ((1 << r) - 1) for r in range(1, 5)]
    require(len(set(monomials)) == 9 and all(v and v.bit_count() <= 5 for v in monomials),
            'nine distinct nonconstant pair monomials')
    return {'field': p, 'evaluation_modulus_low_to_high': modulus,
            'boundary_rank': rb, 'reconstruction_rank': rr,
            'kernel_dimension': 9 * d - rr, 'reconstruction_times_boundary_zero': True,
            'pair_monomial_variable_bitsets': monomials}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-root', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    require(not args.output.exists(), 'preserve certificates; select a new output path')
    certificates = {}
    for name, expected in PINS.items():
        path = DOCS / f'results/plonky2-foundation-v1-{name}-certificate.json'
        require(digest(path) == expected, f'{name} dependency changed')
        certificates[name] = json.loads(path.read_text(encoding='utf-8'))
    f2, f4 = certificates['affine'], certificates['acceptance']
    n, t, d0 = f2['trace_rows'], f4['queries_with_replacement'], f2['strict_degrees'][0]
    require(n >= 8 * 17 and n & (n - 1) == 0, 'trace supports every audited query count')
    require(d0 >= n + 10, 'strict degree for uniform R translation')
    require(f2['field_order'] == Q_BASE ** 2, 'quadratic field')
    manifest_path = DOCS / 'results/plonky2-foundation-v1-source.json'
    manifest = json.loads(manifest_path.read_text(encoding='utf-8'))
    for name, expected in manifest['source_files'].items():
        path = args.source_root / name
        require(path.is_file() and path.stat().st_size == expected['bytes'] and digest(path) == expected['sha256'],
                f'pinned source differs: {name}')
    bounds = [evaluation_bound(count) for count in range(1, 16)]
    failure = Fraction(37 * n, Q_BASE ** 2)
    report = {
        'status': 'F6 arithmetic, finite kernel checks and source pins passed',
        'scope': 'Single atomic packet/common failure, honest mask inputs, classical programmable ROM; supporting checks, not formal verification',
        'backend_changes': False, 'parameter_search': False,
        'checker_sha256': digest(Path(__file__)), 'dependencies_sha256': PINS,
        'trace_rows': n, 'queries': t, 'initial_strict_degree': d0,
        'evaluation_bounds': bounds, 'saved_example': bounds[t - 1],
        'denominator_abort_bound_exact': str(failure), 'denominator_abort': bound_record(failure),
        'total_bound': '37*n/q^2 + epsilon_eval + Q_pre/2^256 + Q_post/q^4',
        'nonce_coefficient_exact': str(Fraction(1, 1 << 256)),
        'unopened_leaf_coefficient_exact': str(Fraction(1, Q_BASE ** 4)),
        'matched_failure_terms_not_added_to_ZK_error': ['bounded field sampling', 'bounded DEEP sampling', 'bounded grinding'],
        'kernel_check': kernel_check(),
        'source_check': {'files_matched': len(manifest['source_files']),
                         'manifest_sha256': digest(manifest_path), 'archive_sha256': manifest['archive_sha256']},
        'not_claimed': ['128-bit statistical privacy', 'Concrete Keccak theorem', 'Quantum oracle security',
                        'Recursive ZK', 'Multi-attempt budget', 'Timing or diagnostics privacy',
                        'Complete standalone theorem', 'Whole-code formal verification', 'Direct ZisK application correspondence'],
    }
    args.output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({key: report[key] for key in ['status', 'saved_example', 'denominator_abort', 'kernel_check', 'source_check']}, indent=2))


if __name__ == '__main__':
    main()
