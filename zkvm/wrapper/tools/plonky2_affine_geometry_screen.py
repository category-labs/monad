#!/usr/bin/env python3
"""Screen native terminal codec sizes on an unregistered surrogate geometry."""

import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path

from plonky2_affine_measured_capacity import capacity_budget, codec_bound
from plonky2_terminal_affine_screen import stages_for, verify_candidate

RATES = range(8, 15)
WORK_BITS = (24, 32, 36, 40)
MAX_QUERIES = 15
GOLDILOCKS = (1 << 64) - (1 << 32) + 1
EXTENSION_ORDER = GOLDILOCKS**2
TARGET = 2 ** -100
TARGET_BYTES = 40_000


def load_geometry(path):
    raw = path.read_bytes()
    record = json.loads(raw)
    if record['registration'] is not False:
        raise ValueError(f'expected unregistered geometry: {path.name}')
    stages = record['stages']
    if stages[-1]['stage'] != 'terminal':
        raise ValueError(f'missing terminal geometry: {path.name}')
    return {
        'input_file': path.name,
        'sha256': hashlib.sha256(raw).hexdigest(),
        'requested_leaf_degree_bits_before_blinding': record[
            'requested_leaf_degree_bits_before_blinding'
        ],
        'stages': [
            {
                key: stage[key] for key in (
                    'stage', 'padded_rows', 'gates_before_build', 'fixed_width',
                    'extension_openings', 'num_gate_constraints', 'num_public_inputs',
                )
            }
            for stage in stages
        ],
    }, stages[-1]


def native_shape(stage):
    n = stage['padded_rows']
    if n <= 0 or n & (n - 1):
        raise ValueError('terminal row count must be a power of two')
    return {
        'padded_rows': n,
        'fixed_width': stage['fixed_width'],
        'fixed_coefficient_bytes': 8 * n * stage['fixed_width'],
        'extension_openings': stage['extension_openings'],
        # Four field salts follow each of the three private rows. The
        # quotient row also carries two coordinates of the FRI mask.
        'initial_row_widths_with_salts': [
            stage['fixed_width'], stage['wire_width'] + 4, stage['accumulator_width'] + 4,
            stage['quotient_width'] + 6,
        ],
    }


def fold_shapes():
    return [
        folds
        for count in (2, 3, 4)
        for folds in itertools.product(range(1, 7), repeat=count)
        if 7 <= sum(folds) <= 11
    ]


def shortlist(shape, rate, folds):
    """Keep one preliminary agreement threshold for each work/query pair."""
    n = shape['padded_rows']
    N = n << rate
    initial, _, stages, loss = stages_for(n, N, folds)
    if any(max_degree + 1 >= domain for domain, max_degree, _ in stages):
        return {}
    rho = (initial - 1) / N
    johnson = math.sqrt(rho)
    per_candidate = (74 * n + 134**2) / EXTENSION_ORDER + (9 * initial - 1) / (
        EXTENSION_ORDER - n - N
    )
    best = {}
    for i in range(111):
        threshold = f'{johnson * (1.01 + .036 * i):.7g}'
        a = float(threshold)
        density = (math.ceil(a * N) - 10) / N
        if density <= johnson or a + loss >= 1:
            continue
        list_bound = math.floor((density - rho) / (density * density - rho))
        algebra = list_bound * per_candidate
        remaining = TARGET - algebra
        if remaining <= 0:
            continue
        for work in WORK_BITS:
            effective = a + loss
            min_queries = max(1, math.ceil(math.log2(remaining * 2**work) / math.log2(effective)))
            for queries in range(min_queries, MAX_QUERIES + 1):
                estimate = algebra + 2 ** -work * effective**queries
                key = work, queries
                entry = estimate, threshold
                if key not in best or entry < best[key]:
                    best[key] = entry
    return best


def screen(shape):
    n = shape['padded_rows']
    validated = []
    for rate in RATES:
        by_work = {work: [] for work in WORK_BITS}
        for folds in fold_shapes():
            bounds = {}
            for (work, queries), (estimate, agreement) in shortlist(shape, rate, folds).items():
                if queries not in bounds:
                    bounds[queries] = codec_bound(shape, rate, queries, folds)
                order = bounds[queries]['with_modeled_envelope_bytes'], estimate
                by_work[work].append((order, folds, queries, agreement, bounds[queries]))
        for work, candidates in by_work.items():
            for _, folds, queries, agreement, codec in sorted(candidates, key=lambda row: row[0]):
                exact = verify_candidate(n, rate, folds, work, agreement, queries)
                if exact is None:
                    continue
                # The verification routine also prices historical framing.
                # Only the native derived-fixed byte count is used here.
                exact.pop('full_bytes')
                exact.pop('derived_fixed_bytes')
                validated.append({'finite_bound': exact, 'codec': codec})
                break
    return validated


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('geometry', type=Path, nargs='+')
    args = parser.parse_args()
    inputs = []
    shapes = {}
    for path in args.geometry:
        provenance, terminal = load_geometry(path)
        shape = native_shape(terminal)
        key = json.dumps(shape, sort_keys=True)
        shapes[key] = shape
        inputs.append(provenance)
    records = []
    for shape in shapes.values():
        compact = codec_bound(shape, 11, 9, [4, 3])
        eligible = screen(shape)
        best = min(eligible, key=lambda row: row['codec']['with_modeled_envelope_bytes'], default=None)
        records.append({
            'geometry': shape,
            'compact_r11_q9': compact,
            'compact_r11_q9_old_conditional_budget': capacity_budget(compact['profile']),
            'cheapest_validated_grid_candidate': best,
            'found_validated_terminal_coefficient_candidate_at_or_below_40000_bytes': (
                best is not None and best['codec']['with_modeled_envelope_bytes'] <= TARGET_BYTES
            ),
            'validated_by_rate_and_work': eligible,
        })
    print(json.dumps({
        'scope': 'Surrogate-key geometry and terminal finite coefficients before adaptive budgets, binding, or recursion. No circuit registration, application fit, or emitted proof.',
        'inputs': inputs,
        'grid': {
            'rate_bits': list(RATES), 'work_bits': WORK_BITS, 'maximum_queries': MAX_QUERIES,
            'fold_count': [2, 4], 'fold_bits': [1, 6], 'sum_fold_bits': [7, 11],
            'agreement_multiplier': '1.01 + 0.036*i, 0<=i<=110',
            'shortlisting': 'One minimum preliminary coefficient per shape, work and query count. Validate in native envelope-size order.',
        },
        'records': records,
    }, indent=2))


if __name__ == '__main__':
    main()
