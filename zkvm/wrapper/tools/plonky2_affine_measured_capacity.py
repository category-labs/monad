#!/usr/bin/env python3
"""Reprice the measured terminal geometry with the native derived-fixed codec."""

from fractions import Fraction
import json
import math
from pathlib import Path

from plonky2_joint_mask_cost import frontier
from plonky2_terminal_affine_screen import packet_bounds, stages_for

MODELED_ENVELOPE_BYTES = 269
RESULTS = Path(__file__).resolve().parents[1] / 'results'


def codec_bound(stage, rate_bits, queries, folds):
    n = stage['padded_rows']
    height = n.bit_length() - 1 + rate_bits
    domain = 1 << height
    private_widths = stage['initial_row_widths_with_salts'][1:]
    transmitted_openings = stage['extension_openings'] - stage['fixed_width']
    _, final_degree, stages, _ = stages_for(n, domain, folds)
    parts = {
        'nonce_roots_openings_work': 32 + (3 + len(folds)) * 25 + transmitted_openings * 16 + 8,
        'initial_values': min(queries, domain) * sum(private_widths) * 8,
        'initial_frontiers': len(private_widths) * frontier(height, 0, queries) * 25,
        'fold_values': 0,
        'fold_frontiers': 0,
        'final_polynomial': final_degree * 16,
    }
    for bits in folds:
        height -= bits
        parts['fold_values'] += min(queries, 1 << height) * ((1 << bits) - 1) * 16
        parts['fold_frontiers'] += frontier(height, 0, queries) * 25
    payload = sum(parts.values())
    return {
        'profile': {
            'trace_rows': n,
            'rate_bits': rate_bits,
            'queries': queries,
            'folds': folds,
            'domains': [size for size, _, _ in stages],
            'degrees': [degree + 1 for _, degree, _ in stages],
            'fixed_columns': stage['fixed_width'],
            'fixed_coefficient_bytes': stage['fixed_coefficient_bytes'],
            'private_initial_widths': private_widths,
            'transmitted_extension_openings': transmitted_openings,
        },
        'parts': parts,
        'payload_upper_bound_bytes': payload,
        'with_modeled_envelope_bytes': payload + MODELED_ENVELOPE_BYTES,
    }


def negative_log2(value):
    if value <= 0:
        return None
    return round(math.log2(value.denominator) - math.log2(value.numerator), 9)


def capacity_budget(profile):
    n = profile['trace_rows']
    queries = profile['queries']
    domains = profile['domains']
    d = profile['degrees'][0]
    levels = [10, *profile['folds']]
    w = 36
    L = 256
    agreement = Fraction(6, 1000)
    q = (1 << 64) - (1 << 32) + 1
    Q = q * q
    target = Fraction(1, 1 << 100)
    loss = sum(Fraction(count, size) for count, size in zip(levels, domains, strict=True))
    effective = agreement + loss
    permutation = Fraction(L * 74 * n, Q)
    quotient = Fraction(L * 134**2, Q)
    deep = Fraction(L * (9 * d - 1), Q - n - domains[0])
    trial = effective**queries / (1 << w)
    algebra_and_trial = permutation + quotient + deep + trial
    residual = target - algebra_and_trial
    proposed_per_level = Fraction(1 << 20, Q)
    proposed_total = sum(levels) * proposed_per_level
    total = algebra_and_trial + proposed_total
    designated_support = math.ceil(agreement * domains[0]) - levels[0]
    list_lower_bound = (domains[0] - d + 1) // (designated_support - d + 1)
    return {
        'scope': 'Conditional terminal coefficients before adaptive budgets, hash binding, and chain composition.',
        'agreement': float(agreement),
        'threshold_loss_exact': str(loss),
        'effective_agreement': float(effective),
        'work_bits': w,
        'proposed_list_cap': L,
        'necessary_list_floor': list_lower_bound,
        'affine_levels': levels,
        'proposed_per_level_numerator_over_Q': 1 << 20,
        'fits_100_bit_terminal_coefficient_budget': total <= target,
        'negative_log2': {
            'permutation': negative_log2(permutation),
            'quotient': negative_log2(quotient),
            'DEEP': negative_log2(deep),
            'trial': negative_log2(trial),
            'algebra_and_trial': negative_log2(algebra_and_trial),
            'remaining_before_proximity': negative_log2(residual),
            'proposed_proximity_sum': negative_log2(proposed_total),
            'total_with_proposed_proximity': negative_log2(total),
        },
        'fraction_of_target_remaining_after_proposed_proximity': float((target - total) / target),
    }


def main():
    evidence = json.loads((RESULTS / 'plonky2-inner-affine-probe.json').read_text(encoding='utf-8'))
    stage = evidence['report']['stages'][-1]
    observed = codec_bound(stage, stage['rate_bits'], stage['queries'], stage['folds'])
    if observed['payload_upper_bound_bytes'] != stage['payload_upper_bound_bytes']:
        raise ValueError('native codec ledger does not reproduce the saved ceiling')
    observed['measured_payload_bytes'] = stage['payload_bytes']
    candidate = codec_bound(stage, 11, 9, [4, 3])
    profile = candidate['profile']
    historical = packet_bounds(
        profile['domains'][0].bit_length() - 1,
        tuple(profile['folds']),
        profile['queries'],
        profile['degrees'][-1],
    )[1]
    candidate['historical_framed_envelope_bytes'] = historical
    candidate['historical_framing_difference_bytes'] = (
        historical - candidate['with_modeled_envelope_bytes']
    )
    print(json.dumps({
        'source_profile': evidence['profile'],
        'modeled_envelope_bytes': MODELED_ENVELOPE_BYTES,
        'reproduced_measured_codec_ceiling': observed,
        'repriced_terminal_candidate': candidate,
        'conditional_terminal_budget': capacity_budget(profile),
    }, indent=2))


if __name__ == '__main__':
    main()
