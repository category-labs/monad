#!/usr/bin/env python3
"""Screen inner affine stage bounds. This script performs arithmetic only."""

import argparse
from fractions import Fraction
from functools import cache
import json
from math import isqrt, log2
from pathlib import Path

from plonky2_terminal_affine_screen import affine_bound


Q_BASE = (1 << 64) - (1 << 32) + 1
Q_EXT = Q_BASE ** 2
BATCH_LEVELS = 9
ROUTED = 80
# All five measured verifiers have G=123. Recheck this ceiling after retuning.
GATE_SLOT_CEILING = 512


def ceil(number):
    return -(-number.numerator // number.denominator)


def schedule(rows, folds):
    product = 1
    shift = 0
    for bits in folds:
        product <<= bits
        shift += bits * product
    minimum = rows + BATCH_LEVELS
    degrees = [minimum + (-minimum - shift) % product]
    for bits in folds:
        arity = 1 << bits
        assert degrees[-1] % arity == 0
        degrees.append(degrees[-1] // arity + bits)
    return degrees


def list_cap(domain, agreement, degree):
    denominator = agreement ** 2 - domain * degree
    if denominator <= 0 or agreement <= degree:
        raise ValueError("Johnson condition")
    return domain * (agreement - degree) // denominator


def exact_level(domain, degree, agreement, multiplicity, cap):
    remaining = multiplicity * agreement - cap
    monomials = min(cap, (remaining - 1) // degree)
    if monomials < 1 or not agreement < domain or Q_EXT < domain * (domain - 1) // 2:
        raise ValueError("affine interpolation preconditions")
    lhs = sum((cap - j + 1) * (remaining - degree * j) for j in range(monomials + 1))
    rhs = domain * sum((cap - j + 1) * (multiplicity - j)
                       for j in range(min(monomials, multiplicity - 1) + 1))
    if lhs <= rhs:
        raise ValueError("affine interpolation inequality")
    squared = domain * degree
    root = isqrt(squared)
    midpoint = (agreement + root) // 2
    if root ** 2 == squared and (agreement + root) % 2 == 0:
        midpoint -= 1
    persistent = list_cap(domain, midpoint, degree + 1)
    adjustment = list_cap(domain, agreement - 1, degree)
    remainder = Fraction(cap ** 2) + Fraction(
        4 * degree ** 2 * monomials ** 2 * cap ** 3 * domain ** 2,
        (agreement - midpoint) ** 2,
    )
    return Fraction(persistent + adjustment, Q_EXT) + remainder / Q_EXT ** 2


@cache
def fixed_bounds(rows, rate, folds, agreement_percent):
    domain = rows << rate
    degrees = schedule(rows, folds)
    agreement = ceil(Fraction(agreement_percent * domain, 100))
    raw_degree = degrees[0] - BATCH_LEVELS
    if agreement <= raw_degree or domain > 1 << 32:
        return None
    lists = list_cap(domain, agreement, raw_degree)
    threshold = Fraction(agreement + BATCH_LEVELS, domain)
    widths = (BATCH_LEVELS, *folds)
    groups = []
    errors = {
        "permutation": lists * Fraction(2 * ROUTED * rows - 1, Q_BASE) ** 3,
        "quotient_scalars": lists * Fraction(GATE_SLOT_CEILING + 32, Q_BASE) ** 3,
        "zeta_domain_and_residual": Fraction(domain + rows + lists * 9 * raw_degree, Q_EXT),
    }
    for index, (strict_degree, levels) in enumerate(zip(degrees, widths)):
        if index != 0:
            domain >>= levels
            threshold += Fraction(levels, domain)
        level_agreement = agreement if index == 0 else ceil(threshold * domain) - levels
        if threshold >= 1 or (level_agreement - 1) ** 2 <= domain * (strict_degree - 1):
            return None
        parameters = affine_bound(domain, strict_degree - 1, levels, level_agreement)
        if parameters is None:
            return None
        multiplicity, cap, _ = parameters
        try:
            bound = sum(exact_level(domain, strict_degree - 1 - i, level_agreement,
                                    multiplicity, cap) for i in range(levels))
        except ValueError:
            return None
        label = "batch" if index == 0 else f"fold_{index}"
        errors[label] = bound
        groups.append(dict(label=label, domain=domain, strict_degree=strict_degree,
                           levels=levels, agreement=level_agreement,
                           multiplicity=multiplicity, cap=cap))
    return threshold, lists, errors, groups


def metrics(rows, rate, folds, agreement_percent, queries, work):
    fixed = fixed_bounds(rows, rate, folds, agreement_percent)
    if fixed is None:
        return None
    threshold, lists, fixed_errors, groups = fixed
    errors = fixed_errors | {
        "work_and_queries": Fraction(min(Q_BASE, 1 << (64 - work)), Q_BASE)
        * min(1, threshold + Fraction(1 << 32, Q_BASE)) ** queries
    }
    return sum(errors.values()), dict(
        rows=rows, rate_bits=rate, folds=folds, strict_degrees=schedule(rows, folds),
        queries=queries, work_bits=work, list_bound=lists, groups=groups,
        configured_agreement_percent=agreement_percent, final_threshold=str(threshold),
        dense_wire_gib=135 * 8 * (rows << rate) / (1 << 30),
        coefficients={name: str(value) for name, value in errors.items()},
        coefficient_bits={name: exponent(value) for name, value in errors.items()},
    )


def exponent(value):
    return log2(value.denominator) - log2(value.numerator)


def shortlist(rows, rate, folds, queries, work, percent_grid):
    candidates = []
    for percent in percent_grid:
        try:
            candidate = metrics(rows, rate, folds, percent, queries, work)
        except ValueError:
            continue
        if candidate is not None:
            candidates.append(candidate)
    if not candidates:
        return None
    error, profile = min(candidates, key=lambda candidate: candidate[0])
    return profile | dict(coefficient_sum=str(error), sum_bits=exponent(error))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    shapes = {
        "leaf": (16384, 3, (4, 4, 4), 28, 16, range(40, 84, 2)),
        "standard_1_2_3": (8192, 3, (4, 4), 28, 16, range(38, 54, 2)),
        "high_rate": (8192, 7, (4, 4), 12, 16, range(10, 24, 2)),
    }
    measured = {name: shortlist(*spec) for name, spec in shapes.items()}
    stronger = []
    for name, (rows, _, folds, _, _, _) in shapes.items():
        for rate, queries, work, percent_grid in (
            (3, 72, 24, range(38, 84, 2)),
            (5, 47, 24, range(20, 34, 2)),
            (7, 35, 24, range(10, 20, 2)),
            (7, 30, 32, range(10, 20, 2)),
        ):
            profile = shortlist(rows, rate, folds, queries, work, percent_grid)
            if profile is not None:
                stronger.append({"stage": name, **profile})
    selected_geometry = {"leaf": (7, 35, 24), "standard_1_2_3": (5, 47, 24),
                         "high_rate": (7, 35, 24)}
    selected = {
        profile["stage"]: profile for profile in stronger
        if (profile["rate_bits"], profile["queries"], profile["work_bits"])
        == selected_geometry[profile["stage"]]
    }
    inner_chain_sum = sum(
        (3 if stage == "standard_1_2_3" else 1) * Fraction(profile["coefficient_sum"])
        for stage, profile in selected.items()
    )
    result = {
        "source": {
            "probe_report": "inner-3-affine-c16-p68/report.json",
            "probe_report_sha256": "ea6e2b7d5586d0c82255424a9f258bc0495cba1750d268772fbf0d629c96d6f0",
            "verifier_inspection_report": "registered-profile-info.json",
            "verifier_inspection_sha256": "ecd9cd461684953bcc60196d2ff0101566bfd8227b5e79606b976b64e497fbd9",
        },
        "conservative_gate_slot_ceiling": GATE_SLOT_CEILING,
        "measured_registration": {
            "verified_affine_stage_count": 5,
            "gate_slots_each": 123,
            "lookup_polynomials_per_challenge": 0,
            "repetitions": 3,
            "routed_wires": 80,
            "quotient_factor": 8,
        },
        "projected_registrations_need_recheck": True,
        "batch_levels": BATCH_LEVELS,
        "routed_wires": ROUTED,
        "repetitions": 3,
        "measured_inner_profiles": measured,
        "screened_geometry_projections": stronger,
        "selected_inner_geometry_rate_queries_work": selected_geometry,
        "selected_inner_coefficient_sum_bits": exponent(inner_chain_sum),
        "budget_accounting": "eta + sum_r(U_r*p_r + gamma_r), plus exact public-input binding",
    }
    encoded = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded, encoding="utf-8")
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
