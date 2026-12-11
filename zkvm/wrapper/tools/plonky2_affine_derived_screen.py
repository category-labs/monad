#!/usr/bin/env python3
"""Regenerate or independently validate the lower-rate affine screen."""

import argparse
from decimal import Decimal as D, ROUND_CEILING
import hashlib
import itertools
import json
import math
from pathlib import Path

import plonky2_terminal_affine_screen as base


RESULT = Path(__file__).resolve().parent.parent / "results/plonky2-affine-derived-low-rate.json"
TRACE_ROWS = (4096, 8192)
WORK_BITS = (32, 36)
RATE_CAPS = (9, 10, 11)
ENVELOPE = 269


def historical_framing(height, folds, queries):
    """Count the legacy query/initial markers and fold markers once."""
    removed = 7 * queries
    for bits in folds:
        height -= bits
        removed += min(queries, 1 << height)
    return removed


def select_profile(n, work, rate_cap):
    q = float(base.BASE)
    field = q * q
    target = 2 ** -100
    candidates = {}
    shapes = [f for k in (1, 2, 3)
              for f in itertools.product(range(1, 7), repeat=k) if sum(f) <= 11]
    for rate in range(1, rate_cap + 1):
        domain = n << rate
        for folds in shapes:
            initial, _, stages, loss = base.stages_for(n, domain, folds)
            if any(top + 1 >= size for size, top, _ in stages):
                continue
            rho = (initial - 1) / domain
            johnson = math.sqrt(rho)
            for index in range(251):
                agreement = round(johnson * (1.001 + .008 * index), 9)
                support = math.ceil(agreement * domain) - 10
                density = support / domain
                if support <= initial or density <= johnson or agreement + loss >= 1:
                    continue
                lists = math.floor((density - rho) / (density * density - rho))
                static = lists * (74 * n / field + (134 / q) ** 2
                                  + (9 * initial - 1) / (field - n - domain))
                if static >= target:
                    continue
                queries = math.ceil(math.log2((target - static) * 2 ** work)
                                    / math.log2(agreement + loss))
                if not 1 <= queries <= 15:
                    continue
                score = static + 2 ** -work * (agreement + loss) ** queries
                candidates.setdefault((rate, folds, queries), []).append((score, str(agreement)))
    ranked = []
    for (rate, folds, queries), agreements in candidates.items():
        height = n.bit_length() - 1 + rate
        _, final, _, _ = base.stages_for(n, n << rate, folds)
        _, historical = base.packet_bounds(height, folds, queries, final)
        removed = historical_framing(height, folds, queries)
        ranked.append((historical - removed, min(agreements)[0], rate, folds,
                       queries, removed, sorted(agreements)))
    for size, _, rate, folds, queries, removed, agreements in sorted(ranked):
        for _, agreement in agreements:
            result = base.verify_candidate(n, rate, folds, work, agreement, queries)
            if result is None:
                continue
            _, _, stages, _ = base.stages_for(n, n << rate, folds)
            assert result["derived_fixed_bytes"] - removed == size
            result.update(
                maximum_rate_bits=rate_cap,
                native_derived_payload_bytes=size - ENVELOPE,
                native_derived_envelope_bytes=size,
                native_framing_bytes_removed=removed,
                strict_degree_schedule=[d + 1 for _, d, _ in stages],
            )
            return result
    return None


def evaluator_digest():
    return hashlib.sha256(Path(base.__file__).read_bytes()).hexdigest()


def regenerate():
    profiles = []
    for n, work, limit in itertools.product(TRACE_ROWS, WORK_BITS, RATE_CAPS):
        profile = select_profile(n, work, limit)
        if profile is not None:
            profiles.append(profile)
    return {
        "scope": "Finite affine terminal coefficients only, before adaptive group counts, Merkle, statement binding or recursion",
        "method": "Reuses verify_candidate from the archived affine screen with a fresh grid and native derived-fixed framing correction",
        "tool_sha256": evaluator_digest(),
        "grid": {
            "trace_rows": list(TRACE_ROWS), "rate_bits": [1, 11], "rate_caps": list(RATE_CAPS),
            "work_bits": list(WORK_BITS), "max_queries": 15, "fold_count": [1, 3],
            "fold_bits": [1, 6], "max_sum_fold_bits": 11,
            "agreement_multiplier": "1.001+0.008*i, 0<=i<=250; round agreement to 9 decimals",
            "ranking": "Smallest native-derived ceiling among screened valid profiles; arithmetic margin as a tie-breaker",
        },
        "application_envelope_bytes": ENVELOPE,
        "profiles": profiles,
    }


def ceil_decimal(value):
    return int(value.to_integral_value(rounding=ROUND_CEILING))


def frontier(height, queries):
    m = min(queries, 2 ** (height - 1))
    return 2 + sum(min(m, 2 ** j) for j in range(1, height)) - m


def validate_profile(profile):
    """Check direct finite sums and the native codec without the base evaluator."""
    q = D(2) ** 64 - D(2) ** 32 + 1
    field = q * q
    n, t, b = (profile[k] for k in ("trace_rows", "queries", "work_bits"))
    domain = profile["lde_points"]
    degrees = profile["strict_degree_schedule"]
    folds = profile["fold_bits"]
    agreement = D(profile["agreement"])
    rate = profile["rate_bits"]
    assert n in TRACE_ROWS and b in WORK_BITS and 1 <= t <= 15
    assert 1 <= rate <= profile["maximum_rate_bits"] <= 11 and domain == n << rate
    assert 1 <= len(folds) <= 3 and all(1 <= bits <= 6 for bits in folds)
    assert sum(folds) <= 11 and len(degrees) == len(folds) + 1
    shift = 0
    product = 1
    for bits in folds:
        product <<= bits
        shift += bits * product
    assert degrees[0] == n + 10 + (-n - 10 - shift) % product
    height = domain.bit_length() - 1
    size = (32 + 25 * (3 + len(folds)) + 165 * 16 + 8 + 16 * degrees[-1]
            + 8 * t * 177 + 75 * frontier(height, t))
    domains = [domain]
    for i, bits in enumerate(folds):
        assert degrees[i] % (1 << bits) == 0
        assert degrees[i + 1] == degrees[i] // (1 << bits) + bits
        height -= bits
        domains.append(1 << height)
        size += 16 * min(t, 1 << height) * ((1 << bits) - 1) + 25 * frontier(height, t)
    assert all(d < v for d, v in zip(degrees, domains, strict=True))
    assert size == profile["native_derived_payload_bytes"]
    assert size + ENVELOPE == profile["native_derived_envelope_bytes"]
    removed = historical_framing(domain.bit_length() - 1, folds, t)
    assert removed == profile["native_framing_bytes_removed"]
    assert size + ENVELOPE + removed == profile["derived_fixed_bytes"]

    start = ceil_decimal(agreement * domain) - 10
    rho, density = D(degrees[0] - 1) / domain, D(start) / domain
    assert start > degrees[0] and density ** 2 > rho
    lists = int((density - rho) / (density ** 2 - rho))
    assert lists == profile["list_bound"]
    coefficients = {
        "permutation": lists * 74 * n / field,
        "quotient": lists * (134 / q) ** 2,
        "deep": lists * D(9 * degrees[0] - 1) / (field - n - domain),
    }
    threshold = agreement + D(10) / domain
    stages = zip(profile["affine_parameters"], domains, degrees, [10, *folds], strict=True)
    for i, (row, v, d_max, levels) in enumerate(stages):
        m, cap, count = (row[k] for k in ("multiplicity", "interpolation_cap", "agreement"))
        assert (row["domain"], row["largest_degree"], row["levels"]) == (v, d_max - 1, levels)
        assert count == (start if i == 0 else ceil_decimal(agreement * v))
        if i:
            threshold += D(levels) / v
        errors = []
        for d in range(d_max - levels, d_max):
            M = min(cap, (m * count - cap - 1) // d)
            midpoint = ceil_decimal((count + D(v * d).sqrt()) / 2) - 1
            assert M > 0 and midpoint ** 2 > v * (d + 1) and field > v * (v - 1) // 2
            left = sum((cap - j + 1) * (m * count - cap - d * j) for j in range(M + 1))
            right = v * sum((m - j) * (cap - j + 1) for j in range(min(M, m - 1) + 1))
            assert left > right
            persistent = v * (midpoint - d - 1) // (midpoint ** 2 - v * (d + 1))
            adjustment = v * (count - 1 - d) // ((count - 1) ** 2 - v * d)
            remainder = (cap ** 2 + 4 * d ** 2 * M ** 2 * cap ** 3
                         * (D(v) / (count - midpoint)) ** 2) / field ** 2
            errors.append((persistent + adjustment) / field + remainder)
        coefficients["batch" if i == 0 else f"fold_{i}"] = levels * max(errors)
    assert abs(threshold - D(profile["final_agreement"])) < D("1e-80")
    coefficients["work_and_query"] = D(2) ** -b * threshold ** t
    for label, error in coefficients.items():
        assert abs(error / D(profile["field_and_trial_coefficients"][label]) - 1) < D("1e-80")
    total = sum(coefficients.values())
    assert total <= D(2) ** -100
    assert abs(float(-total.ln() / D(2).ln()) - profile["coefficient_bits"]) < 1e-10
    assert profile["dense_wire_gib"] == 135 * 8 * domain / (1 << 30)
    assert profile["expected_unbounded_work_trials"] == 1 << b


def validate(results):
    if not __debug__:
        raise RuntimeError("Run without Python optimization to enable the independent checks")
    if results["tool_sha256"] != evaluator_digest():
        raise ValueError("base evaluator differs from the digest recorded with the results")
    assert results["application_envelope_bytes"] == ENVELOPE
    keys = [(row["trace_rows"], row["work_bits"], row["maximum_rate_bits"])
            for row in results["profiles"]]
    expected = [key for key in itertools.product(TRACE_ROWS, WORK_BITS, RATE_CAPS)
                if key[1:] != (32, 9)]
    assert keys == expected
    for profile in results["profiles"]:
        validate_profile(profile)
    print(f"Validated {len(results['profiles'])} profiles with direct finite sums and native framing.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="validate the saved bounds (default)")
    mode.add_argument("--regenerate", action="store_true", help="rerun the grid and write the result")
    parser.add_argument("--output", type=Path, default=RESULT, help="result JSON path")
    args = parser.parse_args()
    if args.regenerate:
        result = regenerate()
        validate(result)
        args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    else:
        validate(json.loads(args.output.read_text(encoding="utf-8")))


if __name__ == "__main__":
    main()
