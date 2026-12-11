#!/usr/bin/env python3
"""Check the fixed F4 thresholds and path-weight identities; no parameter search."""

import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path


DOCS = Path(__file__).resolve().parents[1]
F2_SHA256 = "f0a93112082492a627296c3f75e417a8840b2c0230120364b5ae05519a6bba9b"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def ceil(value):
    return -(-value.numerator // value.denominator)


def reverse(value, bits):
    out = 0
    for _ in range(bits):
        out = (out << 1) | (value & 1)
        value >>= 1
    return out


def finite_path_checks():
    # All Boolean link patterns for eight original positions and two binary
    # folds. This checks nonuniform partial fibers, not a cryptographic prover.
    cases = 0
    for initial in range(1 << 8):
        c0 = [(initial >> x) & 1 for x in range(8)]
        for link0 in range(1 << 4):
            c1 = [((link0 >> y) & 1) * (c0[2*y] + c0[2*y+1]) for y in range(4)]
            for link1 in range(1 << 2):
                c2 = [((link1 >> y) & 1) * (c1[2*y] + c1[2*y+1]) for y in range(2)]
                for stage, counts in enumerate((c0, c1, c2)):
                    expected = [0] * len(counts)
                    for x in range(8):
                        passes = bool((initial >> x) & 1)
                        if stage >= 1:
                            passes &= bool((link0 >> (x >> 1)) & 1)
                        if stage >= 2:
                            passes &= bool((link1 >> (x >> 2)) & 1)
                        expected[x >> stage] += passes
                    require(counts == expected, "path pushforward differs from direct counting")
                    require(all(0 <= c <= (1 << stage) for c in counts), "weight cap violated")
                cases += 1
    # Every possible capped count vector at each child domain, including
    # zeros representing a restricted polynomial-agreement support.
    deletion_cases = 0
    for size, cap in ((4, 2), (2, 4)):
        for counts in product(range(cap + 1), repeat=size):
            mass = sum(counts)
            support = sum(c > 0 for c in counts)
            require(support >= ceil(Fraction(mass, cap)), "weighted cardinality bound")
            for deleted in [-1] + list(range(size)):
                retained = mass - (0 if deleted < 0 else counts[deleted])
                require(retained >= mass - cap, "one-position loss exceeds weight cap")
                deletion_cases += 1
    return {"all_two_fold_link_patterns": cases, "capped_support_deletion_cases": deletion_cases}


def index_checks():
    cases = 0
    for log_size in range(1, 13):
        for bits in range(1, min(6, log_size) + 1):
            for index in range(1 << log_size):
                block, within = divmod(index, 1 << bits)
                parent_exp = reverse(index, log_size)
                child_exp = reverse(block, log_size - bits)
                require(parent_exp == child_exp + (1 << (log_size - bits)) * reverse(within, bits),
                        "bit reversal does not identify the registered fiber")
                require(parent_exp % (1 << (log_size - bits)) == child_exp,
                        "child exponent differs after powering")
                cases += 1
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--source-root", type=Path)
    args = parser.parse_args()
    require(not args.output.exists(), "preserve existing certificates; use a new output path")
    f2_path = DOCS / "results/plonky2-foundation-v1-affine-certificate.json"
    require(digest(f2_path) == F2_SHA256, "F2 certificate changed")
    f2 = json.loads(f2_path.read_text(encoding="utf-8"))
    profile_path = DOCS / "results" / f2["source"]
    require(digest(profile_path) == f2["source_sha256"], "saved profile changed")
    saved = json.loads(profile_path.read_text(encoding="utf-8"))
    matches = [p for p in saved["profiles"] if
               (p["trace_rows"], p["rate_bits"], p["queries"], p["work_bits"], p["fold_bits"])
               == (8192, 11, 13, 32, [4, 3])]
    require(len(matches) == 1, "fixed profile not unique")
    profile = matches[0]
    domains, degrees, folds = f2["domains"], f2["strict_degrees"], f2["fold_bits"]
    rows = f2["weighted_thresholds"]
    thresholds = [Fraction(row["threshold_exact"]) for row in rows]
    require(len(domains) == len(degrees) == len(thresholds) == len(folds) + 1, "schedule lengths")
    require(0 < thresholds[0] <= thresholds[-1] < 1, "threshold range")
    initial_count = ceil(domains[0] * thresholds[0])
    required_raw = rows[0]["required_common_support"]
    require(initial_count >= required_raw + 10, "batch reversal lacks common support")
    require(required_raw > degrees[0] - 10, "F1 root-count threshold")
    require(domains[0] == profile["lde_points"], "initial domain mismatch")
    transfers = []
    for i, bits in enumerate(folds):
        arity = 1 << bits
        require(domains[i] == arity * domains[i+1], "fiber domain count")
        require(degrees[i] % arity == 0 and degrees[i+1] == degrees[i] // arity + bits,
                "F2 degree recurrence")
        child_size = domains[i+1]
        require(thresholds[i+1] == thresholds[i] + Fraction(bits, child_size), "weight loss changed")
        target = rows[i+1]["required_common_support"]
        require(target <= ceil(thresholds[i] * child_size), "F2 transfer input threshold")
        child_support = ceil(thresholds[i+1] * child_size)
        require(child_support >= target + bits, "F2 designated support too small")
        transfers.append({
            "fold": i, "parent_domain": domains[i], "child_domain": child_size,
            "fiber_size": arity, "discarded_child_positions": bits,
            "loss_exact": str(Fraction(bits, child_size)),
            "minimum_child_agreement_positions": child_support,
            "positions_after_loss": child_support - bits,
            "required_F2_positions": target,
        })
    require(all(d < v for d, v in zip(degrees, domains)), "degree reaches domain")
    require(thresholds[-1] == Fraction(profile["final_agreement"]), "saved final threshold changed")
    queries, work = profile["queries"], profile["work_bits"]
    require(1 <= queries <= 15 and 0 <= work <= 48, "unsupported sampling parameters")
    query_error = thresholds[-1] ** queries
    joint_error = query_error / (1 << work)
    source_check = {"performed": False}
    if args.source_root:
        manifest_path = DOCS / "results/plonky2-foundation-v1-source.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        for name, expected in manifest["source_files"].items():
            path = args.source_root / name
            require(path.is_file(), f"missing source {name}")
            require(path.stat().st_size == expected["bytes"] and digest(path) == expected["sha256"],
                    f"pinned source changed: {name}")
        source_check = {"performed": True, "files_matched": len(manifest["source_files"]),
                        "manifest_sha256": digest(manifest_path),
                        "archive_sha256": manifest["archive_sha256"]}
    report = {
        "status": "F4 finite checks passed for the unchanged F2 example",
        "scope": "Fixed-word public-coin acceptance and conditional adaptive trial lemma",
        "parameter_search": False, "backend_changes": False,
        "f2_certificate_sha256": digest(f2_path), "checker_sha256": digest(Path(__file__)),
        "domains": domains, "strict_degrees": degrees, "fold_bits": folds,
        "thresholds_exact": [str(x) for x in thresholds],
        "fold_transfers": transfers,
        "initial_agreement_positions": initial_count,
        "batch_loss_positions": 10, "raw_common_support_lower_bound": initial_count - 10,
        "raw_common_support_required": required_raw,
        "queries_with_replacement": queries, "work_bits": work,
        "work_index_limit_per_prefix": 128 << work,
        "query_coefficient_exact": str(query_error),
        "one_trial_joint_coefficient_exact": str(joint_error),
        "query_coefficient_decimal_illustration": float(query_error),
        "one_trial_joint_coefficient_decimal_illustration": float(joint_error),
        "F2_exception_exact": f2["sum_error_exact"],
        "single_public_coin_no_tuple_bound_exact": str(Fraction(f2["sum_error_exact"]) + joint_error),
        "adaptive_rule": "Multiply only the joint coefficient by a prior upper bound on activated trials; F5 supplies its interface and budgets",
        "finite_path_checks": finite_path_checks(),
        "bit_reversal_cases": index_checks(),
        "source_check": source_check,
        "remaining_obligations": ["F5 frozen words and field/ROM coupling", "F3 exact public-input hash premise",
                                  "F6 zero knowledge", "F7 concrete total budgets", "F8 full implementation correspondence",
                                  "F9 application compiler and projection"],
    }
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({key: report[key] for key in ["status", "raw_common_support_lower_bound",
          "raw_common_support_required", "one_trial_joint_coefficient_decimal_illustration",
          "finite_path_checks", "bit_reversal_cases", "source_check"]}, indent=2))


if __name__ == "__main__":
    main()
