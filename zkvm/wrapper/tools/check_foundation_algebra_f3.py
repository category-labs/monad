#!/usr/bin/env python3
"""Check F3 arithmetic on the frozen F2 example; no search or proving jobs."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path


DOCS = Path(__file__).resolve().parents[1]
F2_SHA256 = "f0a93112082492a627296c3f75e417a8840b2c0230120364b5ae05519a6bba9b"
Q_BASE = (1 << 64) - (1 << 32) + 1


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--source-root", type=Path,
                        help="Also verify all files against the pinned source manifest")
    args = parser.parse_args()
    f2_path = DOCS / "results/plonky2-foundation-v1-affine-certificate.json"
    require(digest(f2_path) == F2_SHA256, "F2 certificate changed; review the dependency")
    f2 = json.loads(f2_path.read_text(encoding="utf-8"))
    n = f2["trace_rows"]
    domain = f2["domains"][0]
    d0 = f2["strict_degrees"][0]
    agreement = f2["weighted_thresholds"][0]["required_common_support"]
    bound = d0 - 10
    degree = bound - 1
    require(bound >= n, "F2 honest-degree lower bound")
    require(agreement > bound and agreement <= domain, "F1 common-support threshold")
    require(agreement**2 > domain * degree, "Johnson denominator must be positive")
    list_bound = domain * (agreement - degree) // (agreement**2 - domain * degree)
    require(list_bound >= 1, "empty candidate bound")

    profile_path = DOCS / "results" / f2["source"]
    require(digest(profile_path) == f2["source_sha256"], "fixed saved profile changed")
    saved = json.loads(profile_path.read_text(encoding="utf-8"))
    matches = [p for p in saved["profiles"]
               if p["trace_rows"] == n and p["lde_points"] == domain
               and p["fold_bits"] == f2["fold_bits"] and p["queries"] == 13
               and p["work_bits"] == 32]
    require(len(matches) == 1, "fixed F2 profile is not unique")
    overlap = matches[0]["queries"] + 2
    require(8 * overlap <= n, "invalid quotient overlap")
    offsets = [j * (n - overlap) for j in range(8)] + [7 * n]
    require(offsets == sorted(set(offsets)), "quotient offsets not increasing")
    require(max(offsets) == 7 * n, "quotient maximum offset")
    constraint_degree = 9 * degree
    quotient_degree = max(offsets) + degree
    residual_degree = max(constraint_degree, n + quotient_degree)
    require(residual_degree <= 9 * d0 - 1, "archived conservative DEEP bound too small")
    # Check the boundary case separately: silently using 9e there is wrong.
    boundary_e = n - 1
    require(max(9 * boundary_e, 8 * n + boundary_e) == 9 * n - 1,
            "boundary-case degree accounting")
    field = Q_BASE * Q_BASE
    require(field == f2["field_order"] and field > n + domain, "field/domain mismatch")
    # Arithmetic illustration only. Actual registration must supply its G.
    gate_slots = 123
    scalar_slots = gate_slots + 12
    errors = {
        "permutation": Fraction(list_bound * 74 * n, field),
        "scalar_combination": list_bound * min(Fraction(1), Fraction(scalar_slots - 1, Q_BASE))**2,
        "deep": list_bound * min(Fraction(1), Fraction(residual_degree, field - n - domain)),
    }
    source_check = {"performed": False}
    if args.source_root is not None:
        manifest_path = DOCS / "results/plonky2-foundation-v1-source.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        for name, expected in manifest["source_files"].items():
            path = args.source_root / name
            require(path.is_file(), f"missing pinned source: {name}")
            require(path.stat().st_size == expected["bytes"] and digest(path) == expected["sha256"],
                    f"pinned source changed: {name}")
        source_check = {
            "performed": True,
            "files_matched": len(manifest["source_files"]),
            "manifest_sha256": digest(manifest_path),
            "archive_sha256": manifest["archive_sha256"],
        }
    report = {
        "status": "F3 arithmetic checked on the fixed F2 example",
        "scope": "Public-coin algebraic implication; not a complete security level",
        "parameter_search": False,
        "backend_changes": False,
        "f2_certificate_sha256": digest(f2_path),
        "checker_sha256": digest(Path(__file__)),
        "base_field_order": Q_BASE,
        "extension_field_order": field,
        "trace_rows": n,
        "evaluation_points": domain,
        "strict_initial_degree": d0,
        "strict_raw_degree": bound,
        "inclusive_raw_degree": degree,
        "raw_degree_slack_over_n_minus_one": degree - (n - 1),
        "common_support": agreement,
        "tuple_list_bound": list_bound,
        "quotient_overlap": overlap,
        "quotient_offsets": offsets,
        "constraint_degree_bound": constraint_degree,
        "reconstructed_quotient_degree_bound": quotient_degree,
        "residual_degree_bound": residual_degree,
        "illustrative_gate_slots": gate_slots,
        "scalar_constraint_slots": scalar_slots,
        "gate_slot_scope": "Explicit illustration only; actual application registration not certified",
        "errors_exact": {key: str(value) for key, value in errors.items()},
        "sum_error_exact": str(min(Fraction(1), sum(errors.values(), Fraction(0)))),
        "errors_decimal_illustration": {key: float(value) for key, value in errors.items()},
        "not_included": ["F2 errors", "F4 acceptance", "F5 commitments and adaptive ROM trials",
                         "Poseidon public-input collision bound", "F6 zero knowledge",
                         "F8 complete implementation correspondence", "F9 application projection"],
        "source_check": source_check,
    }
    rendered = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(rendered, encoding="utf-8")
    print(rendered, end="")


if __name__ == "__main__":
    main()
