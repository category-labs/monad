#!/usr/bin/env python3
"""Screen the five inner stages of an unregistered affine geometry report."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

from plonky2_inner_affine_screen import (
    BATCH_LEVELS,
    GATE_SLOT_CEILING,
    Q_EXT,
    ROUTED,
    exponent,
    metrics,
    schedule,
)


INNER_STAGES = ("leaf", "standard_1", "standard_2", "standard_3", "high_rate")


def integers(**values):
    for name, value in values.items():
        if type(value) is not int:
            raise ValueError(f"{name} must be an integer")
    return values


def checked_geometry(stage):
    config = stage["config"]
    fri = config["fri_config"]
    combiner = fri["combiner"]
    if not isinstance(combiner, dict) or set(combiner) != {"Affine"}:
        raise ValueError("expected the affine FRI combiner")
    geometry = integers(
        rows=stage["padded_rows"],
        rate_bits=fri["rate_bits"],
        queries=fri["num_query_rounds"],
        work_bits=fri["proof_of_work_bits"],
        cap_height=fri["cap_height"],
        gate_constraints=stage["num_gate_constraints"],
        routed_wires=config["num_routed_wires"],
        wire_width=config["num_wires"],
        repetitions=config["num_challenges"],
        quotient_factor=stage["quotient_degree_factor"],
        lookup_width=stage["lookup_width"],
        quotient_width=stage["quotient_width"],
        opening_count=stage["extension_openings"],
        public_input_count=stage["num_public_inputs"],
        batch_levels=combiner["Affine"]["batch_levels"],
    )
    if (
        geometry["routed_wires"] != ROUTED or geometry["wire_width"] != 135
        or geometry["repetitions"] != 3 or geometry["quotient_width"] != 24
        or geometry["quotient_factor"] != 8 or geometry["lookup_width"] != 0
        or geometry["batch_levels"] != BATCH_LEVELS
        or not 1 <= geometry["opening_count"] <= 1 << BATCH_LEVELS
        or geometry["public_input_count"] < 0
        or not 0 <= geometry["gate_constraints"] <= GATE_SLOT_CEILING
    ):
        raise ValueError("unsupported PLONK geometry for inherited field bounds")
    rows = geometry["rows"]
    rate = geometry["rate_bits"]
    folds = tuple(stage["folds"])
    if (
        rows <= 0 or rows & (rows - 1) or not 1 <= rate <= 31
        or rows << rate > 1 << 32 or geometry["queries"] < 1
        or not 0 <= geometry["work_bits"] <= 64
        or not folds or any(type(bits) is not int or not 1 <= bits <= 6 for bits in folds)
        or not 0 <= geometry["cap_height"] <= rows.bit_length() - 1 + rate - sum(folds)
    ):
        raise ValueError("unsupported affine domain, fold, query or work configuration")
    if stage["degree_bits"] != rows.bit_length() - 1 or stage["lde_size"] != rows << rate:
        raise ValueError("reported domain disagrees with the stage configuration")
    degrees = schedule(rows, folds)
    if stage["degree_schedule"] != degrees:
        raise ValueError("degree schedule differs from the inner affine schedule")
    domain = rows << rate
    for degree, bits in zip(degrees, (0, *folds)):
        domain >>= bits
        if degree >= domain:
            raise ValueError("degree bound does not fit its domain")
    return geometry | {"folds": folds, "strict_degrees": degrees}


def screen(geometry, agreement_step, singular_safe=False):
    coset_charge = Fraction(geometry["rows"] << geometry["rate_bits"], Q_EXT)
    best = None
    percent = agreement_step
    while percent < 100:
        try:
            result = metrics(
                geometry["rows"], geometry["rate_bits"], geometry["folds"], percent,
                geometry["queries"], geometry["work_bits"],
            )
        except ValueError:
            result = None
        if result is not None and (best is None or result[0] < best[0]):
            error, profile = result
            profile["configured_agreement_percent"] = str(percent)
            best = error, profile
        percent += agreement_step
    if best is None:
        return None
    total, profile = best
    if singular_safe:
        key = "zeta_domain_and_residual"
        residual = Fraction(profile["coefficients"].pop(key)) - coset_charge
        profile["coefficient_bits"].pop(key)
        profile["coefficients"]["zeta_trace_and_residual"] = str(residual)
        profile["coefficient_bits"]["zeta_trace_and_residual"] = exponent(residual)
        total -= coset_charge
    return profile | {"coefficient_sum": str(total), "sum_bits": exponent(total)}


def evaluate(source, agreement_step, singular_safe=False):
    raw = source.read_bytes()
    report = json.loads(raw.decode("utf-8-sig"))
    if report.get("registration") is not False:
        raise ValueError("expected an unregistered geometry report")
    stages = {}
    terminal_present = False
    for item in report["stages"]:
        name = item["stage"]
        if name == "terminal" and not terminal_present:
            terminal_present = True
            continue
        if name not in INNER_STAGES or name in stages:
            raise ValueError(f"unexpected or duplicate stage {name}")
        try:
            geometry = checked_geometry(item)
        except (KeyError, TypeError, ValueError) as error:
            raise ValueError(f"{name}: {error}") from error
        stages[name] = {
            "geometry": geometry,
            "finite_bound": screen(geometry, agreement_step, singular_safe),
        }
    missing = set(INNER_STAGES) - stages.keys()
    if missing:
        raise ValueError(f"missing inner stages: {', '.join(sorted(missing))}")
    total = None
    if all(stage["finite_bound"] is not None for stage in stages.values()):
        total = sum(Fraction(stage["finite_bound"]["coefficient_sum"]) for stage in stages.values())
    result = {
        "source": source.name,
        "source_sha256": sha256(raw).hexdigest(),
        "source_profile": report["profile"],
        "source_geometry_limitation": report.get("surrogate_key_limitation"),
        "registered": False,
        "scope": "Unregistered geometry. No compiled-registration or chain security certificate.",
        "conservative_gate_slot_ceiling": GATE_SLOT_CEILING,
        "agreement_grid_step_percent": str(agreement_step),
        "stages": {name: stages[name] for name in INNER_STAGES},
        "terminal_present_in_source": terminal_present,
        "terminal_excluded": True,
        "inner_coefficient_sum": str(total) if total is not None else None,
        "inner_coefficient_sum_bits": exponent(total) if total is not None else None,
        "budget_accounting": "eta + sum_r(U_r*p_r + gamma_r), plus exact public-input binding and the separate terminal term",
    }
    if singular_safe:
        result["singular_safe"] = {
            "rule": "Complete undefined divided differences with zero; give all singular original paths zero weight. Retain trace-domain exclusion.",
            "analysis": "PLONKY2_INNER_AFFINE_TRANSFER.md",
            "hash_requirement": "Concrete joint batch and work/query avoidance must cover the completed-word and zero-weight predicates.",
        }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("geometry", type=Path)
    parser.add_argument("--agreement-step-percent", type=Fraction, default=Fraction(1))
    parser.add_argument(
        "--singular-safe", action="store_true",
        help="use soundness bounds with singular paths assigned zero weight",
    )
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not 0 < args.agreement_step_percent < 100:
        parser.error("agreement step must be between zero and 100 percent")
    try:
        result = evaluate(args.geometry, args.agreement_step_percent, args.singular_safe)
    except (KeyError, TypeError, ValueError) as error:
        parser.error(str(error))
    encoded = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded, encoding="utf-8")
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
