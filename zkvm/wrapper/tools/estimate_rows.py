"""Apply the documented preliminary three-column budget to a public census."""

import argparse
import json
from pathlib import Path


# See ../FEASIBILITY.md. These are construction budgets, not compiled counts.
GATES = {
    "Poseidon2_16": (32, 1972),
    "CustPoseidon2_16": (34, 2118),
    "CMul": (9, 19),
    "EvPol4": (27, 110),
    "TreeSelector4": (17, 29),
    "SelectValueArity4": (22, 38),
}


def natural(value):
    if type(value) is not int or value < 0:
        raise ValueError("expected a nonnegative integer count")
    return value


def estimate(census, binding_rows):
    binding_rows = natural(binding_rows)
    header = census["header"]
    if header["field_bytes"] != 8 or header["field_modulus"] != "18446744069414584321":
        raise ValueError("expected a Goldilocks census")
    ordinary = 4 * natural(header["ordinary_constraint_count"])
    ordinary += sum(
        natural(census["ordinary_linear_combinations"][position]["nonconstant_nonzero_terms"])
        for position in ("A", "B", "C")
    )
    custom = []
    application_count = 0
    for gate in census["custom_gate_histogram"]:
        name, parameters = gate["template_name"], gate["parameters"]
        if name == "FFT4":
            # Serialized order differs from the Circom declaration order.
            if len(parameters) != 4 or parameters[3] not in ("2", "4"):
                raise ValueError("unsupported FFT4 parameters")
            arity, rows = 24, {"2": 12, "4": 36}[parameters[3]]
        elif name in GATES and parameters == []:
            arity, rows = GATES[name]
        else:
            raise ValueError(f"unsupported custom template or parameters: {name}")
        count = 0
        for application in gate["signal_arities"]:
            if application["signal_arity"] != arity:
                raise ValueError(f"unexpected signal arity for {name}")
            count += natural(application["application_count"])
        application_count += count
        custom.append({"template_name": name, "parameters": parameters,
                       "applications": count, "rows_per_application": rows,
                       "row_budget": count * rows})
    if application_count != natural(census["custom_gate_application_count"]):
        raise ValueError("custom application totals disagree")
    custom_rows = sum(gate["row_budget"] for gate in custom)
    total = ordinary + custom_rows + binding_rows
    log_rows = (max(1, total) - 1).bit_length()
    domain = 1 << log_rows
    return {
        "model": "unoptimized-three-column-arithmetic-v1",
        "compiled_relation": False,
        "ordinary_row_budget": ordinary,
        "custom_row_budget": custom_rows,
        "binding_and_other_reserved_rows": binding_rows,
        "total_row_budget": total,
        "log2_arithmetic_domain": log_rows,
        "arithmetic_domain_rows": domain,
        "arithmetic_domain_within_goldilocks_two_adicity": log_rows <= 32,
        "encoding_domains_checked": False,
        "memory_components_not_peak": {
            "three_witness_columns_bytes": 24 * domain,
            "raw_circom_wires_bytes": 8 * natural(header["wire_count"]),
            "per_base_field_column_bytes": 8 * domain,
            "per_quadratic_column_bytes": 16 * domain,
            "per_cubic_column_bytes": 24 * domain,
        },
        "custom_budgets": custom,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("census", type=Path)
    parser.add_argument("--binding-rows", type=int, required=True,
                        help="explicit budget for bindings and other compiler rows")
    args = parser.parse_args()
    try:
        with args.census.open(encoding="utf-8") as source:
            report = estimate(json.load(source), args.binding_rows)
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.exit(1, f"row estimate: {error}\n")
    print(json.dumps(report, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
