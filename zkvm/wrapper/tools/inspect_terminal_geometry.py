#!/usr/bin/env python3
"""Inspect the exact frozen size37-v1 verifier and report without rebuilding."""

import argparse
import hashlib
import json
from io import BytesIO
from pathlib import Path

from plonky2_terminal_zk_cost import ledger


VERIFIER_SHA256 = "3ec9ff731a7d95681ffef50edee8a3062afb8759409135c0d85e6d8f5e037716"
REPORT_SHA256 = "c907d5f0238add43fc407047349ac50ff9c02756b7e5ac2fcae798edc0785090"
HASH_BYTES = 25
# Zero-based tag in the pinned DefaultGateSerializer.
NOOP_TAG = 9


def read_pinned(path, expected):
    raw = path.read_bytes()
    actual = hashlib.sha256(raw).hexdigest()
    if actual != expected:
        raise ValueError(f"{path.name} SHA-256 {actual}, expected {expected}")
    return raw


def parse_verifier(raw):
    # write_verifier_circuit_data serializes verifier-only data, then common data.
    source = BytesIO(raw)

    def skip(count):
        if len(source.read(count)) != count:
            raise ValueError("truncated verifier")

    def uint(count=8):
        data = source.read(count)
        if len(data) != count:
            raise ValueError("truncated verifier")
        return int.from_bytes(data, "little")

    def vector():
        return [uint() for _ in range(uint())]

    def fri_config():
        rate_bits, cap_height, queries = uint(), uint(), uint()
        work_bits = uint(4)
        if uint(1) != 0:
            raise ValueError("expected Fixed FRI reduction strategy")
        return {
            "rate_bits": rate_bits,
            "cap_height": cap_height,
            "queries": queries,
            "work_bits": work_bits,
            "folds": vector(),
        }

    verifier_cap_height = uint()
    skip(((1 << verifier_cap_height) + 1) * HASH_BYTES)

    wires, routed, configured_constants = uint(), uint(), uint()
    security_bits, num_challenges, configured_quotient_factor = uint(), uint(), uint()
    use_base_arithmetic_gate, zero_knowledge = uint(1), uint(1)
    config = fri_config()
    params_config = fri_config()
    folds, degree_bits, hiding = vector(), uint(), uint(1)
    if config != params_config or config["folds"] != folds:
        raise ValueError("inconsistent FRI geometry")

    selector_indices = vector()
    selector_groups = [[uint(), uint()] for _ in range(uint())]
    quotient_factor, gate_constraints, constant_columns, public_inputs = (
        uint(), uint(), uint(), uint())
    sigma_columns = uint()
    skip(sigma_columns * 8)
    partial_products, lookup_polynomials, lookup_selectors, lookup_tables = (
        uint(), uint(), uint(), uint())
    if lookup_tables != 0:
        raise ValueError("unexpected lookup tables")
    gate_count = uint()
    first_gate_tag = uint(4)
    if first_gate_tag != NOOP_TAG or gate_count != len(selector_indices):
        raise ValueError("expected NoopGate first and one selector index per gate")
    if len(selector_groups) + configured_constants != constant_columns:
        raise ValueError("unexpected constant column assembly")
    if verifier_cap_height != config["cap_height"] or sigma_columns != routed:
        raise ValueError("inconsistent cap or sigma width")
    return {
        "rows": 1 << degree_bits,
        "degree_bits": degree_bits,
        "wires": wires,
        "routed_wires": routed,
        "public_inputs": public_inputs,
        "configured_constants": configured_constants,
        "constant_columns": constant_columns,
        "sigma_columns": sigma_columns,
        "constants_and_sigmas_width": constant_columns + sigma_columns,
        "gate_count": gate_count,
        "first_gate_tag": first_gate_tag,
        "first_gate_name": "NoopGate",
        "selector_groups": selector_groups,
        "selector_indices": selector_indices,
        "gate_constraints": gate_constraints,
        "partial_products": partial_products,
        "lookup_tables": lookup_tables,
        "lookup_polynomials": lookup_polynomials,
        "lookup_selectors": lookup_selectors,
        "num_challenges": num_challenges,
        "configured_quotient_factor": configured_quotient_factor,
        "quotient_factor": quotient_factor,
        "security_bits_parameter": security_bits,
        "use_base_arithmetic_gate": bool(use_base_arithmetic_gate),
        "zero_knowledge": bool(zero_knowledge),
        "fri_hiding": bool(hiding),
        "fri": config,
    }


def inspect(verifier, report):
    geometry = parse_verifier(verifier)
    final = next(stage for stage in report["stages"] if stage["stage"] == "final")
    frozen_bound = final["compact_upper_bound"]
    frozen_widths = frozen_bound["initial_leaf_field_elements"]
    if (geometry["rows"] != final["rows"]
            or geometry["public_inputs"] != final["public_inputs"]
            or geometry["fri"]["folds"] != final["fri_folds"]
            or geometry["constants_and_sigmas_width"] != frozen_widths[0]):
        raise ValueError("frozen verifier and report disagree")

    ordinary_rows, adjacent_pairs = 32, 240
    added_rows = ordinary_rows + 2 * adjacent_pairs
    pre_padding_upper_bound = geometry["rows"] + added_rows
    padded_degree_bits_upper_bound = (pre_padding_upper_bound - 1).bit_length()
    widths = (geometry["constants_and_sigmas_width"], geometry["wires"] + 4, 14, 24)
    profiles = ((geometry["degree_bits"], (3, 3)),
                (padded_degree_bits_upper_bound, (4, 3)))
    packet_bounds = [
        ledger(degree_bits=degree_bits, rate_bits=geometry["fri"]["rate_bits"],
               queries=geometry["fri"]["queries"], folds=folds,
               widths=widths, openings=208)["complete_bound_bytes"]
        for degree_bits, folds in profiles
    ]
    return {
        "report_sha256": REPORT_SHA256,
        "verifier_sha256": VERIFIER_SHA256,
        "frozen": {
            **geometry,
            "gates_before_build": final["gates_before_build"],
            "oracle_widths": frozen_widths,
        },
        "terminal_only_projection": {
            "ordinary_mask_rows": ordinary_rows,
            "adjacent_mask_pairs": adjacent_pairs,
            "added_rows": added_rows,
            "pre_padding_rows_upper_bound": pre_padding_upper_bound,
            "padded_rows_upper_bound": 1 << padded_degree_bits_upper_bound,
            "oracle_widths": list(widths),
            "profiles": [
                {"degree_bits": degree_bits, "folds": list(folds),
                 "complete_packet_upper_bound_bytes": packet_bound}
                for (degree_bits, folds), packet_bound in zip(
                    profiles, packet_bounds, strict=True)
            ],
            "maximum_packet_upper_bound_bytes": max(packet_bounds),
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verifier", type=Path)
    parser.add_argument("report", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        verifier = read_pinned(args.verifier, VERIFIER_SHA256)
        report = json.loads(read_pinned(args.report, REPORT_SHA256))
        rendered = json.dumps(inspect(verifier, report), indent=2, sort_keys=True) + "\n"
        if args.output:
            args.output.write_text(rendered, encoding="utf-8", newline="\n")
        else:
            print(rendered, end="")
    except (OSError, ValueError) as error:
        parser.exit(1, f"{parser.prog}: {error}\n")


if __name__ == "__main__":
    main()
