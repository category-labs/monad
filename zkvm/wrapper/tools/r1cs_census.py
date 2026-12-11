"""Count the public structure of a ProofMan Goldilocks R1CS v1 artifact.

Supports ordinary files with an optional wire-to-label map and extended
files with all five Circom sections. The census checks binary structure and
ranges. It performs no constraint or custom-gate semantic validation and
takes no witness input.
"""

import argparse
from collections import Counter
import json
from pathlib import Path
import struct


GOLDILOCKS = 0xFFFFFFFF00000001
POSEIDON2_TEMPLATES = {
    "CMul",
    "CustPoseidon2_16",
    "EvPol4",
    "FFT4",
    "Poseidon2_16",
    "SelectValueArity4",
    "TreeSelector4",
}
TERM = struct.Struct("<IQ")
U32 = struct.Struct("<I")
U64 = struct.Struct("<Q")
SECTION_HEADER = struct.Struct("<IQ")
GATE_APPLICATION = struct.Struct("<II")
CHUNK_RECORDS = 4096


class CensusError(ValueError):
    """The input is malformed or outside the supported R1CS format."""


class BoundedReader:
    def __init__(self, source, start, size, context):
        self.source = source
        self.source.seek(start)
        self.remaining = size
        self.context = context

    def require(self, size):
        if size > self.remaining:
            raise CensusError(f"{self.context} exceeds its byte boundary")

    def read(self, size):
        self.require(size)
        data = self.source.read(size)
        if len(data) != size:
            raise CensusError(f"truncated {self.context}")
        self.remaining -= size
        return data

    def unpack(self, layout):
        return layout.unpack(self.read(layout.size))

    def records(self, count, layout):
        self.require(count * layout.size)
        while count:
            batch = min(count, CHUNK_RECORDS)
            yield from layout.iter_unpack(self.read(batch * layout.size))
            count -= batch

    def finish(self):
        if self.remaining:
            raise CensusError(f"trailing bytes in {self.context}")


def read_sections(source):
    file_size = source.seek(0, 2)
    reader = BoundedReader(source, 0, file_size, "R1CS file")
    if reader.read(4) != b"r1cs":
        raise CensusError("invalid R1CS magic")
    version, section_count = reader.unpack(struct.Struct("<II"))
    if version != 1:
        raise CensusError(f"unsupported R1CS version {version}")
    if section_count not in (2, 3, 5):
        raise CensusError(f"unsupported R1CS section count {section_count}")

    sections = {}
    for _ in range(section_count):
        section_id, size = reader.unpack(SECTION_HEADER)
        if not 1 <= section_id <= section_count or section_id in sections:
            raise CensusError(f"unknown or duplicate section {section_id}")
        reader.require(size)
        start = source.tell()
        sections[section_id] = (start, size)
        source.seek(start + size)
        reader.remaining -= size
    reader.finish()
    return sections


def read_header(reader):
    width, modulus = reader.unpack(TERM)
    if width != U64.size or modulus != GOLDILOCKS:
        raise CensusError("unsupported field encoding (expected 8-byte Goldilocks)")
    wires, outputs, public_inputs, private_inputs, labels, constraints = (
        reader.unpack(struct.Struct("<IIIIQI"))
    )
    reader.finish()
    if 1 + outputs + public_inputs + private_inputs > wires:
        raise CensusError("header input/output counts exceed the wire count")
    return {
        "field_bytes": width,
        "field_modulus": str(modulus),
        "wire_count": wires,
        "public_output_count": outputs,
        "public_input_count": public_inputs,
        "private_input_count": private_inputs,
        "label_count": labels,
        "ordinary_constraint_count": constraints,
    }


def read_constraints(reader, count, wires):
    # Each constraint contains the length prefixes of A, B and C.
    reader.require(count * 3 * U32.size)
    combinations = [
        {"stored_terms": 0, "nonconstant_nonzero_terms": 0, "max_stored_terms": 0}
        for _ in range(3)
    ]
    for index in range(count * 3):
        (terms,) = reader.unpack(U32)
        summary = combinations[index % 3]
        summary["stored_terms"] += terms
        summary["max_stored_terms"] = max(summary["max_stored_terms"], terms)
        for wire, coefficient in reader.records(terms, TERM):
            if wire >= wires:
                raise CensusError("constraint wire is out of range")
            if coefficient >= GOLDILOCKS:
                raise CensusError("constraint coefficient is outside Goldilocks")
            if wire != 0 and coefficient != 0:
                summary["nonconstant_nonzero_terms"] += 1
    reader.finish()
    return dict(zip(("A", "B", "C"), combinations))


def read_gate_definitions(reader):
    (count,) = reader.unpack(U32)
    reader.require(count * (2 + U32.size))
    definitions = []
    for _ in range(count):
        name = bytearray()
        while (byte := reader.read(1)) != b"\0":
            name.extend(byte)
        if not name:
            raise CensusError("empty custom gate name")
        try:
            template = name.decode("utf-8")
        except UnicodeDecodeError as error:
            raise CensusError("invalid UTF-8 custom gate name") from error
        (param_count,) = reader.unpack(U32)
        parameters = tuple(value for (value,) in reader.records(param_count, U64))
        if any(value >= GOLDILOCKS for value in parameters):
            raise CensusError("custom gate parameter is outside Goldilocks")
        definitions.append((template, parameters))
    reader.finish()
    return definitions


def read_gate_applications(reader, definition_count, wires):
    (count,) = reader.unpack(U32)
    reader.require(count * GATE_APPLICATION.size)
    arities = Counter()
    for _ in range(count):
        gate_id, arity = reader.unpack(GATE_APPLICATION)
        if gate_id >= definition_count:
            raise CensusError("custom gate application references an undefined gate")
        for (wire,) in reader.records(arity, U64):
            if wire >= wires:
                raise CensusError("custom gate wire is out of range")
        arities[gate_id, arity] += 1
    reader.finish()
    return count, arities


def census(source):
    sections = read_sections(source)

    def section(section_id):
        start, size = sections[section_id]
        return BoundedReader(source, start, size, f"R1CS section {section_id}")

    header = read_header(section(1))
    wires = header["wire_count"]
    combinations = read_constraints(section(2), header["ordinary_constraint_count"], wires)
    if 3 in sections:
        wire_to_label = section(3)
        for (label,) in wire_to_label.records(wires, U64):
            if label >= header["label_count"]:
                raise CensusError("wire-to-label entry is out of range")
        wire_to_label.finish()

    definitions = []
    application_count = 0
    arities = Counter()
    if len(sections) == 5:
        definitions = read_gate_definitions(section(4))
        application_count, arities = read_gate_applications(
            section(5), len(definitions), wires
        )

    definition_counts = Counter(definitions)
    applications_by_shape = Counter()
    for (gate_id, arity), count in arities.items():
        applications_by_shape[definitions[gate_id], arity] += count
    arities_by_definition = {definition: [] for definition in definition_counts}
    for (definition, arity), count in sorted(applications_by_shape.items()):
        arities_by_definition[definition].append(
            {"signal_arity": arity, "application_count": count}
        )

    return {
        "r1cs_version": 1,
        "semantic_validation": False,
        "header": header,
        "ordinary_linear_combinations": combinations,
        "custom_gate_definition_count": len(definitions),
        "custom_gate_application_count": application_count,
        "custom_gate_histogram": [
            {
                "template_name": template,
                "parameters": [str(value) for value in parameters],
                "definition_count": count,
                "signal_arities": arities_by_definition[template, parameters],
            }
            for (template, parameters), count in sorted(definition_counts.items())
        ],
        "unrecognized_poseidon2_templates": sorted(
            {template for template, _ in definitions} - POSEIDON2_TEMPLATES
        ),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("r1cs", type=Path, help="path to the public .r1cs artifact")
    args = parser.parse_args()
    try:
        with args.r1cs.open("rb") as source:
            report = census(source)
    except (OSError, CensusError) as error:
        parser.exit(1, f"r1cs census: {error}\n")
    print(json.dumps(report, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
