"""Synthetic binary fixtures for the ProofMan R1CS v1 census."""

import io
import struct
import unittest

from r1cs_census import CensusError, census


PRIME = 18446744069414584321
HEADER = struct.pack("<IQIIIIQI", 8, PRIME, 6, 2, 1, 1, 9, 2)
# Two constraints, each with three sparse linear combinations.
CONSTRAINTS = (
    struct.pack("<IIQIIQIIQ", 1, 3, 7, 1, 4, 9, 1, 1, 63)
    + struct.pack("<III", 0, 0, 0)
)
LABELS = struct.pack("<6Q", 0, 1, 2, 3, 4, 8)
CMUL = b"CMul\0" + struct.pack("<IQ", 1, PRIME - 1)
DEFINITIONS = (
    struct.pack("<I", 4) + CMUL + CMUL
    + b"CMul\0" + struct.pack("<IQ", 1, 4)
    + b"OtherTemplate\0" + struct.pack("<I", 0)
)
APPLICATIONS = (
    struct.pack("<III3Q", 4, 0, 3, 1, 3, 4)
    + struct.pack("<II3Q", 1, 3, 2, 3, 5)
    + struct.pack("<II2Q", 0, 2, 2, 3)
    + struct.pack("<IIQ", 2, 1, 0)
)


def artifact(sections, version=1):
    return b"r1cs" + struct.pack("<II", version, len(sections)) + b"".join(
        struct.pack("<IQ", section_id, len(data)) + data
        for section_id, data in sections
    )


def fixture(header=HEADER, constraints=CONSTRAINTS, labels=LABELS,
            definitions=DEFINITIONS, applications=APPLICATIONS):
    return artifact([
        (5, applications), (3, labels), (4, definitions), (2, constraints), (1, header)
    ])


class CensusTests(unittest.TestCase):
    def test_counts_and_histogram(self):
        report = census(io.BytesIO(fixture()))
        self.assertEqual(report, {
            "r1cs_version": 1,
            "semantic_validation": False,
            "header": {
                "field_bytes": 8,
                "field_modulus": str(PRIME),
                "wire_count": 6,
                "public_output_count": 2,
                "public_input_count": 1,
                "private_input_count": 1,
                "label_count": 9,
                "ordinary_constraint_count": 2,
            },
            "custom_gate_definition_count": 4,
            "ordinary_linear_combinations": {
                name: {"stored_terms": 1, "nonconstant_nonzero_terms": 1,
                       "max_stored_terms": 1}
                for name in ("A", "B", "C")
            },
            "custom_gate_application_count": 4,
            "custom_gate_histogram": [
                {
                    "template_name": "CMul",
                    "parameters": ["4"],
                    "definition_count": 1,
                    "signal_arities": [{"signal_arity": 1, "application_count": 1}],
                },
                {
                    "template_name": "CMul",
                    "parameters": [str(PRIME - 1)],
                    "definition_count": 2,
                    "signal_arities": [
                        {"signal_arity": 2, "application_count": 1},
                        {"signal_arity": 3, "application_count": 2},
                    ],
                },
                {
                    "template_name": "OtherTemplate",
                    "parameters": [],
                    "definition_count": 1,
                    "signal_arities": [],
                },
            ],
            "unrecognized_poseidon2_templates": ["OtherTemplate"],
        })

    def test_plain_r1cs(self):
        required = [(1, HEADER), (2, CONSTRAINTS)]
        for sections in (required, required + [(3, LABELS)]):
            report = census(io.BytesIO(artifact(sections)))
            self.assertEqual(report["custom_gate_definition_count"], 0)
            self.assertEqual(report["custom_gate_application_count"], 0)
            self.assertEqual(report["custom_gate_histogram"], [])

    def test_linear_combination_terms_do_not_count_constants_or_zeros_as_variables(self):
        constraints = (
            struct.pack("<I", 3)
            + struct.pack("<IQ", 0, 7)
            + struct.pack("<IQ", 3, 0)
            + struct.pack("<IQ", 4, 9)
            + struct.pack("<5I", 0, 0, 0, 0, 0)
        )
        report = census(io.BytesIO(fixture(constraints=constraints)))
        self.assertEqual(report["ordinary_linear_combinations"]["A"], {
            "stored_terms": 3, "nonconstant_nonzero_terms": 1,
            "max_stored_terms": 3,
        })
        for name in ("B", "C"):
            self.assertEqual(report["ordinary_linear_combinations"][name]["stored_terms"], 0)

    def test_every_truncation(self):
        data = fixture()
        for length in range(len(data)):
            with self.subTest(length=length), self.assertRaises(CensusError):
                census(io.BytesIO(data[:length]))

    def test_unsupported_or_malformed_structure(self):
        for data in (
            artifact([(1, HEADER), (2, CONSTRAINTS), (3, LABELS)], version=2),
            artifact([(1, HEADER), (2, CONSTRAINTS), (4, LABELS)]),
            artifact([(1, HEADER), (1, HEADER), (3, LABELS)]),
            fixture() + b"\0",
            fixture(header=struct.pack("<I", 32) + HEADER[4:]),
            fixture(header=HEADER + b"\0"),
            fixture(labels=LABELS[:-1]),
            fixture(labels=LABELS + b"\0"),
            fixture(constraints=struct.pack("<I", 2**32 - 1) + CONSTRAINTS[4:]),
            fixture(definitions=struct.pack("<I", 5) + DEFINITIONS[4:]),
            fixture(definitions=struct.pack("<I", 1) + b"UnterminatedName"),
            fixture(definitions=struct.pack("<I", 1) + b"X\0" + b"\xff" * 4),
            fixture(applications=struct.pack("<I", 5) + APPLICATIONS[4:]),
            fixture(applications=APPLICATIONS[:-1]),
            fixture(applications=APPLICATIONS + b"\0"),
        ):
            with self.subTest(data=data), self.assertRaises(CensusError):
                census(io.BytesIO(data))

    def test_invalid_references_and_values(self):
        for data, message in (
            (fixture(constraints=struct.pack("<II", 1, 6) + CONSTRAINTS[8:]),
             "constraint wire"),
            (fixture(constraints=CONSTRAINTS[:8] + struct.pack("<Q", PRIME) + CONSTRAINTS[16:]),
             "coefficient"),
            (fixture(labels=LABELS[:-8] + struct.pack("<Q", 9)), "wire-to-label"),
            (fixture(definitions=DEFINITIONS.replace(
                struct.pack("<Q", PRIME - 1), struct.pack("<Q", PRIME)
            )), "parameter"),
            (fixture(applications=struct.pack("<II", 4, 4) + APPLICATIONS[8:]),
             "undefined gate"),
            (fixture(applications=APPLICATIONS[:-8] + struct.pack("<Q", 6)),
             "custom gate wire"),
        ):
            with self.subTest(message=message), self.assertRaisesRegex(CensusError, message):
                census(io.BytesIO(data))


if __name__ == "__main__":
    unittest.main()
