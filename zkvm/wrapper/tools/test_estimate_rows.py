import copy
import unittest

from estimate_rows import estimate


def fixture():
    return {
        "header": {"field_bytes": 8, "field_modulus": "18446744069414584321",
                   "ordinary_constraint_count": 0, "wire_count": 100},
        "ordinary_linear_combinations": {
            key: {"nonconstant_nonzero_terms": 0} for key in ("A", "B", "C")
        },
        "custom_gate_application_count": 2,
        "custom_gate_histogram": [
            {"template_name": "FFT4", "parameters": ["1", "16777216", "1", kind],
             "signal_arities": [{"application_count": 1, "signal_arity": 24}]}
            for kind in ("2", "4")
        ],
    }


class EstimateRowsTest(unittest.TestCase):
    def test_serialized_fft_parameter_order_and_domain_boundary(self):
        report = estimate(fixture(), 16)
        self.assertEqual(report["total_row_budget"], 64)
        self.assertEqual(report["arithmetic_domain_rows"], 64)
        self.assertEqual(estimate(fixture(), 17)["arithmetic_domain_rows"], 128)
        self.assertEqual(report["memory_components_not_peak"]["raw_circom_wires_bytes"], 800)
        self.assertFalse(report["compiled_relation"])
        self.assertFalse(report["encoding_domains_checked"])

    def test_rejects_unsupported_shapes_and_inconsistent_census(self):
        original = fixture()
        for mutation in ("template", "arity", "parameters", "count"):
            census = copy.deepcopy(original)
            gate = census["custom_gate_histogram"][0]
            if mutation == "template":
                gate["template_name"] = "Unknown"
            elif mutation == "arity":
                gate["signal_arities"][0]["signal_arity"] = 23
            elif mutation == "parameters":
                gate["parameters"] = ["2", "1", "1", "16777216"]
            else:
                census["custom_gate_application_count"] = 3
            with self.assertRaises(ValueError):
                estimate(census, 0)
        with self.assertRaises(ValueError):
            estimate(original, -1)

    def test_empty_arithmetic_domain(self):
        census = fixture()
        census["custom_gate_histogram"] = []
        census["custom_gate_application_count"] = 0
        self.assertEqual(estimate(census, 0)["arithmetic_domain_rows"], 1)


if __name__ == "__main__":
    unittest.main()
