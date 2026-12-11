"""Regression and arithmetic checks for the offline scalar-fold ledger."""
import copy
import json
import unittest

from scalar_fold_accounting import OUT, ROOT, TARGET, affine_error, evaluate, list_bound, terms


class ScalarFoldAccountingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = json.loads((OUT / "backend-shapes.json").read_text())

    def test_existing_johnson_candidates_are_unchanged(self):
        prior = json.loads((ROOT / "results/canopy-johnson/backend-shapes.json").read_text())["admitted"]
        current = copy.deepcopy(self.source["johnson"])
        for row in current:
            del row["projection"]["scalar_fold_audit"]
        self.assertEqual(current, prior)

    def test_capacity_affine_and_parent_list_use_distinct_dimensions(self):
        q = 2**128
        self.assertAlmostEqual(affine_error("capacity",128,1024,0.15,q)*q,
                               128/(0.025*0.125**2), places=7)
        self.assertAlmostEqual(list_bound("capacity",128,1024,16,0.15),
                               2048/(0.125*0.025), places=7)

    def test_interleaved_coordinate_errors_count_remaining_columns(self):
        stage = dict(stage=0,arity=16,occupied_column_degree=128,column_length=1024,
                     agreement=0.15,wire_degree=3)
        rows = terms("capacity",stage,2**128)
        self.assertEqual([r["child_width"] for r in rows],[8,4,2,1])
        for a,b in zip(rows,rows[1:]):
            self.assertAlmostEqual(a["mca_error"]/b["mca_error"],2)
            self.assertAlmostEqual(a["list_sumcheck_error"]/b["list_sumcheck_error"],2)

    def test_message_only_agreement_can_be_invalid_for_occupied_code(self):
        pinned = next(r for r in self.source["capacity"] if all(r["schedule"][k]==v
            for k,v in dict(fold_arity=16,log_blowup=3,final_log_dimension=8,mask_log_blowup=12).items()))
        stage = pinned["projection"]["scalar_fold_audit"]["stages"][0]
        with self.assertRaises(ValueError):
            terms("capacity",stage,2**128)
        repaired = evaluate("capacity",pinned)
        s = repaired["stages"][0]
        self.assertAlmostEqual(s["agreement"]-s["occupied_column_degree"]/s["column_length"],s["eta"])
        self.assertEqual(repaired["extra_nonce_bytes"],96)
        self.assertEqual(repaired["proposed_fold_nonce_count"],16)
        self.assertGreaterEqual(repaired["optimistic_partial_accounted_bits"],TARGET)
        gate = repaired["native_zk_theorem_review"]
        self.assertFalse(gate["certified"])
        self.assertAlmostEqual(gate["epsilon_terms_mask_list_one"][0]["optimistic_accounted_bits"],
                               80.35434385507088)
        self.assertTrue(all(e["current_epsilon_grinding_bits"] == 0
                            for e in gate["epsilon_terms_mask_list_one"]))

    def test_each_chosen_ticket_is_minimal_for_its_budget(self):
        for model in ("capacity","johnson"):
            for candidate in self.source[model]:
                try:
                    repaired=evaluate(model,candidate)
                except ValueError:
                    continue
                p=candidate["projection"]
                self.assertFalse(repaired["native_zk_theorem_review"]["certified"])
                a=p["scalar_fold_audit"]
                other=2**-p["security"]["projected_complete_interactive_knowledge_bits"]-2**-a["legacy_proximity_bits"]
                budget=2**-TARGET-other
                for r in repaired["coordinates"]:
                    g=r["proposed_grinding_bits"]
                    self.assertLessEqual(r["raw_error"]*2**-g,budget)
                    if g:
                        self.assertGreater(r["raw_error"]*2**-(g-1),budget)

    def test_query_grinding_does_not_discount_a_late_fold(self):
        candidate=self.source["johnson"][0]
        a=candidate["projection"]["scalar_fold_audit"]
        stage=a["stages"][0]
        # Both placements have the same raw event. A first-coordinate ticket
        # changes only the first coordinate's factor, not the second's.
        rows=terms("johnson",stage,2**a["field_bits"])
        self.assertGreater(rows[1]["raw_error"], rows[0]["raw_error"]*2**-24)


if __name__ == "__main__":
    unittest.main()
