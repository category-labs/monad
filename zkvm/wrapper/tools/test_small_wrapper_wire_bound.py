"""Exhaustive small-tree verification of the deterministic wire-size bound."""
import itertools
import unittest
from small_wrapper_wire_bound import actual_frontier, maximum_frontier, model


class WireBound(unittest.TestCase):
    def test_binary_frontier_maximum_on_every_small_subset(self):
        for h in range(1,5):
            for q in range(1,1+(1<<h)):
                actual=max(actual_frontier(h,s) for s in itertools.combinations(range(1<<h),q))
                self.assertEqual(actual,maximum_frontier(h,q))

    def test_duplicate_queries_cannot_exceed_the_bound(self):
        # Authentication frontier alone need not be monotone when nearly all
        # leaves are opened. The target uses sparse queries; each saved
        # payload also pays for any changed frontier. Check its domain here.
        for h in range(2,10):
            for q in range(1,min(27,(1<<h)//2)+1):
                self.assertLessEqual(maximum_frontier(h,q-1),maximum_frontier(h,q))

    def test_complete_submission_not_just_pcs(self):
        m=model()
        self.assertEqual(m['pcs_fixed_payload_bytes'],20856)
        self.assertEqual(m['pcs_framing_bits'],2642)
        self.assertEqual(m['outer_prefix_bytes'],10200)
        self.assertEqual(m['submission_envelope_bytes'],269)
        self.assertEqual(m['maximum_authentication_bytes'],87104)
        self.assertEqual(m['maximum_compact_pcs_bytes'],108291)
        self.assertEqual(m['maximum_compact_proof_bytes'],118491)
        self.assertEqual(m['maximum_complete_submission_bytes'],118760)
        self.assertEqual(m['margin_below_128kib'],12312)


if __name__ == '__main__':
    unittest.main()
