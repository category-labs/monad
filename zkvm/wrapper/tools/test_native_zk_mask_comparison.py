"""Independent combinatorial checks and accounting regression."""
import itertools
import json
import math
import unittest

from compare_native_zk_masks import SOURCE, compare, frontier, mask_cost


class NativeZkComparisonTests(unittest.TestCase):
    def test_expected_frontier_against_exhaustive_query_tuples(self):
        for n in (2,4,8):
            for q in (1,2,3):
                counts = []
                for queries in itertools.product(range(n),repeat=q):
                    nodes, count = set(queries), 0
                    size = n
                    while size > 1:
                        count += sum((node ^ 1) not in nodes for node in nodes)
                        nodes = {node//2 for node in nodes}
                        size //= 2
                    counts.append(count)
                self.assertAlmostEqual(frontier(n,q),sum(counts)/len(counts),places=11)

    def test_cost_reproduces_export_and_never_certifies(self):
        source = json.loads(SOURCE.read_text())
        c = next(c for c in source['capacity'] if all(c['schedule'][k] == v for k,v in
            dict(fold_arity=16,log_blowup=3,final_log_dimension=8,mask_log_blowup=12).items()))
        result = compare(c)
        self.assertEqual(result['status'],'comparison_only_no_certified_profile')
        self.assertAlmostEqual(result['current_mask_component_bytes'],49974.78659438562)
        repair = result['unique_decoding_repair_screen']
        self.assertEqual(repair['mask_queries'],82)
        self.assertGreaterEqual(repair['mask_query_union_bits'],104)
        prior = mask_cost(c['projection']['geometry']['masks'],81,12)
        error = sum(r['unique_decoding_agreement']**81 for r in prior['groups'])*2**-26
        self.assertLess(-math.log2(error),104)
        for r in repair['components']['groups']:
            # Two codewords each agreeing on this many rows would agree with
            # one another on > d-1 positions, contradicting RS distance.
            self.assertGreater(2*r['unique_decoding_agreement']-1,
                               (r['occupied_coefficients']-1)/r['codeword_length'])


if __name__ == '__main__':
    unittest.main()
