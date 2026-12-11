"""Small exhaustive checks of the combinatorial claims used by the screen."""
import itertools
import math
import unittest
import json
from pathlib import Path
from small_wrapper_masks import candidate


class Bounds(unittest.TestCase):
    def test_johnson_numerator_on_all_small_received_words(self):
        # RS_5[5,2]; pairwise agreement <=1/5. At agreement3/5 the
        # alphabet-independent bound is2.5, hence at most2 codewords.
        words=[tuple((a+b*x)%5 for x in range(5))
               for a in range(5) for b in range(5)]
        largest=0
        for received in itertools.product(range(5),repeat=5):
            size=sum(sum(x==y for x,y in zip(received,c))>=3 for c in words)
            largest=max(largest,size)
            self.assertLessEqual(size,2)
        self.assertEqual(largest,2)

    def test_separate_agreement_does_not_imply_joint_agreement(self):
        a=(0,0,1,1)
        b=(0,1,0,1)
        scalar_a=[c for c in (0,1) if sum(x==c for x in a)>=2]
        scalar_b=[c for c in (0,1) if sum(x==c for x in b)>=2]
        joint=[(c,d) for c,d in itertools.product(scalar_a,scalar_b)
               if sum(x==c and y==d for x,y in zip(a,b))>=2]
        self.assertEqual(len(scalar_a)*len(scalar_b),4)
        self.assertEqual(joint,[])

    def test_four_coin_batch_affine_zero_bound(self):
        # Claim weights (u,v,1,beta,gamma), for fixed nonzero error vectors.
        p=3
        coins=list(itertools.product(range(p),repeat=4))
        for e in itertools.product(range(p),repeat=5):
            if not any(e):
                continue
            zeros=sum((e[0]*u+e[1]*v+e[2]+e[3]*b+e[4]*g)%p==0
                      for u,v,b,g in coins)
            self.assertLessEqual(zeros,p**3)

    def test_selected_geometry_has_joint_johnson_slack(self):
        c=candidate('static_plus_dynamic',4,16,1/16)
        self.assertEqual(c['queries'],20)
        self.assertEqual(c['seeds_per_lane'],22)
        self.assertEqual(c['strict_degree'],203)
        self.assertLess(c['list_bound'],74)
        self.assertGreater(c['affine_union_raw_bits'],81)
        # Failing the radius check must fail closed.
        self.assertIsNone(candidate('static_plus_dynamic',4,12,1/16))

    def test_outer_accounting_keeps_source_selection_before_outer(self):
        path=Path(__file__).resolve().parents[1]/'results/small-wrapper-masks/ledger.json'
        ledger=json.loads(path.read_text())
        rows={e['name']:e for e in ledger['events']}
        first=rows['outer_first_epsilon']
        second=rows['outer_second_epsilon']
        # Selecting a decoded source after the outer coins costs its joint
        # width64 list. The second polynomial is public and has no such loss.
        source_list_bits=ledger['main_list_bits'][0]+2
        self.assertAlmostEqual(second['raw_bits']-first['raw_bits'],source_list_bits)
        self.assertEqual(sum(n.startswith('outer_first_round_') for n in rows),26)
        self.assertEqual(sum(n.startswith('outer_second_round_') for n in rows),28)
        self.assertEqual(ledger['main_queries'][0],27)
        self.assertEqual(ledger['byte_ledger']['indexed_instance_nonce_bytes'],32)
        self.assertEqual(ledger['nonce_count'],57)


if __name__=='__main__':
    unittest.main()
