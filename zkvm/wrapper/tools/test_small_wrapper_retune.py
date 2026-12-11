"""Cross-check complete event sums and the terminal lane-reduction algebra."""
import json
import math
import unittest
from small_wrapper_retune import geometry,evaluate,TICKET_FACTOR,ROOT


class Retuning(unittest.TestCase):
    def test_frozen_baseline_reproduced_without_mutation(self):
        frozen=json.loads((ROOT/'results/small-wrapper-masks/ledger.json').read_text())
        c=evaluate(geometry(659,4,16,20),1/16,True)
        self.assertAlmostEqual(c['event_union_coefficient_bits'],frozen['event_union_coefficient_bits'])
        self.assertEqual(c['maximum_complete_submission'],118760)
        self.assertAlmostEqual(c['expected_complete_submission'],115136.58611659176)

    def test_aggregate_screen_equals_full_event_ledger(self):
        for private in [659,211]:
            for compressed in [False,True]:
                for width in [1,2,4,8,16]:
                    c=evaluate(geometry(private,width,18,20,compressed,public_second=private==211),.1,True)
                    total=sum(e['raw_error']*(TICKET_FACTOR if e['ticket'] else 1)
                              for e in c['events'])
                    self.assertAlmostEqual(c['event_union_coefficient_bits'],-math.log2(total))
                    names={e['name']:e for e in c['events']}
                    self.assertIn('outer_second_epsilon',names)

    def test_transparent_lane_sumcheck_preserves_arbitrary_covectors(self):
        # Static and dynamic messages have different lengths. Pad only the
        # coefficient representation; covectors ignore encoding coordinates.
        p=101
        z=[[3,5,7,11],[13,17,19,0],[23,29,0,0],[0,0,0,0]]
        w=[[2,3,0,0],[5,0,0,0],[7,11,0,0],[0,0,0,0]]
        dot=lambda a,b:sum(x*y for ar,br in zip(a,b) for x,y in zip(ar,br))%p
        claim=dot(z,w)
        for r in [13,41]:
            c0=c1=c2=0
            for i in range(0,len(z),2):
                for a,b,l,m in zip(z[i],z[i+1],w[i],w[i+1]):
                    dz,dw=(b-a)%p,(m-l)%p
                    c0=(c0+a*l)%p
                    c1=(c1+a*dw+dz*l)%p
                    c2=(c2+dz*dw)%p
            self.assertEqual((2*c0+c1+c2)%p,claim)
            # Linear coefficient can be reconstructed from the running claim.
            self.assertEqual((claim-2*c0-c2)%p,c1)
            claim=(c0+r*c1+r*r*c2)%p
            z=[[(a+r*(b-a))%p for a,b in zip(z[i],z[i+1])] for i in range(0,len(z),2)]
            w=[[(a+r*(b-a))%p for a,b in zip(w[i],w[i+1])] for i in range(0,len(w),2)]
            self.assertEqual(claim,dot(z,w))

    def test_compression_cost_keeps_fresh_values_and_extra_nonces(self):
        a=evaluate(geometry(211,4,16,18,public_second=True),.046150817060609355)
        b=evaluate(geometry(211,4,16,18,True,public_second=True),.046150817060609355)
        self.assertEqual(a['maximum_complete_submission'],108584)
        self.assertEqual(b['mask_reveal_bytes'],89*16)
        self.assertEqual(b['compression_wire_overhead'],6*16+3*8+8)
        self.assertEqual(b['maximum_mask_authentication']-a['maximum_mask_authentication'],7*18*16)
        self.assertEqual(b['maximum_complete_submission'],104520)

    def test_canonical_mask_constants_have_explicit_public_second_flag(self):
        a=evaluate(geometry(186,4,16,18,True,public_second=True,future_masks=52),3/64,True)
        b=evaluate(geometry(186,4,16,18,True,public_second=False,future_masks=52),3/64,True)
        self.assertEqual(a['static_message_rows'],60)
        self.assertEqual(a['strict_degrees'][0],80)
        self.assertEqual(a['maximum_complete_submission'],104376)
        self.assertGreater(a['event_union_coefficient_bits'],b['event_union_coefficient_bits'])


if __name__=='__main__': unittest.main()
