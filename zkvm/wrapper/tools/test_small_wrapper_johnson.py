"""Independent wire and full-event checks for the all-Johnson screen."""
import math
import json
import unittest
from decimal import Decimal, ROUND_CEILING, localcontext

import small_wrapper_johnson as j


def rational_profile():
    qs = [58,28,19,15]
    aa = [25/64,5/32,1/16,3/128]
    out = []
    for s,(q,a,h) in enumerate(zip(qs,aa,j.MAIN_HEIGHTS)):
        d,n = j.MAIN_MESSAGES[s]+q+2,1<<h
        beta = j.affine_error("johnson",d,n,a,j.FIELD)
        out.append(dict(queries=q,height=h,rows=n,strict_degree=d,agreement=a,
                        list=j.joint_list(d,n,a),scalar_mca=beta,
                        dominant_raw=j.MCA_MULTIPLICITIES[s]*beta+a**q))
    return out


class FullJohnson(unittest.TestCase):
    def test_wire_matches_independent_closed_form_with_seed_feedback(self):
        for qs in [(27,13,9,8),(58,28,19,15),(61,31,23,17)]:
            for qm in [18,21,26]:
                for compressed in [False,True]:
                    w = j.wire(qs,qm,compressed=compressed)
                    self.assertEqual(w["maximum_complete_submission"],
                                     j.fast_maximum(qs,qm,j.MAIN_HEIGHTS,16,compressed))
                    self.assertEqual(w["main_seeds"],[q+2 for q in qs])
                    self.assertEqual(w["dynamic_mask_messages"],[q+4 for q in qs[:3]])
                    self.assertEqual(w["mask_seeds"],qm+2)
                    self.assertEqual(w["pcs_payload"]["main_seed_reveal"],16*(qs[3]+2))
        self.assertEqual(j.wire([27,13,9,8],18)["maximum_complete_submission"],108584)

    def test_rational_fallback_matches_independent_parent_accounting(self):
        c = j.evaluate(rational_profile(),18,3/64)
        self.assertEqual(c["maximum_complete_submission"],165240)
        self.assertEqual(c["pcs_payload_bytes"],14472)
        self.assertAlmostEqual(c["event_union_coefficient_bits"],103.06262920109982)

    def test_full_event_sum_matches_separate_algebra(self):
        main = rational_profile()
        for compressed in [False,True]:
            c = j.evaluate(main,20,1/16,compressed=compressed)
            m,mb = c["mask"]["joint_list"],c["mask"]["gamma_mca"]
            ls = [p["list"] for p in main]
            bs = [p["scalar_mca"] for p in main]
            ticket = 32*bs[0]+15*sum(bs)+bs[-1]+mb
            ticket += sum(p["agreement"]**p["queries"] for p in main)+(1/16)**20
            ticket += (27*ls[0]+m*(184*ls[0]+13*sum(ls)+ls[-1]+
                        sum((main[s-1]["queries"]+2)*ls[s] for s in range(1,4))))/j.FIELD
            if compressed:
                ticket += 7*c["mask"]["scalar_mca"]+6*m/j.FIELD
            fixed = j.FIXED_ERROR
            for s in range(1,4):
                od = 16*main[s]["strict_degree"]+main[s-1]["queries"]+4
                forbidden = 17*main[s-1]["rows"]+16*main[s]["rows"]
                fixed += .5*(ls[s]*m)**2*(od/(j.FIELD-forbidden-2))**2
            self.assertAlmostEqual(-math.log2(fixed+j.TICKET_FACTOR*ticket),
                                   c["event_union_coefficient_bits"])
            event_names = {e["name"] for e in c["events"] if e["ticket"]}
            event_names.remove("mask_queries")  # shared final-query ticket
            self.assertEqual(len(event_names),60 if compressed else 57)

    def test_joint_johnson_list_does_not_scale_with_fold_width(self):
        main = rational_profile()
        c = j.evaluate(main,18,3/64)
        events = {e["name"]:e for e in c["events"]}
        for s,p in enumerate(main):
            expected = 3*p["list"]*c["mask"]["joint_list"]/j.FIELD
            for r in range(4):
                value = events[f"fold_{s}_{r}"]["raw_error"]-(8>>r)*p["scalar_mca"]
                # The subtraction loses relative precision because this list
                # term is much smaller than the scalar-MCA term.
                self.assertLess(abs(value-expected),1e-14*events[f"fold_{s}_{r}"]["raw_error"])
        with self.assertRaises(ValueError):
            j.joint_list(128,1024,.3)

    def test_multiplicity_boundary_grid_has_decimal_safety_margin(self):
        # The optimizer sits just above multiplicity boundaries. Check that
        # float rounding has not crossed a boundary and understated beta.
        cases = [(1048635,2**23),(65567,2**22),(4118,2**21),(273,2**20),
                 (88,2**16),(80,2**16),(52,2**16),(43,2**16)]
        checks = [(d,n,a) for d,n in cases for a in j.agreements([d],n)]
        # Include every selected profile, including doubled domains and the
        # optional terminal-compression variants, at its serialized float.
        artifact = j.OUT/"johnson.json"
        if artifact.exists():
            for profile in json.loads(artifact.read_text())["results"]:
                if not profile["feasible"]:
                    continue
                self.assertEqual(profile["uniform_ticket_bits"],30)
                self.assertEqual(profile["ticket_slots"],60 if profile["compressed_terminal"] else 57)
                checks.extend((s["strict_degree"],s["rows"],s["agreement"])
                              for s in profile["main"])
                checks.extend((d,1<<profile["mask_height"],profile["mask"]["agreement"])
                              for d in profile["mask_degrees"])
        with localcontext() as ctx:
            ctx.prec = 80
            for d,n,a in checks:
                root = (Decimal(d-1)/n).sqrt()
                exact_a = Decimal.from_float(a)
                self.assertGreater(exact_a**2,Decimal(d)/n)
                exact = max(3,int((root/(exact_a-root))
                                  .to_integral_value(rounding=ROUND_CEILING)))
                r = math.sqrt((d-1)/n)
                actual = max(3,math.ceil(r/(a-r)))
                self.assertEqual(exact,actual)


if __name__ == "__main__":
    unittest.main()
