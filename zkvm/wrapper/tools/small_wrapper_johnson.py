"""Full public-second wrapper screen using Johnson bounds on every RS code.

No capacity hypothesis, proofs, benchmarks, or edits to frozen profiles.
The finite agreement/query screen is not a global optimization certificate.
"""
import itertools
import json
import math
from pathlib import Path

from compare_native_zk_masks import frontier, occupied
from scalar_fold_accounting import affine_error
from small_wrapper_wire_bound import maximum_frontier

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results/small-wrapper-johnson"
P = 2**64 - 2**32 + 1
FIELD = P * P
BUDGET = 2**100
GRINDING = 30
TICKET_FACTOR = (2**-GRINDING + BUDGET/(4*2**128))/(1-BUDGET/2**128)
MAIN_HEIGHTS = (23, 22, 21, 20)
MAIN_MESSAGES = (2**20, 2**16, 2**12, 2**8)
FIXED_ERROR = 424/FIELD + 1.5*BUDGET/2**256 + 2**-126
MCA_MULTIPLICITIES = (47, 15, 15, 16)
TARGETS = (102.0, 104.78071665709514)


def joint_list(d, n, a):
    """Alphabet-independent common-row Johnson list; no width factor."""
    rho = d/n
    if not math.sqrt(rho) < a < 1:
        raise ValueError("agreement must be strictly above Johnson")
    return (a-rho)/(a*a-rho)


def agreements(degrees, n):
    """Finite grid containing relevant scalar-MCA multiplicity boundaries."""
    root = math.sqrt(max(degrees)/n)
    values = set()
    for d in set(degrees):
        r = math.sqrt((d-1)/n)
        for m in range(3, 65):
            a = r*(1+1/m)*(1+1e-12)
            if root < a < .95:
                values.add(a)
    values.update(root*f for f in (1.01,1.025,1.05,1.1,1.2,1.3,1.4,1.5,1.75,2,3)
                  if root*f < .95)
    return sorted(values)


def main_profile(stage, q, height):
    d, n = MAIN_MESSAGES[stage]+q+2, 1 << height
    choices = []
    for a in agreements([d], n):
        beta = affine_error("johnson", d, n, a, FIELD)
        raw = MCA_MULTIPLICITIES[stage]*beta + a**q
        choices.append(dict(queries=q, height=height, rows=n, strict_degree=d,
                            agreement=a, list=joint_list(d,n,a), scalar_mca=beta,
                            dominant_raw=raw))
    return min(choices, key=lambda c:c["dominant_raw"])


def wire(qs, qm, heights=MAIN_HEIGHTS, mask_height=16, compressed=False):
    """Complete compact submission, including all existing physical slots."""
    if len(qs) != 4 or min(*qs,qm) < 1:
        raise ValueError("four positive main query counts and one mask count")
    dynamic = [q+4 for q in qs[:3]]
    seeds = qm+2
    mask_degrees = [69+seeds] + [m+seeds for m in dynamic]
    widths = [4,1,1,1]
    mask_reveal = 16*(max(mask_degrees) if compressed else
                      sum(w*d for w,d in zip(widths,mask_degrees)))
    payload = dict(sumcheck_roots=160, sumcheck_auxiliaries=80,
                   sumcheck_wires=768, prefix_nonces=168,
                   switch_roots=192, ood_answers=96,
                   switch_query_nonces=24, constraint_nonces=24,
                   fresh_main_root=32, fresh_mask_roots=0, base_claim=16,
                   main_reveal=256*16, main_seed_reveal=(qs[3]+2)*16,
                   mask_reveals=mask_reveal, final_query_nonce=8, gamma_nonce=8)
    compression = 128 if compressed else 0
    # Six new F elements, three nonces, and two u32 vector counts.
    trees = []
    shapes = [("initial_source",heights[0],qs[0],384),
              ("destination_1",heights[1],qs[1],256),
              ("destination_2",heights[2],qs[2],256),
              ("terminal_source",heights[3],qs[3],256),
              ("terminal_fresh_main",heights[3],qs[3],0)]
    shapes += [("paired_mask_"+str(i),mask_height,qm,16*w*(2 if compressed else 1))
               for i,w in enumerate(widths)]
    for name,h,q,value in shapes:
        trees.append(dict(role=name,height=h,queries=q,value_bytes=value,
                          maximum_siblings=maximum_frontier(h,q),
                          expected_bytes=32*frontier(1<<h,q)+value*occupied(1<<h,q),
                          maximum_bytes=32*maximum_frontier(h,q)+value*q))
    fixed = sum(payload.values()) + 331 + 10200 + 269 + compression
    return dict(main_queries=list(qs),mask_queries=qm,main_heights=list(heights),
                public_second_sumcheck=True,private_mask_pool_elements=211,
                future_sumcheck_mask_elements=64,main_message_elements=2**24,arity=16,
                mask_height=mask_height,main_seeds=[q+2 for q in qs],
                dynamic_mask_messages=dynamic,mask_seeds=seeds,
                mask_degrees=mask_degrees,static_mask_coordinates=276,
                pcs_payload=payload,pcs_payload_bytes=sum(payload.values()),
                pcs_framing_bytes=331,outer_bytes=10200,envelope_bytes=269,
                compression_overhead=compression,compressed_terminal=compressed,
                trees=trees,fixed_complete_bytes=fixed,
                maximum_complete_submission=fixed+sum(t["maximum_bytes"] for t in trees),
                expected_complete_submission=fixed+sum(t["expected_bytes"] for t in trees),
                ticket_slots=60 if compressed else 57)


def mask_profile(qs, qm, a, height=16, compressed=False):
    ds = [69+qm+2] + [q+4+qm+2 for q in qs[:3]]
    n = 1 << height
    m = joint_list(max(ds),n,a)
    scalar = affine_error("johnson",max(ds),n,a,FIELD)
    beta = (7*scalar if compressed else
            sum(w*affine_error("johnson",d,n,a,FIELD) for w,d in zip([4,1,1,1],ds)))
    raw = beta + a**qm
    if compressed:
        raw += 7*scalar+6*m/FIELD
    return dict(agreement=a,joint_list=m,scalar_mca=scalar,
                gamma_mca=beta,dominant_raw=raw,strict_degrees=ds)


def ledger(main, mask, compressed=False):
    """Every event from the repaired public-second wrapper; no capacity calls."""
    out = []
    def add(name,error,ticket=True):
        out.append(dict(name=name,raw_error=error,raw_bits=-math.log2(error),ticket=ticket))
    lists = [s["list"] for s in main]
    betas = [s["scalar_mca"] for s in main]
    m = mask["joint_list"]
    add("outer_identity_block",27*lists[0]/FIELD)
    add("outer_first_epsilon",lists[0]*m/FIELD)
    for j in range(26): add(f"outer_first_round_{j}",7*lists[0]*m/FIELD)
    add("outer_public_group_batch",2/FIELD,False)
    add("outer_second_epsilon",1/FIELD,False)
    for j in range(28): add(f"outer_second_round_{j}",15/FIELD,False)
    add("private_claim_batch",lists[0]*m/FIELD+32*betas[0])
    for s in range(4):
        add(f"epsilon_{s}",lists[s]*m/FIELD)
        for j in range(4):
            v = 16 >> j
            add(f"fold_{s}_{j}",v/2*betas[s]+3*lists[s]*m/FIELD)
        add(f"main_queries_{s}",main[s]["agreement"]**main[s]["queries"])
        if s:
            # Conservative inherited concatenated degree. This includes more
            # than the destination message, old folded seeds and two OOD pads.
            od = 16*main[s]["strict_degree"]+main[s-1]["queries"]+4
            forbidden = 17*main[s-1]["rows"]+16*main[s]["rows"]
            add(f"ood_tuple_{s}",.5*(lists[s]*m)**2*
                (od/(FIELD-forbidden-2))**2,False)
            add(f"constraint_batch_{s}",(main[s-1]["queries"]+2)*lists[s]*m/FIELD)
    add("base_gamma",betas[-1]+mask["gamma_mca"]+lists[-1]*m/FIELD)
    if compressed:
        for j in range(3):
            add(f"terminal_mask_fold_{j}",(1<<(2-j))*mask["scalar_mca"]+2*m/FIELD)
    add("mask_queries",mask["agreement"]**mask["queries"])
    add("aes_key_collision",1.5*BUDGET/2**256,False)
    add("indexed_hash_privacy",1/FIELD,False)
    add("binding_reserve",2**-126,False)
    return out


def evaluate(main, qm, am, mask_height=16, compressed=False, details=True):
    qs = [s["queries"] for s in main]
    mask = mask_profile(qs,qm,am,mask_height,compressed)
    mask["queries"] = qm
    events = ledger(main,mask,compressed)
    coefficient = sum(e["raw_error"]*(TICKET_FACTOR if e["ticket"] else 1) for e in events)
    result = dict(main=main,mask=mask,uniform_ticket_bits=GRINDING,
                  event_union_coefficient_bits=-math.log2(coefficient),
                  normalized_coefficient=coefficient)
    if details:
        result.update(wire(qs,qm,[s["height"] for s in main],mask_height,compressed))
        result["events"] = events
    return result


def fast_maximum(qs,qm,heights,mask_height,compressed):
    total = 21336 + 224*qm + 128*maximum_frontier(mask_height,qm)
    for i,(q,h) in enumerate(zip(qs,heights)):
        total += ([400,272,272,272][i]*q + (64 if i==3 else 32)*maximum_frontier(h,q))
    if compressed:
        ds = [71+qm]+[q+qm+6 for q in qs[:3]]
        total += 16*(max(ds)-sum(w*d for w,d in zip([4,1,1,1],ds)))+128+112*qm
    return total


def search(target,shift=0,compressed=False,query_span=13,mask_height=16):
    """Finite query screen, pruning only with nonnegative error/cost terms.

    Main agreements minimize their dominant MCA/query terms. Full events are
    checked before accepting. This restriction is why no optimality is claimed.
    """
    heights = tuple(h+shift for h in MAIN_HEIGHTS)
    cap = 2**-target
    profiles = []
    for s,h in enumerate(heights):
        choices = [main_profile(s,q,h) for q in range(4,121)]
        viable = [c for c in choices if TICKET_FACTOR*c["dominant_raw"]+FIXED_ERROR < cap]
        if not viable:
            return dict(target=target,main_domain_log_shift=shift,compressed_terminal=compressed,
                        feasible=False,reason=f"stage {s} alone exceeds target on the agreement/query grid")
        minimum = viable[0]["queries"]
        profiles.append([c for c in viable if c["queries"] < minimum+query_span])
    best = None
    count = 0
    # Obtain a feasible cost cap before the main search. These seeds are still
    # checked using the complete ledger; an unsuccessful seed is discarded.
    for offset in (3,6,9,12):
        initial = [ps[min(offset,len(ps)-1)] for ps in profiles]
        initial_qs = [c["queries"] for c in initial]
        for qm in (18,20,22,25,28,32):
            ds = [71+qm]+[q+qm+6 for q in initial_qs[:3]]
            for a in agreements(ds,1<<mask_height):
                candidate = evaluate(initial,qm,a,mask_height,compressed,details=False)
                if candidate["event_union_coefficient_bits"] >= target:
                    size = fast_maximum(initial_qs,qm,heights,mask_height,compressed)
                    if best is None or size < best["maximum_complete_submission"]:
                        best = evaluate(initial,qm,a,mask_height,compressed)
    for qm in range(12,33):
      for c0,c1,c2 in itertools.product(*profiles[:3]):
        prefix = [c0,c1,c2]
        partial = sum(c["dominant_raw"] for c in prefix)
        qs = [c["queries"] for c in prefix]
        candidates3 = [c for c in profiles[3]
                       if TICKET_FACTOR*(partial+c["dominant_raw"])+FIXED_ERROR < cap]
        if not candidates3:
            continue
        q3min = candidates3[0]["queries"]
        if best and fast_maximum(qs+[q3min],qm,heights,mask_height,compressed) >= best["maximum_complete_submission"]:
            continue
        ds = [71+qm]+[q+qm+6 for q in qs]
        # Every admissible agreement exceeds sqrt(max_degree/n). This query
        # floor rules out low mask-query counts before evaluating MCA grids.
        mask_query_floor = (max(ds)/(1<<mask_height))**(qm/2)
        if TICKET_FACTOR*(partial+candidates3[-1]["dominant_raw"]+mask_query_floor)+FIXED_ERROR >= cap:
            continue
        mask_choices = [mask_profile(qs+[q3min],qm,a,mask_height,compressed)
                        for a in agreements(ds,1<<mask_height)]
        mask = min(mask_choices,key=lambda c:c["dominant_raw"])
        count += len(mask_choices)
        for c3 in candidates3:
            if TICKET_FACTOR*(partial+c3["dominant_raw"]+mask["dominant_raw"])+FIXED_ERROR >= cap:
                continue
            if best and fast_maximum(qs+[c3["queries"]],qm,heights,mask_height,compressed) >= best["maximum_complete_submission"]:
                break
            candidate = evaluate(prefix+[c3],qm,mask["agreement"],mask_height,compressed)
            if candidate["event_union_coefficient_bits"] >= target:
                best = candidate
                break
    if best is None:
        return dict(target=target,main_domain_log_shift=shift,compressed_terminal=compressed,
                    feasible=False,reason="no feasible profile in the finite query/agreement screen",
                    agreement_evaluations=count)
    return dict(target=target,main_domain_log_shift=shift,
                main_domain_storage_multiplier=2.0**shift,feasible=True,
                query_span=query_span,agreement_evaluations=count,**best)


def run():
    OUT.mkdir(parents=True,exist_ok=True)
    results = []
    for shift,compressed in [(0,False),(0,True),(1,False),(1,True)]:
        for target in TARGETS:
            result = search(target,shift,compressed)
            results.append(result)
            display = {k:result[k] for k in ["target","main_domain_log_shift","feasible"]}
            for k in ["compressed_terminal","main_queries","mask_queries","event_union_coefficient_bits",
                      "maximum_complete_submission","expected_complete_submission","reason"]:
                if k in result: display[k] = result[k]
            print(json.dumps(display),flush=True)
            (OUT/"johnson.json").write_text(json.dumps(dict(
                status="Johnson_model_only_no_implementation_qualification",query_budget=BUDGET,
                uniform_ticket_bits=GRINDING,results=results),indent=2)+"\n")


if __name__ == "__main__":
    run()
