"""Local mask retuning; frozen indexed-v2 parameters and ledger are untouched."""
import json
import math
from pathlib import Path
from compare_native_zk_masks import frontier, occupied
from scalar_fold_accounting import affine_error
from small_wrapper_wire_bound import maximum_frontier, model as wire_model

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'results/small-wrapper-retune'
P=2**64-2**32+1
FIELD=P*P
BUDGET=2**100
G=30
N=[2**23,2**22,2**21,2**20]
D=[2**20+29,2**16+15,2**12+11,2**8+10]
A=[D[0]/N[0]+.01,.016,.0021,.0006]
QUERIES=[27,13,9,8]
LISTS=[16*n/(a-d/n) for n,d,a in zip(N,D,A)]
BETA=[affine_error('capacity',d,n,a,FIELD) for n,d,a in zip(N,D,A)]
SOURCE_LIST=4*LISTS[0]
BASE_LIST=2*N[-1]/(A[-1]-D[-1]/N[-1])
TICKET_FACTOR=(2**-G+BUDGET/(4*2**128))/(1-BUDGET/2**128)
TICKET_CONSTANT=27*SOURCE_LIST/FIELD+32*BETA[0]+15*sum(BETA)+BETA[-1]
TICKET_CONSTANT+=sum(a**q for a,q in zip(A,QUERIES))
TICKET_LINEAR=(184*SOURCE_LIST+6.625*sum(LISTS)+BASE_LIST)/FIELD
TICKET_LINEAR+=sum((QUERIES[s-1]+2)*LISTS[s]/FIELD for s in range(1,4))
OOD_QUADRATIC=sum(.5*LISTS[s]**2*((16*D[s]+[0,31,17,13][s])/(FIELD-16*N[s]-2))**2
                  for s in range(1,4))
FIXED=2/FIELD+1.5*BUDGET/2**256+1/FIELD+2**-126
BASE_WIRE=wire_model()
OLD_MASK_REVEAL=BASE_WIRE['pcs_fixed_payload']['mask_reveals']
OLD_MASK_EXPECTED=sum(t['expected_bytes'] for t in BASE_WIRE['trees'] if 'mask' in t['role'])
OLD_MASK_MAXIMUM=sum(t['maximum_bytes'] for t in BASE_WIRE['trees'] if 'mask' in t['role'])
OTHER_EXPECTED=BASE_WIRE['expected_complete_submission_bytes']-OLD_MASK_REVEAL-OLD_MASK_EXPECTED
OTHER_MAXIMUM=BASE_WIRE['maximum_complete_submission_bytes']-OLD_MASK_REVEAL-OLD_MASK_MAXIMUM


def geometry(private, width, height, queries, compressed=False, *, public_second=False, future_masks=64):
    if width<1 or width & (width-1):
        raise ValueError('static packing width must be a positive power of two')
    stage_start=math.ceil(private/width)*width
    rows=math.ceil((stage_start+future_masks)/width)
    groups=[(rows,width),(31,1),(17,1),(13,1)]
    seeds=queries+2
    degrees=[m+seeds for m,w in groups]
    n=1<<height
    if max(degrees)>=n:
        return None
    lanes=width+3
    rounds=(lanes-1).bit_length() if compressed else 0
    reveal=max(degrees)*16 if compressed else sum(w*d for (_,w),d in zip(groups,degrees))*16
    # Transparent lane sumcheck:2 field coefficients and one nonce per round.
    # Two extra fixed-width vector counts; old empty slots stay serialized.
    compression_wires=rounds*(2*16+8)+(8 if compressed else 0)
    transmitted_lanes=2*lanes if compressed else lanes
    expected_auth=4*32*frontier(n,queries)+transmitted_lanes*16*occupied(n,queries)
    maximum_auth=4*32*maximum_frontier(height,queries)+transmitted_lanes*16*queries
    return dict(private_elements=private,public_second_sumcheck=public_second,
                future_mask_elements=future_masks,static_width=width,mask_log_rows=height,
                mask_queries=queries,seeds_per_lane=seeds,static_message_rows=rows,
                static_message_elements=rows*width,strict_degrees=degrees,
                mask_reveal_bytes=reveal,expected_mask_authentication=expected_auth,
                maximum_mask_authentication=maximum_auth,
                compressed_terminal=compressed,terminal_lane_rounds=rounds,
                compression_wire_overhead=compression_wires,
                expected_complete_submission=OTHER_EXPECTED+reveal+expected_auth+compression_wires,
                maximum_complete_submission=OTHER_MAXIMUM+reveal+maximum_auth+compression_wires,
                indexed_leaf_bytes=2*width*16,
                current_static_layout_supported=width>=4 and future_masks==64,
                current_indexed_leaf_supported=2*width*16<=960)


def evaluate(g,a,details=False):
    if g is None:
        return None
    n=1<<g['mask_log_rows']
    rho=max(g['strict_degrees'])/n
    if not math.sqrt(rho)<a<1:
        return None
    mask_list=(a-rho)/(a*a-rho)
    widths=[g['static_width'],1,1,1]
    scalar_beta=affine_error('johnson',max(g['strict_degrees']),n,a,FIELD)
    mask_beta=(sum(widths)*scalar_beta if g['compressed_terminal'] else
               sum(w*affine_error('johnson',d,n,a,FIELD)
                   for d,w in zip(g['strict_degrees'],widths)))
    public_second=g['public_second_sumcheck']
    # The first public-second implementation keeps epsilon with zero masks.
    # Its zero event costs1/Q; both its epsilon and scalar errors lose M.
    second=(421 if public_second else 421*mask_list)/FIELD
    raw_ticket=TICKET_CONSTANT+TICKET_LINEAR*mask_list+mask_beta+a**g['mask_queries']
    if g['compressed_terminal']:
        k=g['terminal_lane_rounds']
        raw_ticket+=((1<<k)-1)*scalar_beta+2*k*mask_list/FIELD
    coefficient=FIXED+second+OOD_QUADRATIC*mask_list**2+TICKET_FACTOR*raw_ticket
    result={**g,'mask_agreement':a,'joint_mask_list':mask_list,
            'mask_affine_union_raw_bits':-math.log2(mask_beta),
            'mask_query_raw_bits':-g['mask_queries']*math.log2(a),
            'uniform_ticket_bits':G,'event_union_coefficient_bits':-math.log2(coefficient),
            'public_second_sumcheck':public_second,
            'maximum_kib':g['maximum_complete_submission']/1024}
    if details:
        result['events']=events(g,a,mask_list,mask_beta)
        result['optimized_target102']=optimized(result['events'],102)
    return result


def events(g,a,m,beta):
    out=[]
    def add(name,error,ticket=True):
        out.append(dict(name=name,raw_error=error,raw_bits=-math.log2(error),ticket=ticket))
    add('outer_identity_block',27*SOURCE_LIST/FIELD)
    add('outer_first_epsilon',SOURCE_LIST*m/FIELD)
    for j in range(26): add(f'outer_first_round_{j}',7*SOURCE_LIST*m/FIELD)
    add('outer_public_group_batch',2/FIELD,False)
    add('outer_second_epsilon',(1 if g['public_second_sumcheck'] else m)/FIELD,False)
    for j in range(28): add(f'outer_second_round_{j}',15*(1 if g['public_second_sumcheck'] else m)/FIELD,False)
    add('private_claim_batch',SOURCE_LIST*m/FIELD+32*BETA[0])
    for s in range(4):
        add(f'epsilon_{s}',LISTS[s]*m/FIELD)
        for j in range(4):
            v=16>>j
            add(f'fold_{s}_{j}',v/2*BETA[s]+3*v/16*LISTS[s]*m/FIELD)
        add(f'main_queries_{s}',A[s]**QUERIES[s])
        if s:
            od=16*D[s]+[0,31,17,13][s]
            add(f'ood_tuple_{s}',.5*(LISTS[s]*m)**2*(od/(FIELD-16*N[s]-2))**2,False)
            add(f'constraint_batch_{s}',(QUERIES[s-1]+2)*LISTS[s]*m/FIELD)
    add('base_gamma',BETA[-1]+beta+BASE_LIST*m/FIELD)
    if g['compressed_terminal']:
        k=g['terminal_lane_rounds']
        scalar=affine_error('johnson',max(g['strict_degrees']),1<<g['mask_log_rows'],a,FIELD)
        for j in range(k):
            add(f'terminal_mask_fold_{j}',(1<<(k-j-1))*scalar+2*m/FIELD)
    add('mask_queries',a**g['mask_queries'])
    add('aes_key_collision',1.5*BUDGET/2**256,False)
    add('indexed_hash_privacy',1/FIELD,False)
    add('binding_reserve',2**-126,False)
    return out


def optimized(rows,target):
    groups={}
    fixed=sum(e['raw_error'] for e in rows if not e['ticket'])
    denominator=1-BUDGET/2**128
    for e in rows:
        if e['ticket']:
            key='main_queries_3' if e['name']=='mask_queries' else e['name']
            groups[key]=groups.get(key,0)+e['raw_error']
    fixed+=sum(groups.values())*BUDGET/(4*2**128)/denominator
    remaining=2**-target-fixed
    if remaining<=0: return None
    rs=sum(math.sqrt(v/denominator) for v in groups.values())
    bits={k:max(1,math.ceil(math.log2(math.sqrt(v/denominator)*rs/remaining))) for k,v in groups.items()}
    coef=fixed+sum(v*2**-bits[k]/denominator for k,v in groups.items())
    return dict(achieved_bits=-math.log2(coef),expected_ticket_trials=sum(2**v for v in bits.values()),
                difficulties=bits,nonce_count=len(bits))


def run():
    candidates=[]
    for private,public_second,future in [(659,False,64),(211,True,64),(186,True,52)]:
      for compressed in [False,True]:
        for width in [1,2,4,8,16,32]:
            for height in range(12,23):
                for queries in range(8,41):
                    g=geometry(private,width,height,queries,compressed,public_second=public_second,future_masks=future)
                    if g is None: continue
                    root=math.sqrt(max(g['strict_degrees'])/(1<<height))
                    # Search positive Johnson slack, including boundaries of
                    # the integer m in the affine-MCA formula. This is a finite
                    # screen, not a global optimization certificate.
                    agreements={root*(1+x) for x in [.01,.025,.05,.075,.1,.125,.15,.2,.25,.3,.4,.5,.6,.8,1,1.25,1.5,2,3]}
                    agreements.update(2**(-k/16) for k in range(16,161))
                    values=[evaluate(g,a) for a in agreements if root<a<.8]
                    values=[v for v in values if v is not None]
                    if values: candidates.append(max(values,key=lambda v:v['event_union_coefficient_bits']))
    baseline=evaluate(geometry(659,4,16,20),1/16,True)
    selected={}
    for private,public_second,future in [(659,False,64),(211,True,64),(186,True,52)]:
      for compressed in [False,True]:
        for target in [102,104,baseline['event_union_coefficient_bits']-1e-9]:
            viable=[c for c in candidates if c['private_elements']==private
                    and c['compressed_terminal']==compressed
                    and c['current_indexed_leaf_supported'] and c['event_union_coefficient_bits']>=target]
            if viable:
                best=min(viable,key=lambda v:(v['maximum_complete_submission'],-v['event_union_coefficient_bits']))
                key=f'private{private}_compressed{compressed}_target{target:.4f}'
                selected[key]=evaluate(geometry(private,best['static_width'],best['mask_log_rows'],best['mask_queries'],compressed,public_second=public_second,future_masks=future),best['mask_agreement'],True)
    result=dict(status='conditional_retuning_no_implementation_or_certification',
                frozen_v2_unchanged=True,query_budget=BUDGET,baseline=baseline,
                public_second_same_geometry=evaluate(geometry(211,4,16,20,public_second=True),1/16,True),
                recommended=evaluate(geometry(211,4,16,18,True,public_second=True),3/64,True),
                canonical_mask_constants_same_geometry=evaluate(geometry(186,4,16,18,True,public_second=True,future_masks=52),3/64,True),
                candidates_screened=len(candidates),selected=selected)
    OUT.mkdir(parents=True,exist_ok=True)
    (OUT/'retune.json').write_text(json.dumps(result,indent=2)+'\n')
    for name,c in [('baseline',baseline),('public_second_same_geometry',result['public_second_same_geometry'])]+list(selected.items()):
        print(json.dumps(dict(name=name,**{k:c[k] for k in ['private_elements','static_width','mask_log_rows','mask_queries','mask_agreement','joint_mask_list','mask_affine_union_raw_bits','event_union_coefficient_bits','expected_complete_submission','maximum_complete_submission','maximum_kib']})))


if __name__=='__main__': run()
