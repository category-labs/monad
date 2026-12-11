"""Cost common-row Johnson mask candidates; not a full wrapper security ledger."""
import json
import math
from pathlib import Path
from compare_native_zk_masks import frontier, occupied
from scalar_fold_accounting import affine_error
from small_wrapper_wire_bound import model as wire_model

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results/small-wrapper-masks"


def candidate(layout, width, log_n, agreement, target=104, grinding=26):
    n = 1 << log_n
    q = math.ceil((target-grinding)/-math.log2(agreement))
    if layout == "static_plus_dynamic":
        # All four independent four-round cubic masks may be sampled early.
        groups = [(math.ceil((659+64)/width),width), (31,1),(17,1),(13,1)]
    elif layout == "separate":
        groups = [(math.ceil(659/width),width),(4,4),(31,1),(4,4),
                  (17,1),(4,4),(13,1),(4,4)]
    else:
        raise ValueError(layout)
    seeds = q + 2  # Pairwise hidden-row entropy beyond queried rows.
    degree = max(d+seeds for d,w in groups)
    rho = degree/n
    if agreement**2 <= rho:
        return None
    list_bound = (agreement-rho)/(agreement**2-rho)
    # Include original and terminal fresh mask words in the vector. The
    # minimum distance and alphabet-independent Johnson bound do not depend
    # on the vector width. The scalar affine MCA union does.
    lanes = sum(w for d,w in groups)
    field = (2**64-2**32+1)**2
    # MCA is applied separately to each lane's actual code, then unioned.
    # Its bound need not be monotone in degree near the Johnson radius.
    beta = sum(w*affine_error("johnson",d+seeds,n,agreement,field) for d,w in groups)
    reveal = sum(w*(d+seeds)*16 for d,w in groups)
    values = occupied(n,q)*lanes*16
    siblings = len(groups)*frontier(n,q)*32
    return dict(layout=layout,static_width=width,log_rows=log_n,
                agreement=agreement,queries=q,seeds_per_lane=seeds,strict_degree=degree,
                list_bound=list_bound,list_bits=math.log2(list_bound),
                affine_union_raw_bits=-math.log2(beta),lanes=lanes,
                roots=len(groups),reveal_bytes=reveal,expected_values=values,
                expected_siblings=siblings,total_mask_bytes=reveal+values+siblings,
                query_raw_bits=-q*math.log2(agreement),
                query_grounded_bits=-q*math.log2(agreement)+grinding)


def run():
    old=json.loads((ROOT/'results/native-zk-mask-comparison/comparison.json').read_text())
    rest=old['current_submission_expected_bytes']-old['current_mask_component_bytes']-10368
    rows=[]
    for layout in ['static_plus_dynamic','separate']:
        for width in [1,2,4,8,16,32]:
            for log_n in range(12,24):
                for a in [.03125,.04,.05,.0625,.08,.1,.125,.16,.2,.25]:
                    c=candidate(layout,width,log_n,a)
                    if c is not None:
                        c['submission_subtotal']=rest+c['total_mask_bytes']
                        c['submission_subtotal_kib']=c['submission_subtotal']/1024
                        rows.append(c)
    # These cutoffs only reserve algebraic headroom. They are NOT security
    # certification: the source list, compiler and full state invariant matter.
    viable=[r for r in rows if r['list_bits']<=8 and r['affine_union_raw_bits']>=78]
    best={layout:min((r for r in viable if r['layout']==layout),key=lambda r:r['submission_subtotal'])
          for layout in ['static_plus_dynamic','separate']}
    result=dict(status='conditional_mask_layout_cost_screen_no_complete_security_claim',
                baseline_other_bytes_after_common_point_repair=rest,
                all_roots_paired=True,
                shared_query_and_joint_agreement_required=True,
                preserved_overcharges='Old roots/framing/nonces retained; static root reduction not credited.',
                unpriced=['source retuning','per-prefix tickets','OOD tuple framing','compiler changes'],
                candidate_count=len(rows),best=best,
                pareto=sorted(viable,key=lambda r:r['submission_subtotal'])[:40])
    OUT.mkdir(parents=True,exist_ok=True)
    (OUT/'cost.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='pareto'},indent=2))


def ledger():
    """Explicit conditional candidate; gates record unproved composition steps."""
    p = 2**64-2**32+1
    field = p*p
    budget = 2**100
    g = 30
    mask = candidate('static_plus_dynamic',4,16,1/16)
    # Geometry is the explicitly selected20-query mask code. Its original
    # search used26-bit tickets; report the concrete uniform30-bit schedule.
    mask['query_grounded_bits'] = mask['query_raw_bits'] + g
    mask['ticket_bits'] = g
    n = [2**23,2**22,2**21,2**20]
    degree = [2**20+29,2**16+15,2**12+11,2**8+10]
    agreement = [degree[0]/n[0]+.01,.016,.0021,.0006]
    queries = [27,13,9,8]
    beta = [affine_error('capacity',d,N,a,field) for d,N,a in zip(degree,n,agreement)]
    lists = [16*N/(a-d/N) for d,N,a in zip(degree,n,agreement)]
    masks = mask['list_bound']
    events=[]
    def add(name,error,ticket=True,gate=None):
        coeff=error*((2**-g+budget/(4*2**128))/(1-budget/2**128) if ticket else 1)
        events.append(dict(name=name,raw_bits=-math.log2(error),ticket_bits=g if ticket else 0,
                           normalized_coefficient_bits=-math.log2(coeff),coefficient=coeff,gate=gate))
    # 64 is the padded joint width of three arity16 source tables. Four
    # independent coins give claim weights (u,v,1,beta,gamma), yielding two
    # successive affine source combinations with no intervening prover wire.
    source_list=4*lists[0]
    # The outer precedes source batching, so it must account for the entire
    # initial source tuple list. A Merkle root alone is not a unique message.
    add('outer_identity_block',27*source_list/field,
        gate='joint gate/permutation identity block sampled before first prover wire')
    add('outer_first_epsilon',source_list*masks/field)
    for j in range(26):
        add(f'outer_first_round_{j}',7*source_list*masks/field)
    add('outer_public_group_batch',2/field,False)
    add('outer_second_epsilon',masks/field,False)
    for j in range(28):
        add(f'outer_second_round_{j}',15*masks/field,False,
            gate='second main polynomial uses only public permutation index and points')
    add('private_claim_batch',source_list*masks/field+32*beta[0],
        gate='four-coin private batching and two conditional affine MCA steps')
    for stage in range(4):
        add(f'epsilon_{stage}',lists[stage]*masks/field)
        for j in range(4):
            parent=16>>j
            add(f'fold_{stage}_{j}',(parent/2)*beta[stage]+3*(parent/16)*lists[stage]*masks/field)
        add(f'main_queries_{stage}',agreement[stage]**queries[stage])
        if stage:
            full_degree=16*degree[stage]+[0,31,17,13][stage]
            outside=field-16*n[stage]-2
            add(f'ood_tuple_{stage}',.5*(lists[stage]*masks)**2*(full_degree/outside)**2,False,
                gate='two points derived together before answers; tuple zero-evader')
            count=queries[stage-1]+2
            add(f'constraint_batch_{stage}',count*lists[stage]*masks/field,
                gate='random linear combination zero-evader with fixed authenticated answers')
    base_list=2*n[-1]/(agreement[-1]-degree[-1]/n[-1])
    add('base_gamma',beta[-1]+2**-mask['affine_union_raw_bits']+base_list*masks/field,
        gate='joint common-row mask MCA and paired-pad chronology')
    # Shared final ticket: add its mask event to the main event rather than
    # claiming independent grinding. Sum accounting does exactly that.
    add('mask_queries',mask['agreement']**mask['queries'])
    # Normalized key-collision coefficient of the AES query-budget envelope.
    add('aes_key_collision',1.5*budget/2**256,False)
    add('indexed_hash_privacy',1/field,False,
        gate='addressed first-hit compiler; conditional full-view hidden-row entropy')
    add('binding_reserve',2**-126,False,
        gate='conservative compiler/binding envelope; not independently established here')
    total=sum(e['coefficient'] for e in events)
    costs=json.loads((OUT/'cost.json').read_text())
    subtotal=costs['baseline_other_bytes_after_common_point_repair']+mask['total_mask_bytes']
    old_base=32*frontier(2**20,7)+16*16*occupied(2**20,7)
    old_fresh=32*frontier(2**18,7)+16*(4*occupied(2**18,7)-occupied(2**20,7))
    new_base=32*frontier(2**20,8)+16*16*occupied(2**20,8)
    new_fresh=32*frontier(2**20,8)  # All scalar fresh values reconstructed.
    initial_query_delta=32*(frontier(2**23,27)-frontier(2**23,26))
    initial_query_delta+=384*(occupied(2**23,27)-occupied(2**23,26))
    authentication_delta=new_base+new_fresh-old_base-old_fresh+initial_query_delta
    new_nonce_count=1+4+16+3+1+4+28
    new_nonce_bytes=(new_nonce_count-8)*8
    terminal_seed_delta=3*16
    instance_nonce_bytes=32
    framing_reserve=992
    final=subtotal+authentication_delta+new_nonce_bytes+terminal_seed_delta+instance_nonce_bytes+framing_reserve
    schedules=[]
    groups={}
    for e in events:
        if e['ticket_bits']:
            key='main_queries_3' if e['name']=='mask_queries' else e['name']
            groups[key]=groups.get(key,0)+2**-e['raw_bits']
    denominator=1-budget/2**128
    fixed=sum(e['coefficient'] for e in events if not e['ticket_bits'])
    fixed+=sum(groups.values())*budget/(4*2**128)/denominator
    for target in [101,102,103]:
        remaining=2**-target-fixed
        if remaining<=0:
            continue
        root_sum=sum(math.sqrt(d/denominator) for d in groups.values())
        rounds={name:max(0,math.ceil(math.log2(math.sqrt(d/denominator)*root_sum/remaining)))
                for name,d in groups.items()}
        coefficient=fixed+sum(d*2**-rounds[name]/denominator for name,d in groups.items())
        schedules.append(dict(target_bits=target,achieved_bits=-math.log2(coefficient),
                              expected_ticket_trials=sum(2**g for g in rounds.values()),
                              active_nonce_count=sum(g>0 for g in rounds.values()),
                              difficulties=rounds))
    result=dict(status='conditional_event_ledger_not_a_complete_security_theorem',
                certification=False,target_query_budget=budget,field_size=field,
                mask=mask,main_agreements=agreement,main_degrees=degree,
                main_queries=queries,main_list_bits=[math.log2(x) for x in lists],
                events=events,event_union_coefficient_bits=-math.log2(total),
                ticket_bits=g,nonce_count=new_nonce_count,optimized_ticket_schedules=schedules,
                exact_wire_bound=wire_model(),
                retired_outer_bound='117.89 bits assumes fixed messages; not a valid list-aware outer bound',
                byte_ledger=dict(common_point_shared_mask_subtotal=subtotal,
                    initial_and_final_query_and_FG1_delta=authentication_delta,
                    additional_nonce_bytes=new_nonce_bytes,terminal_seed_delta=terminal_seed_delta,
                    indexed_instance_nonce_bytes=instance_nonce_bytes,
                    unallocated_codec_reserve=framing_reserve,
                    expected_submission_with_reserve=final,kib=final/1024),
                theorem_gates=['main capacity MCA and list hypotheses on actual degree subcodes',
                    '64th-power main cosets and required lifted domains',
                    'four-coin private claim batching uses two affine MCA transitions',
                    'outer candidate-aware identity, epsilon and every scalar challenge schedule',
                    'joint common-row candidate invariant across dynamic mask roots',
                    'paired terminal pad reordering and HVZK composition',
                    'OOD tuple and every new ticket prefix implemented',
                    'compiler/binding/hiding errors beyond the priced event union'])
    (OUT/'ledger.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='events'},indent=2))


if __name__=='__main__':
    run()
    ledger()
