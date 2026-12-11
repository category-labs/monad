import json, math
from pathlib import Path
root=Path(__file__).resolve().parent
bits=json.loads((root.parent/'grinding-margin/ledger.json').read_text())['achieved_soundness_bits']
rows=[]
for logq in [32,64,80,100]:
    q=2.**logq; n=2.**128
    beta=1.5*q*q/2.**256
    correction=q*2.**26/(4*n)
    coeff=2.**-bits/(1-q/n)*(1+correction)+beta/q
    rows.append(dict(log2_total_queries=logq,normalized_bound_bits=-math.log2(coeff),success_bound=min(1,q*coeff),key_bad_bound=beta,inverse_relative_correction=correction))
assert rows[-1]['normalized_bound_bits'] > 100
(root/'accounting.json').write_text(json.dumps({'scope':'Conditional transfer under the bad-challenge and ideal-transcript premises, not a complete FS theorem.','baseline_coefficient_bits':bits,'maximum_grinding_bits':26,'rows':rows},indent=2)+'\n')
print(json.dumps(rows,indent=2))
