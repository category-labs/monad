"""Choose the lowest expected nonce work with at least 2 KiB expected headroom."""
import json
from pathlib import Path
ROOT = Path(__file__).resolve().parent
rows = [json.loads(s) for s in (ROOT/'sweep.jsonl').read_text(encoding='utf-8-sig').splitlines()]
valid = [r for r in rows if r['status'] == 'projected']
size = lambda r: r['projection']['bytes']['expected_compact_submission']
work = lambda r: r['projection']['compute']['expected_total_nonce_trials']
assert len(rows) == 72
for r in valid:
    s = r['schedule']
    assert s['log_blowup'] == 3 and s['mask_log_blowup'] == 12
    assert r['projection']['geometry']['initial_source_codeword_total_bytes'] == 3 * 2**30
choices = {}
for ceiling in [128,127,126,125,124,123,122]:
    eligible = [r for r in valid if size(r) <= ceiling * 1024]
    if eligible:
        best = min(eligible, key=lambda r:(work(r),size(r),r['schedule']['fold_grinding_bits']))
        choices[str(ceiling)] = best
        s=best['schedule']
        print(ceiling,round(size(best)/1024,4),s['fold_grinding_bits'],s['query_grinding_bits'],work(best),best['projection']['queries'])
selected = choices['126']
(ROOT/'selected.json').write_text(json.dumps(selected,indent=2)+'\n')
(ROOT/'frontier.json').write_text(json.dumps({'scope':'Finite grid; expected bytes, not a size ceiling or elapsed-time prediction.','attempted':len(rows),'admissible':len(valid),'selection_rule':'Minimum expected nonce trials among configurations with expected complete compact size <= 126 KiB. Tie: smaller expected size, then smaller fold grinding.','choices_by_expected_kib_ceiling':choices},indent=2)+'\n')
