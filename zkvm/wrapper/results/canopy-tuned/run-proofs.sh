#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$HOME/.cache/zisk-wrapper-canopy-tuned
exec 9>"$HOME/.cache/zisk-wrapper-phase3/active.lock"
flock -n 9
exec 8>/tmp/hypercat-benchmark.lock
flock -n 8
python3 - "$root" <<'PY'
import json,sys
from pathlib import Path
root=Path(sys.argv[1])
rows=json.loads((root/'sweep.json').read_text())['candidates']
select={
    'best':rows[0],
    'all-trees':next(r for r in rows if r['config']['trees']==14),
    'columns':next(r for r in rows if r['config']['packed']==0),
    'columns-all-trees':next(r for r in rows if r['config']['packed']==0 and r['config']['trees']==14),
}
for arity in [8,16]:
    select['arity-'+str(arity)]=next(r for r in rows if r['config']['arity']==arity and r['config']['trees']==1)
for name,row in select.items():
    (root/(name+'.config.json')).write_text(json.dumps(row['config'],indent=2))
(root/'selected.json').write_text(json.dumps(select,indent=2))
PY
binary=$root/target/release/canopy_tuned
names="best all-trees columns columns-all-trees arity-8 arity-16"
if [ "${1:-}" = --remaining-arities ]; then names="arity-8 arity-16"; fi
for name in $names; do
    "$binary" prove "$root/$name.config.json" "$root/$name" > "$root/$name.stdout.json" 2> "$root/$name.log"
    "$binary" verify "$root/$name/proof.bin" > "$root/$name/verify.json"
    echo "verified $name"
done
printf 'complete\n' > "$root/completed"
