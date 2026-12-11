#!/usr/bin/env bash
set -euo pipefail
root=$HOME/.cache/zisk-wrapper-phase3-profile
phase1=$HOME/.cache/zisk-wrapper-phase1
time="$HOME/.cache/zisk-wrapper-phase2/tools/time/usr/bin/time"
run="$1"
binary="$HOME/.cache/zisk-wrapper-phase3/target-width32/release/wrapper"
umask 077
exec 9>"$HOME/.cache/zisk-wrapper-phase3/active.lock"
flock -n 9
printf "%s  %s\n" 6ba54fa92d1620787c68577d2cf972ba61962f34a56ac9d2f529130af228d15a "$binary" | sha256sum -c --status
test -s "$run/prove-report.json"
cmp <(jq -S . "$run/prove-report.json") <(jq -S . "$run/output/prove-report.json")
trust=$(jq -r '.package_sha256' "$run/prove-report.json")
[[ "$trust" =~ ^[a-f0-9]{64}$ ]]
verify=$(mktemp -d "$root/runs/verifier.XXXXXXXX")
printf '%s\n' "$verify" > "$root/current-verify-run.txt"
for name in circuit.r1cs profile.json manifest.json ledger.json submission-0.bin submission-1.bin; do
    install -m 600 "$run/output/public/$name" "$verify/$name"
done
cd "$verify"
printf '%s  %s\n' "$trust" manifest.json | sha256sum -c --strict -
if cmp -s submission-0.bin submission-1.bin; then exit 1; fi
"$time" -f 'elapsed_seconds=%e\npeak_rss_kib=%M\nexit_status=%x' -o verify-and-test-0.time \
  "$binary" verify-and-test "$verify" "$trust" "$verify/submission-0.bin" \
  > verify-and-test-0.json 2> verify-and-test-0.log
"$time" -f 'elapsed_seconds=%e\npeak_rss_kib=%M\nexit_status=%x' -o verify-1.time \
  "$binary" verify "$verify" "$trust" "$verify/submission-1.bin" \
  > verify-1.json 2> verify-1.log
for name in circuit.r1cs profile.json manifest.json ledger.json submission-0.bin submission-1.bin; do
    stat -c "%n %s" "$name"
done
python3 - <<'PY'
import json
from pathlib import Path
names = ("circuit.r1cs", "profile.json", "manifest.json", "ledger.json")
files = {name: Path(name).stat().st_size for name in names}
size = sum(files.values())
for name in ("submission-0.bin", "submission-1.bin"):
    files[name] = Path(name).stat().st_size
report = {
    "files": files,
    "registered_public_package_bytes": size,
    "with_first_submission_bytes": size + files["submission-0.bin"],
    "with_both_submissions_bytes": size + files["submission-0.bin"] + files["submission-1.bin"],
    "gpu_transfer_seconds": 0,
    "gpu_used": False,
}
Path("public-package-size.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report))
PY
jq -e '.verified == true and .public_material_only == true' verify-and-test-0.json >/dev/null
jq -e '.verified == true and .public_material_only == true' verify-1.json >/dev/null
perf report --stdio --stats -i "$run/perf.data" > "$run/perf-stats.txt"
perf report --stdio --header-only -i "$run/perf.data" > "$run/perf-header.txt"
perf report --stdio --no-children --sort dso,symbol --percent-limit 0.25 --call-graph none -i "$run/perf.data" > "$run/perf-self.txt"
perf report --stdio --no-children --sort symbol,srcline --percent-limit 0.25 --call-graph none -i "$run/perf.data" > "$run/perf-source.txt"
perf report --stdio --children --sort dso,symbol --percent-limit 1 --call-graph graph,1,6,caller --max-stack 12 -i "$run/perf.data" > "$run/perf-callers.txt"
