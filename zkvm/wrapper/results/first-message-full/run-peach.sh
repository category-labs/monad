#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$HOME/.cache/zisk-wrapper-first-message-full
phase1=$HOME/.cache/zisk-wrapper-phase1
profile_root=$HOME/.cache/zisk-wrapper-phase3-profile
old=$HOME/.cache/zisk-wrapper-phase3/target-width32/release/wrapper
time_program=$HOME/.cache/zisk-wrapper-phase2/tools/time/usr/bin/time
cd "$root"
exec 9>"$HOME/.cache/zisk-wrapper-phase3/active.lock"
flock -n 9
printf '%s  %s\n' 3e835adb22882b999b8a4aa49bd664098a527903613bc5122361c1be1940a72e incoming/source-overlay.tar.gz | sha256sum -c -
printf '%s  %s\n' 6ba54fa92d1620787c68577d2cf972ba61962f34a56ac9d2f529130af228d15a "$old" | sha256sum -c -
tar -xzf incoming/source-overlay.tar.gz -C src --no-same-owner
export PATH="$HOME/.cargo/bin:$PATH" CARGO_HOME="$profile_root/cargo" CARGO_TARGET_DIR="$root/target" CMAKE_BUILD_PARALLEL_LEVEL=2
cd "$root/src/hypercat"
cargo +1.94.1 test --release --locked -p hypercat --lib ml_plonk::hyper::mulperm --features profile-internals -j2 > "$root/hypercat-test.log" 2>&1
grep 'test result:' "$root/hypercat-test.log"
cargo +1.94.1 build --release --locked -p hypercat --features bench-internals --example mulperm_first_actual -j2 > "$root/benchmark-build.log" 2>&1
cd "$root/src/monad/zkvm/wrapper/adapter"
cargo +1.94.1 fmt --check > "$root/format.log" 2>&1
cargo +1.94.1 test --release --locked --features profile-internals -j2 > "$root/adapter-test.log" 2>&1
grep 'test result:' "$root/adapter-test.log"
cargo +1.94.1 build --release --locked --features profile-internals --bin wrapper -j2 > "$root/build.log" 2>&1
cargo +1.94.1 check --locked --bin wrapper -j2 > "$root/default-check.log" 2>&1
binary=$root/target/release/wrapper
sha256sum "$binary" "$old" > "$root/binaries.sha256"
{
    date -u --iso-8601=seconds
    uname -a
    rustc +1.94.1 -Vv
    lscpu
    cat /sys/devices/system/cpu/cpufreq/boost
    cat /sys/devices/system/cpu/cpu0/cpufreq/scaling_governor
    grep Cpus_allowed_list /proc/self/status
    printf 'RUSTFLAGS=%s\n' "${RUSTFLAGS-}"
} > "$root/host.txt"
mapping=$HOME/.cache/zisk-wrapper-sparse-contraction/actual.map
python3 - "$mapping" "$HOME/.cache/zisk-wrapper-sparse-contraction/mapping-receipt.json" <<'PY'
import hashlib, json, sys
with open(sys.argv[1], 'rb') as source:
    assert hashlib.file_digest(source, 'sha256').hexdigest() == json.load(open(sys.argv[2]))['mapping_sha256']
PY
sha256sum "$root/target/release/examples/mulperm_first_actual" "$mapping" > "$root/benchmark-inputs.sha256"
"$time_program" -f 'elapsed_seconds=%e\npeak_rss_kib=%M\nexit_status=%x' -o "$root/actual.time" \
    taskset -c 0 "$root/target/release/examples/mulperm_first_actual" "$mapping" > "$root/actual.jsonl" 2> "$root/actual.log"
python3 - "$root/actual.jsonl" <<'PY'
import json, sys
records = [json.loads(line) for line in open(sys.argv[1])]
rounds = [r for r in records if r['stage'] == 'first_round']
assert len(rounds) == 26 and all(r['verified'] for r in rounds)
reference = sum(r['reference_s'] for r in rounds)
optimized = sum(r['supported_s'] for r in rounds)
dense = sum(r['dense_s'] for r in rounds)
assert optimized < reference and optimized < dense, (reference, dense, optimized)
print(json.dumps({'actual_rounds_verified':26,'reference_seconds':reference,'dense_seconds':dense,'supported_seconds':optimized,'speedup':reference/optimized,'skipped_pairs':sum(r['skipped_pairs'] for r in rounds)}), flush=True)
PY
python3 - "$phase1" "$root/src/monad/zkvm/wrapper/results/phase1/profile.json" <<'PY'
import hashlib, json, sys
from pathlib import Path
phase1, profile = map(Path, sys.argv[1:])
raw = phase1 / 'monad-l2-proof-poseidon2/raw-witness'
receipt = json.loads((raw / 'raw-witness-receipt.json').read_text())
registration = json.loads(profile.read_text())
def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()
assert sha(raw / 'raw-witness.bin') == receipt['raw_witness_sha256']
assert sha(raw / 'generator-report.json') == receipt['generator_report_sha256']
assert sha(phase1 / 'monad-l2-proof-poseidon2/extracted/report.json') == receipt['verification_receipt_sha256']
assert sha(phase1 / 'final-compressed-flag-map/leaf-flag-map.json') == receipt['leaf_flag_map_sha256']
assert sha(phase1 / 'final-compressed-export/build/vadcop_final_compressed.r1cs') == registration['r1cs_sha256']
assert receipt['flag_value_matches'] and receipt['flag_raw_wire'] == registration['leaf_flag_raw_wire']
assert json.loads((phase1 / 'monad-l2-proof-poseidon2/extracted/report.json').read_text())['cryptographic_verification']
print('Accepted witness, circuit, and input receipts verified.', flush=True)
PY
cd "$root"
mkdir -p runs
run=$(mktemp -d "$root/runs/prove.XXXXXXXX")
printf '%s\n' "$run" > current-prove-run.txt
"$time_program" -f 'elapsed_seconds=%e\npeak_rss_kib=%M\nexit_status=%x' -o "$run/prove.time" \
    taskset -c 0 "$binary" prove \
    "$phase1/final-compressed-export/build/vadcop_final_compressed.r1cs" \
    "$phase1/monad-l2-proof-poseidon2/raw-witness/raw-witness.bin" \
    "$phase1/monad-l2-fixture/expected-statement.bin" \
    "$root/src/monad/zkvm/wrapper/results/phase1/profile.json" "$run/output" \
    > "$run/prove-report.json" 2> "$run/prove.log"
cat "$run/prove.time"
python3 - "$run" "$(cat "$profile_root/current-prove-run.txt")" <<'PY'
import json, sys
from pathlib import Path
run, baseline = map(Path, sys.argv[1:])
report = json.loads((run / 'prove-report.json').read_text())
assert report == json.loads((run / 'output/prove-report.json').read_text())
assert report['fresh_witness_and_mask_roots']
assert (run / 'output/public/ledger.json').read_bytes() == (baseline / 'output/public/ledger.json').read_bytes()
new = json.loads((run / 'output/public/manifest.json').read_text())
old = json.loads((baseline / 'output/public/manifest.json').read_text())
for key in ('format', 'r1cs_sha256', 'relation_sha256', 'profile_sha256', 'pcs_parameter_id'):
    assert new[key] == old[key], key
for i in range(2):
    profile = json.loads((run / f'output/profile-{i}.json').read_text())
    details = {entry['name']:entry for entry in profile['hyperplonk']['details']}
    assert details['mulperm_first_gate_messages']['calls'] == 26
    for name in ('mulperm_second_group_round_1_precompute', 'mulperm_second_group_round_1_cells'):
        assert details[name]['calls'] == 1, (i, name)
print(json.dumps({'proofs':report['proofs'], 'stages':report['stages'], 'ledger_identical':True, 'sparse_dispatch_calls_per_proof':1}), flush=True)
PY
verify=$(mktemp -d "$root/runs/verifier.XXXXXXXX")
printf '%s\n' "$verify" > current-verify-run.txt
for name in circuit.r1cs profile.json manifest.json ledger.json submission-0.bin submission-1.bin; do
    install -m 600 "$run/output/public/$name" "$verify/$name"
done
trust=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["package_sha256"])' "$run/prove-report.json")
cd "$verify"
printf '%s  %s\n' "$trust" manifest.json | sha256sum -c -
if cmp -s submission-0.bin submission-1.bin; then exit 1; fi
"$time_program" -f 'elapsed_seconds=%e\npeak_rss_kib=%M\nexit_status=%x' -o verify-and-test-0.time \
    taskset -c 0 "$old" verify-and-test "$verify" "$trust" "$verify/submission-0.bin" \
    > verify-and-test-0.json 2> verify-and-test-0.log
"$time_program" -f 'elapsed_seconds=%e\npeak_rss_kib=%M\nexit_status=%x' -o verify-1.time \
    taskset -c 0 "$old" verify "$verify" "$trust" "$verify/submission-1.bin" \
    > verify-1.json 2> verify-1.log
python3 - <<'PY'
import json
from pathlib import Path
for name in ('verify-and-test-0.json','verify-1.json'):
    report = json.loads(Path(name).read_text())
    assert report['verified'] and report['public_material_only']
    print(name, json.dumps(report), flush=True)
PY
printf '%s  %s\n' 6ba54fa92d1620787c68577d2cf972ba61962f34a56ac9d2f529130af228d15a "$old" | sha256sum -c -
