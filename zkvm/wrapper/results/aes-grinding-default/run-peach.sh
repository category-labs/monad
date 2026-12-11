#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$HOME/.cache/zisk-wrapper-aes-default
phase1=$HOME/.cache/zisk-wrapper-phase1
profile_root=$HOME/.cache/zisk-wrapper-phase3-profile
old=$HOME/.cache/zisk-wrapper-grinding-margin/target/release/wrapper
time_program=$HOME/.cache/zisk-wrapper-phase2/tools/time/usr/bin/time
cd "$root"
exec 9>"$HOME/.cache/zisk-wrapper-phase3/active.lock"
flock -n 9
exec 8>/tmp/hypercat-benchmark.lock
flock -n 8
sha256sum -c incoming/archive.sha256
printf '%s  %s\n' ab3e62fbad11b66bedae015a01e4a108c579268f7da33ba7d75b1790be276c25 "$old" | sha256sum -c -
if [ ! -d src ]; then
    cp -a --reflink=auto "$HOME/.cache/zisk-wrapper-grinding-margin/src" src
fi
(cd src && sha256sum -c ../incoming/baseline-files.sha256) > baseline-source-check.log
tar -xzf incoming/source-overlay.tar.gz -C src --no-same-owner
(cd src && sha256sum -c ../incoming/source-files.sha256) > source-check.log
export PATH="$HOME/.cargo/bin:$PATH" CARGO_HOME="$profile_root/cargo" CARGO_TARGET_DIR="$root/target" CMAKE_BUILD_PARALLEL_LEVEL=2
cd "$root/src/hypercat"
cargo +1.94.1 test --release --locked -p hypercat --lib crypto:: -j2 > "$root/crypto-test.log" 2>&1
grep 'test result:' "$root/crypto-test.log"
cargo +1.94.1 test --release --locked -p hypercat --lib pcs::whir::zk --features profile-internals -j2 > "$root/hypercat-test.log" 2>&1
grep 'test result:' "$root/hypercat-test.log"
cargo +1.94.1 test --release --locked -p hypercat --lib ml_plonk::hyper::zk_snark --features profile-internals -j2 > "$root/outer-test.log" 2>&1
grep 'test result:' "$root/outer-test.log"
cd "$root/src/monad/zkvm/wrapper/adapter"
cargo +1.94.1 fmt --check > "$root/format.log" 2>&1
cargo +1.94.1 test --release --locked --no-default-features --features grinding-margin-experiment --lib --bin wrapper -j2 > "$root/baseline-test.log" 2>&1
cargo +1.94.1 build --release --locked --no-default-features --features grinding-margin-experiment --bin wrapper -j2 > "$root/baseline-build.log" 2>&1
cp "$root/target/release/wrapper" "$root/baseline-wrapper"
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
python3 - "$run" "$HOME/.cache/zisk-wrapper-grinding-margin" <<'PY_CHECK'
import json, sys
from pathlib import Path
run, previous = map(Path, sys.argv[1:])
report = json.loads((run / 'prove-report.json').read_text())
assert report == json.loads((run / 'output/prove-report.json').read_text())
assert report['fresh_witness_and_mask_roots']
ledger = report['ledger']
assert ledger['achieved_soundness_bits'] >= 100
assert ledger['grinding']['algorithm'] == 'aes256-transcript-key-feedforward-v1'
assert ledger['profile'] == 'monad-zisk-conditional-full-rate-direct-selectors-aes256-v1'
assert ledger['achieved_honest_verifier_privacy_bits'] >= 100
schedule = ledger['schedule']
for name, value in dict(final_log_dimension=8, final_queries=7, fold_arity=16,
    fresh_main_leaf_group_size=4, log_blowup=3, mask_log_blowup=12,
    fold_grinding_bits=24, query_grinding_bits=26, mask_queries=7, maximum_claims=5,
    round_queries=[26,13,9]).items():
    assert schedule[name] == value, (name, schedule[name])
previous_run = Path((previous / 'current-prove-run.txt').read_text().strip())
new = json.loads((run / 'output/public/manifest.json').read_text())
old_manifest = json.loads((previous_run / 'output/public/manifest.json').read_text())
for key in ('r1cs_sha256','relation_sha256','profile_sha256'):
    assert new[key] == old_manifest[key], key
assert new['pcs_parameter_id'] != old_manifest['pcs_parameter_id']
assert new['parameter_id'] != old_manifest['parameter_id']
assert new['pcs_profile'] != old_manifest['pcs_profile']
assert new['selector_digest'] == old_manifest['selector_digest']
assert ledger['schedule']['source_commitment_groups'] == [3]
assert ledger['schedule']['actual_claims'] == 5
assert new['fixed_commitments'] == []
assert len(new['selector_digest']) == 64
for p in report['proofs']:
    assert p['full_submission_bytes'] - p['submission_bytes'] == p['fresh_value_savings_bytes'] > 0
assert len(new['fixed_commitments']) == 0
print(json.dumps({'proofs':report['proofs'], 'stages':report['stages'],
    'candidate_profile_calibrated':True, 'both_below_192_kib':all(p['submission_bytes'] <= 192*1024 for p in report['proofs'])}), flush=True)
PY_CHECK
verify=$(mktemp -d "$root/runs/verifier.XXXXXXXX")
printf '%s\n' "$verify" > current-verify-run.txt
for name in circuit.r1cs profile.json manifest.json ledger.json submission-0.bin submission-1.bin submission-full-0.bin submission-full-1.bin; do
    install -m 600 "$run/output/public/$name" "$verify/$name"
done
trust=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["package_sha256"])' "$run/prove-report.json")
cd "$verify"
printf '%s  %s\n' "$trust" manifest.json | sha256sum -c -
if cmp -s submission-0.bin submission-1.bin; then exit 1; fi
"$time_program" -f 'elapsed_seconds=%e\npeak_rss_kib=%M\nexit_status=%x' -o verify-and-test-0.time \
    taskset -c 0 "$binary" verify-and-test "$verify" "$trust" "$verify/submission-0.bin" \
    > verify-and-test-0.json 2> verify-and-test-0.log
"$time_program" -f 'elapsed_seconds=%e\npeak_rss_kib=%M\nexit_status=%x' -o verify-1.time \
    taskset -c 0 "$binary" verify "$verify" "$trust" "$verify/submission-1.bin" \
    > verify-1.json 2> verify-1.log
python3 - <<'PY'
import json
from pathlib import Path
for name in ('verify-and-test-0.json','verify-1.json'):
    report = json.loads(Path(name).read_text())
    assert report['verified'] and report['public_material_only']
    print(name, json.dumps(report), flush=True)
PY
printf '%s  %s\n' ab3e62fbad11b66bedae015a01e4a108c579268f7da33ba7d75b1790be276c25 "$old" | sha256sum -c -

for i in 0 1; do
    "$time_program" -f 'elapsed_seconds=%e\npeak_rss_kib=%M\nexit_status=%x' -o "verify-full-$i.time" \
        taskset -c 0 "$binary" verify "$verify" "$trust" "$verify/submission-full-$i.bin" \
        > "verify-full-$i.json" 2> "verify-full-$i.log"
done
baseline=$(cat "$HOME/.cache/zisk-wrapper-grinding-margin/current-prove-run.txt")
baseline_trust=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["package_sha256"])' "$baseline/prove-report.json")
taskset -c 0 "$old" verify "$baseline/output/public" "$baseline_trust" "$baseline/output/public/submission-0.bin" > frozen-baseline.json 2> frozen-baseline.log
taskset -c 0 "$root/baseline-wrapper" verify "$baseline/output/public" "$baseline_trust" "$baseline/output/public/submission-0.bin" > rebuilt-baseline.json 2> rebuilt-baseline.log
if "$binary" verify "$baseline/output/public" "$baseline_trust" "$baseline/output/public/submission-0.bin" > wrong-profile.json 2> wrong-profile.log; then
    echo 'Candidate verifier accepted baseline profile' >&2; exit 1
fi
grep -q 'unsupported direct-selector public package' wrong-profile.log
if "$root/baseline-wrapper" verify "$verify" "$trust" "$verify/submission-0.bin" > wrong-baseline-profile.json 2> wrong-baseline-profile.log; then
    echo 'Baseline verifier accepted candidate profile' >&2; exit 1
fi
grep -q 'unsupported direct-selector public package' wrong-baseline-profile.log
python3 "$root/incoming/audit_wire.py" "$verify/submission-0.bin" "$verify/submission-1.bin" "$verify/submission-full-0.bin" "$verify/submission-full-1.bin" > "$root/wire-audit.json"
printf '%s  %s\n' ab3e62fbad11b66bedae015a01e4a108c579268f7da33ba7d75b1790be276c25 "$old" | sha256sum -c -
python3 "$root/incoming/compare_pairs.py" "$verify/submission-0.bin" "$verify/submission-1.bin" "$verify/submission-full-0.bin" "$verify/submission-full-1.bin" > "$root/pair-audit.json"
printf 'Default AES compact/full proofs verified; BLAKE3 profile replay and profile rejection passed.\n'
