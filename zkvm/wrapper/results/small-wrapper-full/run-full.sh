#!/usr/bin/env bash
set -euo pipefail
umask 077
task_root=${SMALL_WRAPPER_ROOT:-$HOME/.cache/zisk-wrapper-small-v2}
phase1=${SMALL_WRAPPER_PHASE1:-$HOME/.cache/zisk-wrapper-phase1}
cpu=${SMALL_WRAPPER_CPU:-0}
toolchain=${SMALL_WRAPPER_TOOLCHAIN:-1.94.1}
time_program=${SMALL_WRAPPER_TIME_PROGRAM:-/usr/bin/time}
if [[ ! -x "$time_program" ]]; then
    time_program=$HOME/.cache/zisk-wrapper-phase2/tools/time/usr/bin/time
fi
[[ -x "$time_program" ]]
mkdir -p "$task_root" "$HOME/.cache/zisk-wrapper-phase3"
cd "$task_root"
# Both existing shared locks are held through compilation, proving and verification.
exec 9>"$HOME/.cache/zisk-wrapper-phase3/active.lock"
flock -n 9
exec 8>/tmp/hypercat-benchmark.lock
flock -n 8
sha256sum -c incoming/package-files.sha256
sha256sum -c incoming/archive.sha256
if [[ -e src ]]; then
    (cd src && sha256sum -c ../incoming/source-files.sha256) > source-check.log
else
    mkdir src
    tar -xzf incoming/sources.tar.gz -C src --no-same-owner
    (cd src && sha256sum -c ../incoming/source-files.sha256) > source-check.log
fi
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_TARGET_DIR="$task_root/target" CMAKE_BUILD_PARALLEL_LEVEL=2
if [[ -n ${SMALL_WRAPPER_CARGO_HOME:-} ]]; then
    export CARGO_HOME=$SMALL_WRAPPER_CARGO_HOME
elif [[ -d "$HOME/.cache/zisk-wrapper-phase3-profile/cargo" ]]; then
    export CARGO_HOME=$HOME/.cache/zisk-wrapper-phase3-profile/cargo
fi
cd "$task_root/src/hypercat"
cargo +"$toolchain" test --release --locked -p hypercat --lib pcs::whir::zk --features experimental-native-zk,profile-internals -j2 > "$task_root/whir-test.log" 2>&1
cargo +"$toolchain" test --release --locked -p hypercat --lib ml_plonk::hyper::zk_snark --features experimental-native-zk,profile-internals -j2 > "$task_root/outer-test.log" 2>&1
cargo +"$toolchain" test --release --locked -p hypercat --lib merkle:: --features experimental-native-zk -j2 > "$task_root/merkle-test.log" 2>&1
cd "$task_root/src/monad/zkvm/wrapper/adapter"
cargo +"$toolchain" test --release --locked --no-default-features --features small-wrapper-v2,profile-internals --lib --bin wrapper -j2 > "$task_root/adapter-test.log" 2>&1
cargo +"$toolchain" build --release --locked --no-default-features --features small-wrapper-v2,profile-internals --bin wrapper -j2 > "$task_root/build.log" 2>&1
binary=$task_root/target/release/wrapper
sha256sum "$binary" > "$task_root/binaries.sha256"
{
    date -u --iso-8601=seconds
    uname -a
    rustc +"$toolchain" -Vv
    lscpu
    grep Cpus_allowed_list /proc/self/status
    printf 'RUSTFLAGS=%s\nCPU=%s\n' "${RUSTFLAGS-}" "$cpu"
    for name in /sys/devices/system/cpu/cpufreq/boost /sys/devices/system/cpu/cpu0/cpufreq/scaling_governor; do
        if [[ -f "$name" ]]; then cat "$name"; fi
    done
} > "$task_root/host.txt"
profile=$task_root/src/monad/zkvm/wrapper/results/phase1/profile.json
python3 "$task_root/incoming/check_inputs.py" "$phase1" "$profile" > "$task_root/input-audit.json"
cd "$task_root"
mkdir -p runs
run=$(mktemp -d "$task_root/runs/prove.XXXXXXXX")
printf '%s\n' "$run" > current-prove-run.txt
"$time_program" -f 'elapsed_seconds=%e\npeak_rss_kib=%M\nexit_status=%x' -o "$run/prove.time" \
    taskset -c "$cpu" "$binary" prove \
    "$phase1/final-compressed-export/build/vadcop_final_compressed.r1cs" \
    "$phase1/monad-l2-proof-poseidon2/raw-witness/raw-witness.bin" \
    "$phase1/monad-l2-fixture/expected-statement.bin" \
    "$profile" "$run/output" > "$run/prove-report.json" 2> "$run/prove.log"
verify=$(mktemp -d "$task_root/runs/verifier.XXXXXXXX")
printf '%s\n' "$verify" > current-verify-run.txt
for name in circuit.r1cs profile.json manifest.json ledger.json submission-0.bin submission-1.bin submission-full-0.bin submission-full-1.bin; do
    install -m 600 "$run/output/public/$name" "$verify/$name"
done
trust=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["package_sha256"])' "$run/prove-report.json")
cd "$verify"
printf '%s  %s\n' "$trust" manifest.json | sha256sum -c -
"$time_program" -f 'elapsed_seconds=%e\npeak_rss_kib=%M\nexit_status=%x' -o verify-and-test-0.time \
    taskset -c "$cpu" "$binary" verify-and-test "$verify" "$trust" "$verify/submission-0.bin" > verify-and-test-0.json 2> verify-and-test-0.log
"$time_program" -f 'elapsed_seconds=%e\npeak_rss_kib=%M\nexit_status=%x' -o verify-1.time \
    taskset -c "$cpu" "$binary" verify "$verify" "$trust" "$verify/submission-1.bin" > verify-1.json 2> verify-1.log
for i in 0 1; do
    "$time_program" -f 'elapsed_seconds=%e\npeak_rss_kib=%M\nexit_status=%x' -o "verify-full-$i.time" \
        taskset -c "$cpu" "$binary" verify "$verify" "$trust" "$verify/submission-full-$i.bin" > "verify-full-$i.json" 2> "verify-full-$i.log"
done
# Write the result even if the strict communication target is missed.
(cd "$task_root/src" && sha256sum -c ../incoming/source-files.sha256) > "$task_root/final-source-check.log"
python3 "$task_root/incoming/check_run.py" "$run" "$verify" > "$task_root/summary.json"
printf 'Two fresh compact/full proofs verified using public-only inputs; strict 128 KiB check passed.\n'
