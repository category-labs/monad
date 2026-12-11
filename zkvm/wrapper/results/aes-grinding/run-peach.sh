#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$HOME/.cache/zisk-wrapper-aes-grinding-mask
cd "$root"
# Hold both project locks; every benchmark below runs synchronously.
exec 9>"$HOME/.cache/zisk-wrapper-phase3/active.lock"
flock -n 9
exec 8>/tmp/hypercat-benchmark.lock
flock -n 8
sha256sum -c source-files.sha256 > source-check.log
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_HOME="$HOME/.cache/zisk-wrapper-phase3-profile/cargo"
export CARGO_TARGET_DIR="$root/target"
export RUSTFLAGS='-C target-cpu=native'
cargo +1.94.1 test --release --locked --manifest-path src/Cargo.toml > tests.log 2>&1
cargo +1.94.1 build --release --locked --manifest-path src/Cargo.toml > build.log 2>&1
binary=$root/target/release/aes-grinding-bench
sha256sum "$binary" > binaries.sha256
{
    date -u --iso-8601=seconds
    uname -a
    rustc +1.94.1 -Vv
    lscpu
    cat /sys/devices/system/cpu/cpufreq/boost
    cat /sys/devices/system/cpu/cpu0/cpufreq/scaling_governor
    grep Cpus_allowed_list /proc/self/status
    printf 'RUSTFLAGS=%s\n' "$RUSTFLAGS"
} > host.txt
# Independent processes, one at a time. The final control checks temporal drift.
for backend in blake3 aesni8 vaes256 vaes512; do
    taskset -c 0 "$binary" "$backend" controlled 16777216 7 > "$backend-controlled.jsonl"
done
taskset -c 0 "$binary" blake3 controlled 16777216 7 > blake3-control-after.jsonl
taskset -c 0 "$binary" aesni8 key-setup > key-setup.jsonl
# Same eight event seeds in both runs. Nonce luck differs by primitive;
# report work counts rather than interpreting unpaired times as kernel speedup.
taskset -c 0 "$binary" blake3 search > blake3-search.jsonl
taskset -c 0 "$binary" vaes512 search > vaes512-search.jsonl
sha256sum -c source-files.sha256 > final-source-check.log
sha256sum *.log *.jsonl host.txt binaries.sha256 > report-files.sha256
tar -czf reports.tar.gz *.log *.jsonl host.txt binaries.sha256 report-files.sha256
printf 'Sequential AES/BLAKE3 benchmark completed.\n'
