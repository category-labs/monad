#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$HOME/.cache/zisk-wrapper-seven-bit
cd "$root"
exec 9>"$HOME/.cache/zisk-wrapper-phase3/active.lock"
flock -n 9
printf '%s  %s\n' 6fe1907bf77551b5206fd13ad499d591b5b4555b8c83743f70fea4d52edb2c73 incoming/source-overlay.tar.gz | sha256sum -c -
tar -xzf incoming/source-overlay.tar.gz -C hypercat --no-same-owner
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_HOME="$HOME/.cache/zisk-wrapper-phase3-profile/cargo"
export CARGO_TARGET_DIR="$root/target"
export CMAKE_BUILD_PARALLEL_LEVEL=2
cd hypercat
cargo +1.94.1 build --release --locked -p hypercat --features bench-internals --example mulperm_seven_bit -j2 > "$root/build.log" 2>&1
cargo +1.94.1 test --release --locked -p hypercat --features bench-internals --lib seven_bit -j2 > "$root/test.log" 2>&1
grep 'test result:' "$root/test.log"
cargo +1.94.1 check --locked -p hypercat --lib -j2 > "$root/default-check.log" 2>&1
sha256sum "$root/target/release/examples/mulperm_seven_bit" > "$root/binary.sha256"
{
    date -u --iso-8601=seconds
    uname -a
    rustc +1.94.1 -Vv
    lscpu
    cat /sys/devices/system/cpu/cpufreq/boost
    cat /sys/devices/system/cpu/cpu0/cpufreq/scaling_governor
    grep Cpus_allowed_list /proc/self/status
} > "$root/host.txt"
# One process, one core, and no overlapping measurements. Reduced shape
# provides repeated comparisons; full shape verifies memory-scale behavior.
taskset -c 0 "$root/target/release/examples/mulperm_seven_bit" 20 3 > "$root/reduced.jsonl"
cat "$root/reduced.jsonl"
"$HOME/.cache/zisk-wrapper-phase2/tools/time/usr/bin/time" -f 'elapsed_seconds=%e\npeak_rss_kib=%M\nexit_status=%x' -o "$root/full.time" \
    taskset -c 0 "$root/target/release/examples/mulperm_seven_bit" 26 2 > "$root/full.jsonl"
cat "$root/full.jsonl"
cat "$root/full.time"
