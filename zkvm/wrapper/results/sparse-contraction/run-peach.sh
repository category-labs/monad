#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$HOME/.cache/zisk-wrapper-sparse-contraction
cd "$root"
exec 9>"$HOME/.cache/zisk-wrapper-phase3/active.lock"
flock -n 9
printf '%s  %s\n' ac8e6b481cf3021bd37ae5726b700b4d77f877949d65b9dc6dfe9c0c8db42908 incoming/source-overlay.tar.gz | sha256sum -c -
tar -xzf incoming/source-overlay.tar.gz -C src --no-same-owner
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_HOME="$HOME/.cache/zisk-wrapper-phase3-profile/cargo"
export CARGO_TARGET_DIR="$root/target"
export CMAKE_BUILD_PARALLEL_LEVEL=2
time_program="$HOME/.cache/zisk-wrapper-phase2/tools/time/usr/bin/time"
cd "$root/src/hypercat"
cargo +1.94.1 build --release --locked -p hypercat --features bench-internals --example mulperm_seven_bit_actual -j2 > "$root/build.log" 2>&1
cargo +1.94.1 test --release --locked -p hypercat --features bench-internals --lib seven_bit -j2 > "$root/test.log" 2>&1
grep 'test result:' "$root/test.log"
cargo +1.94.1 build --release --locked --manifest-path "$root/src/monad/zkvm/wrapper/adapter/Cargo.toml" --bin export_permutation -j2 > "$root/export-build.log" 2>&1
sha256sum "$root/target/release/examples/mulperm_seven_bit_actual" "$root/target/release/export_permutation" > "$root/binaries.sha256"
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
if test ! -e "$root/actual.map"; then
    "$time_program" -f 'elapsed_seconds=%e\npeak_rss_kib=%M\nexit_status=%x' -o "$root/export.time" \
        "$root/target/release/export_permutation" \
        "$HOME/.cache/zisk-wrapper-phase1/final-compressed-export/build/vadcop_final_compressed.r1cs" \
        "$root/actual.map" > "$root/mapping-receipt.json"
fi
cd "$root"
python3 - <<'PY'
import hashlib, json
from pathlib import Path
r = json.loads(Path('mapping-receipt.json').read_text())
assert r['mapping_cells'] == 1 << 26 and r['moved_cells'] == 25765731
assert r['mapping_bytes'] == Path('actual.map').stat().st_size == 268435544
with open('actual.map', 'rb') as f:
    assert hashlib.file_digest(f, 'sha256').hexdigest() == r['mapping_sha256']
print('Actual mapping receipt and payload hash verified.', flush=True)
PY
"$time_program" -f 'elapsed_seconds=%e\npeak_rss_kib=%M\nexit_status=%x' -o "$root/actual.time" \
    taskset -c 0 "$root/target/release/examples/mulperm_seven_bit_actual" "$root/actual.map" 3 > "$root/actual.jsonl"
cat "$root/actual.jsonl"
cat "$root/actual.time"
