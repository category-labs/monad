#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$HOME/.cache/zisk-wrapper-public-selectors
base=$HOME/.cache/zisk-wrapper-compact-values
cd "$root"
exec 9>"$HOME/.cache/zisk-wrapper-phase3/active.lock"
flock -n 9
sha256sum -c incoming/archive.sha256
# Check the accepted source overlay before copying the experiment base.
(cd "$base/src" && sha256sum -c ../incoming/source-files.sha256) > base-source-check.log
if [ ! -d src ]; then
    cp -a --reflink=auto "$base/src" src
fi
tar -xzf incoming/source-overlay.tar.gz -C src --no-same-owner
(cd src && sha256sum -c ../incoming/source-files.sha256) > source-check.log
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_HOME="$HOME/.cache/zisk-wrapper-phase3-profile/cargo"
export CARGO_TARGET_DIR="$root/target" CMAKE_BUILD_PARALLEL_LEVEL=2
cd "$root/src/monad/zkvm/wrapper/adapter"
cargo +1.94.1 fmt --check > "$root/format.log" 2>&1
cargo +1.94.1 test --release --locked --lib -j2 > "$root/test.log" 2>&1
grep 'test result:' "$root/test.log"
cargo +1.94.1 build --release --locked --bin selector_probe -j2 > "$root/build.log" 2>&1
sha256sum "$root/target/release/selector_probe" > "$root/binary.sha256"
{
    date -u --iso-8601=seconds
    uname -a
    rustc +1.94.1 -Vv
    lscpu
} > "$root/host.txt"
cd "$root"
"$HOME/.cache/zisk-wrapper-phase2/tools/time/usr/bin/time" \
    -f 'elapsed_seconds=%e\npeak_rss_kib=%M\nexit_status=%x' -o probe.time \
    taskset -c 0 "$root/target/release/selector_probe" \
    "$HOME/.cache/zisk-wrapper-phase1/final-compressed-export/build/vadcop_final_compressed.r1cs" \
    > probe.json 2> probe.log
cat probe.time
python3 - <<'PY'
import json
r = json.load(open('probe.json'))
assert r['all_checks_passed'] and not r['protocol_modified']
for key in ('constants', 'interpolation_operations', 'selector_compile_seconds',
            'retained_program_bytes', 'scratch_bytes', 'median_all_five_seconds',
            'dense_all_five_seconds'):
    print(key, r[key])
PY
sha256sum probe.json probe.log probe.time test.log build.log format.log \
    source-check.log base-source-check.log binary.sha256 host.txt > report-files.sha256
tar -czf reports.tar.gz probe.json probe.log probe.time test.log build.log format.log \
    source-check.log base-source-check.log binary.sha256 host.txt report-files.sha256
