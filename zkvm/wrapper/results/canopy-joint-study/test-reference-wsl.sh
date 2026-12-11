#!/usr/bin/env bash
set -euo pipefail
root=/tmp/canopy-joint-reference-study
out=/mnt/c/Users/peter/repo/monad/zkvm/wrapper/results/canopy-joint-study
mkdir -p "$root/src"
exec 9>/tmp/hypercat-benchmark.lock
flock -n 9
tar -xf /mnt/c/Users/peter/AppData/Local/Temp/canopy-joint-reference.tar -C "$root/src"
cd "$root/src"
if python3 scripts/validate_results.py > "$out/reference-validation.log" 2>&1; then
    printf "Reference manifest validation passed\n"
else
    printf "Reference manifest validation failed; retained log, continuing independent unit tests\n"
fi
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_TARGET_DIR="$root/target"
export RAYON_NUM_THREADS=1
cargo +1.94.1 test --release --locked --lib canopy::tests -j2 > "$out/reference-canopy-tests.log" 2>&1
cargo +1.94.1 test --release --locked --lib batching_binds_alignment_roots_claims_and_target -j2 > "$out/reference-batching-tests.log" 2>&1
printf 'reference tests passed\n'
