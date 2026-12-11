#!/usr/bin/env bash
set -euo pipefail
root=$HOME/.cache/zisk-wrapper-canopy-joint-study
mkdir -p "$root"
exec 9>"$HOME/.cache/zisk-wrapper-phase3/active.lock"
flock -n 9
exec 8>/tmp/hypercat-benchmark.lock
flock -n 8
if [ ! -d "$root/reference" ]; then git clone https://github.com/randomshuffle/canopy-system.git "$root/reference" > "$root/clone.log" 2>&1; fi
cd "$root/reference"
test "$(git rev-parse HEAD)" = 912805679047e1a53fb1df6ed3af2b31674c12db
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_TARGET_DIR="$root/reference-target"
export RAYON_NUM_THREADS=1
cargo +1.94.1 test --release --locked --lib canopy::tests -j2 > "$root/reference-canopy-tests.log" 2>&1
cargo +1.94.1 test --release --locked --lib batching_binds_alignment_roots_claims_and_target -j2 > "$root/reference-batching-tests.log" 2>&1
printf 'reference tests passed\n'
