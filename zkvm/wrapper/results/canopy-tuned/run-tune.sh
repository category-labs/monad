#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$HOME/.cache/zisk-wrapper-canopy-tuned
control=$HOME/.cache/zisk-wrapper-aes-default
mkdir -p "$root"
exec 9>"$HOME/.cache/zisk-wrapper-phase3/active.lock"
flock -n 9
exec 8>/tmp/hypercat-benchmark.lock
flock -n 8
cd "$root"
if [ ! -d src ]; then cp -a --reflink=auto "$control/src" src; fi
tar -xzf /tmp/canopy-tuned-source.tar.gz -C src --no-same-owner
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_HOME="$HOME/.cache/zisk-wrapper-phase3-profile/cargo"
export CARGO_TARGET_DIR="$root/target" CMAKE_BUILD_PARALLEL_LEVEL=2
cd "$root/src/monad/zkvm/wrapper/adapter"
cargo +1.94.1 build --release --locked --bin canopy_tuned -j2 > "$root/build.log" 2>&1
cargo +1.94.1 test --release --locked --bin canopy_tuned -j2 > "$root/test.log" 2>&1
sha256sum "$root/target/release/canopy_tuned" > "$root/binary.sha256"
find src/canopy_tuned -type f -print0 | sort -z | xargs -0 sha256sum > "$root/source.sha256"
sha256sum src/bin/canopy_tuned.rs >> "$root/source.sha256"
if [ "${1:-}" = --build-only ]; then exit 0; fi
"$root/target/release/canopy_tuned" tune "$root/sweep.json" 2> "$root/sweep.log"
printf 'tuned\n'
