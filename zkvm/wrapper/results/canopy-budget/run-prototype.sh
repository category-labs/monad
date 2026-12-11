#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$HOME/.cache/zisk-wrapper-canopy-prototype
control=$HOME/.cache/zisk-wrapper-aes-default
mkdir -p "$root"
exec 9>"$HOME/.cache/zisk-wrapper-phase3/active.lock"
flock -n 9
exec 8>/tmp/hypercat-benchmark.lock
flock -n 8
cd "$root"
if [ ! -d src ]; then
    cp -a --reflink=auto "$control/src" src
fi
tar -xzf /tmp/canopy-prototype-source.tar.gz -C src --no-same-owner
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_HOME="$HOME/.cache/zisk-wrapper-phase3-profile/cargo"
export CARGO_TARGET_DIR="$root/target" CMAKE_BUILD_PARALLEL_LEVEL=2
cd "$root/src/monad/zkvm/wrapper/adapter"
cargo +1.94.1 build --release --locked --bin canopy -j2 > "$root/build.log" 2>&1
cargo +1.94.1 test --release --locked --bin canopy -j2 > "$root/test.log" 2>&1
sha256sum "$root/target/release/canopy" > "$root/binary.sha256"
find src/canopy_prototype -type f -print0 | sort -z | xargs -0 sha256sum > "$root/source.sha256"
sha256sum src/bin/canopy.rs >> "$root/source.sha256"
binary=$root/target/release/canopy
"$binary" prove 4 4 3 "$root/smoke" > "$root/smoke.stdout.json" 2> "$root/smoke.log"
"$binary" verify "$root/smoke/proof.bin" > "$root/smoke/verify.json"
for height in 6 4 3 2; do
    "$binary" prove "$height" 0 3 "$root/h$height" > "$root/h$height.stdout.json" 2> "$root/h$height.log"
    "$binary" verify "$root/h$height/proof.bin" > "$root/h$height/verify.json"
done
printf 'complete\n' > "$root/completed"
