#!/usr/bin/env bash
# Heavy stage: run only when the root task schedules the native build.
set -euo pipefail
script_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
source "$script_dir/zisk_build_limits.sh"
test "$(git -C "$PROOFMAN_DIR" rev-parse HEAD)" = 8db05c95d94d40ddb08547afc6b96d36a541a869
patch="$script_dir/../final_compressed/proofman-frontend-only.patch"
if ! git -C "$PROOFMAN_DIR" apply --check --reverse "$patch" 2>/dev/null; then
    git -C "$PROOFMAN_DIR" apply --check "$patch"
    git -C "$PROOFMAN_DIR" apply "$patch"
fi
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$ZISK_REBUILD_WORK/cargo-target}"
export ZISK_HOST_TOOLCHAIN="${ZISK_HOST_TOOLCHAIN:-1.94.1}"
cargo "+$ZISK_HOST_TOOLCHAIN" build --manifest-path "$PROOFMAN_DIR/Cargo.toml" --release --locked \
    -p pil2-stark-setup --bin proofman-setup \
    --features proofman-starks-lib-c/cpu-only
