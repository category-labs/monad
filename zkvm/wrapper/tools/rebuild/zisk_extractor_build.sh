#!/usr/bin/env bash
# Root-scheduled build of the exact checked-in extractor and dependency lock.
# Usage: bash zisk_extractor_build.sh prepare|fetch|build SOURCE PRIVATE_WORK [TOOLCHAIN]
set -euo pipefail
umask 077
stage=${1:?prepare, fetch, or build}
extractor_source=${2:?absolute path to tools/proof_fixture}
extractor_work=${3:?absolute private work directory (prefer /mnt/c/...)}
host_toolchain=${4:-1.94.1}
[[ "$extractor_source" = /* && "$extractor_work" = /* ]]
script_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
source "$script_dir/zisk_build_limits.sh"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$ZISK_REBUILD_WORK/cargo-target}"
export RUSTUP_TOOLCHAIN="$host_toolchain"
export CARGO_NET_GIT_FETCH_WITH_CLI=true
export LIBCLANG_PATH="${LIBCLANG_PATH:-/usr/lib/llvm-19/lib}"
export RAYON_NUM_THREADS=1
export OMP_NUM_THREADS=1
# Generic guest bindgen/Rust flags would contaminate this native host build.
[[ -z "${BINDGEN_EXTRA_CLANG_ARGS:-}" && -z "${RUSTFLAGS:-}" && -z "${CARGO_ENCODED_RUSTFLAGS:-}" ]] || {
    echo 'Unset generic guest bindgen/Rust flags for the native extractor.' >&2
    exit 2
}
python3 "$script_dir/zisk_extractor_receipt.py" "$stage" \
    --source "$extractor_source" --work "$extractor_work" --toolchain "$host_toolchain"
