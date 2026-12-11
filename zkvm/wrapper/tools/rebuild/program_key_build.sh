#!/usr/bin/env bash
# Root-scheduled stages; never mutates the accepted extractor source/workspace.
# Usage: bash program_key_build.sh prepare|resolve|build SOURCE PRIVATE_WORK [TOOLCHAIN]
set -euo pipefail
umask 077
stage=${1:?prepare, resolve, or build}
source_dir=${2:?absolute tools/program_key source}
work_dir=${3:?fresh private work directory}
toolchain=${4:-1.94.1}
scripts="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
source "$scripts/zisk_build_limits.sh"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$ZISK_REBUILD_WORK/cargo-target}"
export RUSTUP_TOOLCHAIN="$toolchain"
export CARGO_NET_GIT_FETCH_WITH_CLI=true
export LIBCLANG_PATH="${LIBCLANG_PATH:-/usr/lib/llvm-19/lib}"
export RAYON_NUM_THREADS=1 OMP_NUM_THREADS=1
[[ -z "${RUSTFLAGS:-}" && -z "${CARGO_ENCODED_RUSTFLAGS:-}" && -z "${BINDGEN_EXTRA_CLANG_ARGS:-}" ]]
python3 "$scripts/program_key_build.py" "$stage" --source "$source_dir" --work "$work_dir" \
    --zisk "$ZISK_REPO_DIR" --extractor-lock "$scripts/../proof_fixture/Cargo.lock" --toolchain "$toolchain"
