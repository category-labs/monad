#!/usr/bin/env bash
# Attach authentic fetched Git objects to verified archive extractions.
# No checkout overwrites, synthetic commits, dependency installation, or build.
set -euo pipefail
work="${1:-/root/zisk-wrapper-rebuild-2026-12-03}"
attach() {
  local directory="$1" url="$2" commit="$3"
  test -f "$directory/.rebuild-extracted.json"
  if [ ! -d "$directory/.git" ]; then
    git -C "$directory" init --quiet
    git -C "$directory" config core.autocrlf false
    git -C "$directory" remote add origin "$url"
    git -C "$directory" fetch --depth=1 origin "$commit"
    # Set the index from the real fetched commit, retaining extracted files.
    git -C "$directory" reset --mixed "$commit" >/dev/null
  fi
  test "$(git -C "$directory" rev-parse HEAD)" = "$commit"
  git -C "$directory" diff --quiet --ignore-submodules=all
  printf 'Verified fetched Git identity: %s %s\n' "$directory" "$commit"
}
attach "$work/upstream/zisk" https://github.com/0xPolygonHermez/zisk.git 306a9c934ba4947b1d586d69b67120f8b4c41466
attach "$work/upstream/pil2-proofman" https://github.com/0xPolygonHermez/pil2-proofman.git 8db05c95d94d40ddb08547afc6b96d36a541a869
attach "$work/upstream/pil2-proofman/pil2-stark/external/blst" https://github.com/supranational/blst.git 806515251de5cfb9761ad12eb2f2f151b1ad0277
attach "$work/upstream/pil2-proofman/pil2-stark/external/sppark" https://github.com/0xPolygonHermez/sppark.git a0c37757c9320823a0cba5922a7f5401599062e8
attach "$work/upstream/pil2-compiler" https://github.com/0xPolygonHermez/pil2-compiler.git 503862ca92a7493623bca1bc331cdbfb9398e435
git -C "$work/upstream/pil2-proofman" diff --quiet --ignore-submodules=untracked
