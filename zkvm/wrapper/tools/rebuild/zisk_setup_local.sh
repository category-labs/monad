#!/usr/bin/env bash
# Explicit, separately scheduled local setup stages. No implicit full pipeline.
set -euo pipefail
script_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
source "$script_dir/zisk_build_limits.sh"
stage="${1:?usage: zisk_setup_local.sh compile-pil|setup BUILD_DIRECTORY [CLI]}"
build_dir="${2:?supply new setup output directory}"
cli="${3:-$ZISK_HOME/bin/cargo-zisk-dev}"
expected_pil_sha256=ee53a560863f9b9211d28af335e7d3b57598ea624cd6e9b05c023733e6ed2a5e
test -x "$cli"
test -f "$ZISK_REPO_DIR/.rebuild-extracted.json"
test "$(git -C "$PROOFMAN_DIR" rev-parse HEAD)" = 8db05c95d94d40ddb08547afc6b96d36a541a869
cd "$ZISK_REPO_DIR"
case "$stage" in
  compile-pil)
    # The four fixed-data generators must have run first, as in setup_common.sh.
    for item in state-machines/arith/src/arith_frops_fixed.bin \
      state-machines/binary/src/binary_basic_frops_fixed.bin \
      state-machines/binary/src/binary_extension_frops_fixed.bin \
      precompiles/evm/src/jump_dest_bitmap_table_fixed.bin; do
      test -f "$item" || { echo "Missing fixed input: $item" >&2; exit 1; }
    done
    mkdir -p "$build_dir/fixed"
    "$cli" proofman-setup compile-pil --pil pil/zisk.pil \
      --include "pil,$STD_PIL_PATH,state-machines,precompiles" \
      --output "$build_dir/zisk.pilout" --fixed-dir "$build_dir/fixed" \
      --fixed-to-file --no-proto-fixed-data
    python3 - "$build_dir/zisk.pilout" "$expected_pil_sha256" <<'PY'
import hashlib, json, pathlib, sys
path = pathlib.Path(sys.argv[1])
with path.open('rb') as source:
    actual = hashlib.file_digest(source, 'sha256').hexdigest()
receipt = {'schema':'zisk-pilout-identity-v1', 'file':str(path),
           'expected_sha256':sys.argv[2], 'actual_sha256':actual,
           'matches_phase1':actual == sys.argv[2],
           'reference':'zkvm/wrapper/PHASE1_STATUS.md, retained Phase 1 PIL SHA-256'}
path.with_suffix('.identity.json').write_text(json.dumps(receipt, indent=2)+'\n')
print(json.dumps(receipt, indent=2))
if not receipt['matches_phase1']:
    raise SystemExit('PIL identity differs from Phase 1; do not start setup')
PY
    ;;
  setup)
    test -f "$build_dir/zisk.pilout"
    printf '%s  %s\n' "$expected_pil_sha256" "$build_dir/zisk.pilout" | sha256sum --check --status
    test ! -e "$build_dir/provingKey" || { echo 'Refusing to mix with an existing provingKey' >&2; exit 1; }
    "$cli" proofman-setup setup --airout "$build_dir/zisk.pilout" \
      --build-dir "$build_dir" --fixed-dir "$build_dir/fixed" \
      --stark-structs setup/starkstructs.poseidon.json --hash Poseidon2 \
      --recursive --compressed-final false --recursive-jobs 1 --setup-jobs 1
    ;;
  *) echo "Unknown stage: $stage" >&2; exit 1 ;;
esac
