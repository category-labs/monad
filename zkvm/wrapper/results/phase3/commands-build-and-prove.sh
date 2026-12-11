#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$HOME/.cache/zisk-wrapper-phase3
phase1=$HOME/.cache/zisk-wrapper-phase1
source="$root/src-width32"
witness="$phase1/monad-l2-proof-poseidon2/raw-witness"
circuit="$phase1/final-compressed-export/build/vadcop_final_compressed.r1cs"
statement="$phase1/monad-l2-fixture/expected-statement.bin"
profile="$source/monad/zkvm/wrapper/results/phase1/profile.json"
time_program="$HOME/.cache/zisk-wrapper-phase2/tools/time/usr/bin/time"
binary="$root/target-width32/release/wrapper"
exec 9>"$root/active.lock"
flock -n 9
cd "$root"
test ! -e src-width32/hypercat
printf "%s  %s\n" \
  36b3042aa2f0434063de613f4f65cefe38f0ed9ef5bbd8c146638346366c4541 incoming/hypercat-phase3-v2.tar.gz \
  abb49ccfe8b8cdf8082e0e27a72bfe296417728bbcdf0618690fa5a6a3c8abf9 incoming/monad-adapter-phase3-v2.tar.gz \
  | sha256sum -c --strict -
tar -xzf incoming/hypercat-phase3-v2.tar.gz -C src-width32 --no-same-owner
tar -xzf incoming/monad-adapter-phase3-v2.tar.gz -C src-width32 --no-same-owner
cd "$source"
sha256sum -c --strict --status provenance/adapter-full-source-tree.sha256
sha256sum -c --strict --status provenance/hypercat-source-tree.sha256
printf '%s  %s\n' acc7bb5fc9250d5a6abe1974c39fe4e11ca4e9454f3994e3117aceae1b988d57 "$time_program" \
  | sha256sum -c --strict --status
(cd "$phase1/monad-l2-fixture" && sha256sum -c --strict --status native-artifacts.sha256)
python3 - "$witness" "$phase1/monad-l2-proof-poseidon2/extracted/report.json" \
  "$phase1/final-compressed-flag-map/leaf-flag-map.json" "$circuit" "$profile" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

raw_dir, verification, flag_map, circuit, profile = map(Path, sys.argv[1:])
receipt = json.loads((raw_dir / "raw-witness-receipt.json").read_bytes())
registration = json.loads(profile.read_bytes())

def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()

assert digest(raw_dir / "raw-witness.bin") == receipt["raw_witness_sha256"]
assert digest(raw_dir / "generator-report.json") == receipt["generator_report_sha256"]
assert digest(verification) == receipt["verification_receipt_sha256"]
assert digest(flag_map) == receipt["leaf_flag_map_sha256"]
assert digest(circuit) == registration["r1cs_sha256"]
assert receipt["flag_raw_wire"] == registration["leaf_flag_raw_wire"]
assert receipt["flag_value_matches"] is True
assert json.loads(verification.read_bytes())["cryptographic_verification"] is True
PY
cd "$source/monad/zkvm/wrapper/adapter"
export PATH="$HOME/.cargo/bin:$PATH" CARGO_HOME="$root/cargo" CARGO_TARGET_DIR="$root/target-width32" CMAKE_BUILD_PARALLEL_LEVEL=2
cargo +1.94.1 fmt --check > "$root/width32-format.log" 2>&1
cargo +1.94.1 build --release --locked -j2 > "$root/width32-build.log" 2>&1
cargo +1.94.1 test --release --locked -j2 > "$root/width32-test.log" 2>&1
rg "test result:" "$root/width32-test.log"
sha256sum "$binary" > "$root/width32-wrapper.sha256"
run=$(mktemp -d "$root/runs/prove.XXXXXXXX")
printf '%s\n' "$run" > "$root/current-prove-run.txt"
printf 'Proof run %s\n' "$run"
"$time_program" -f 'elapsed_seconds=%e\npeak_rss_kib=%M\nexit_status=%x' -o "$run/diagnostics.txt" \
  "$binary" prove "$circuit" "$witness/raw-witness.bin" "$statement" "$profile" "$run/output" \
  > "$run/prove-report.json" 2> "$run/prove.log"
cat "$run/diagnostics.txt"
jq -e 'type == "object"' "$run/prove-report.json" >/dev/null
