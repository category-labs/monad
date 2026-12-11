#!/usr/bin/env bash
# Source after initialize_run.py. No dependency installation or proof is started.
# Usage: source /absolute/package/server/server_env.sh /absolute/run-root
set -euo pipefail
umask 077
RUN="$(realpath -e -- "${1:?supply the initialized private run root}")"
PACKAGE="$(python3 - "$RUN/INITIALIZATION.json" <<'PY'
import json, sys
print(json.load(open(sys.argv[1]))['package'])
PY
)"
test -f "$PACKAGE/MANIFEST.json"
export ZISK_REBUILD_WORK="$RUN/work"
export ZISK_MAKE_LOG="$RUN/artifacts/build-logs/native-make.jsonl"
export CARGO_BUILD_JOBS=2 ZISK_NATIVE_JOBS=2 OMP_NUM_THREADS=4 RAYON_NUM_THREADS=4
TOOLS="$RUN/sources/monad/zkvm/wrapper/tools/rebuild"
CORE="$RUN/sources/monad/zkvm/wrapper/tools"
OT="$RUN/registration-support/monad/zkvm/wrapper/tools/rebuild"
P="$RUN/artifacts"
PROFILE="$RUN/sources/monad/zkvm/wrapper/results/phase1/profile.json"
SETUP_ROOT="$P/phase1/poseidon2-setup"
KEY="$SETUP_ROOT/provingKey"
ACCEPT="$P/phase1/poseidon2-setup-acceptance"
LEAF="$P/phase1/monad-l2-proof-poseidon2"
EXPORT="$P/phase1/final-compressed-export"
FIXTURE="$P/phase1/monad-l2-fixture"
BRIDGE_SOURCE="$RUN/sources/monad/zkvm/wrapper/plonky2_bridge"
export CARGO_TARGET_DIR="$RUN/work/cargo-target"
BRIDGE="$CARGO_TARGET_DIR/release/monad-zisk-plonky2-bridge"
source "$TOOLS/zisk_environment.sh"
CLI="$ZISK_HOME/bin/cargo-zisk-dev"

# One lock for all preparations/runs by this Unix user, independent of run root.
# This is cooperative; the scheduler must also exclude unrelated benchmarks.
schedule() {
    local label="${1:?supply a fresh stage label}"
    shift
    [[ "$label" =~ ^[a-zA-Z0-9][a-zA-Z0-9._-]*$ ]] || return 2
    # The recorder owns the lock and passes its fd to the command. A surviving
    # command therefore retains the lock if only the recorder is killed.
    # HUP/TERM/INT record requests but do not cancel nested work: the recorder
    # waits with the lock held. Use a separately inspected job tree to cancel.
    python3 -B "$PACKAGE/server/run_server_stage.py" \
            --receipt "$P/stages/$label" --cwd "$ZISK_REBUILD_WORK" \
            --snapshot "$PACKAGE/server/server_env.sh" \
            --snapshot "$RUN/INITIALIZATION.json" \
            --env ZISK_REBUILD_WORK="$ZISK_REBUILD_WORK" \
            --env ZISK_MAKE_LOG="$ZISK_MAKE_LOG" \
            --env CARGO_BUILD_JOBS="$CARGO_BUILD_JOBS" \
            --env ZISK_NATIVE_JOBS="$ZISK_NATIVE_JOBS" \
            -- "$@"
}
