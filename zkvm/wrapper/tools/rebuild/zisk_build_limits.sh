#!/usr/bin/env bash
# Source in the scheduled build/setup process; never changes global commands.
set -euo pipefail
zisk_limit_scripts="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
source "$zisk_limit_scripts/zisk_environment.sh"
export ZISK_NATIVE_JOBS="${ZISK_NATIVE_JOBS:-2}"
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-2}"
export ZISK_MAKE_LOCK="$ZISK_REBUILD_WORK/locks/native-make.lock"
export ZISK_MAKE_LOG="${ZISK_MAKE_LOG:-/mnt/c/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03/build-logs/native-make.jsonl}"
zisk_limit_bin="$ZISK_REBUILD_WORK/tools/native-bin"
mkdir -p "$zisk_limit_bin" "$ZISK_REBUILD_WORK/locks"
(
    flock -x 9
    if ! cmp -s "$zisk_limit_scripts/zisk_bounded_make.py" "$zisk_limit_bin/make"; then
        install -m 755 "$zisk_limit_scripts/zisk_bounded_make.py" "$zisk_limit_bin/make"
    fi
) 9>"$ZISK_REBUILD_WORK/locks/native-tool-install.lock"
case ":$PATH:" in
    *":$zisk_limit_bin:"*) ;;
    *) PATH="$zisk_limit_bin:$PATH" ;;
esac
export PATH
unset zisk_limit_bin zisk_limit_scripts
if [ "${BASH_SOURCE[0]}" = "$0" ]; then
    if [ "$#" -eq 0 ]; then
        echo 'usage: bash zisk_build_limits.sh COMMAND [ARG ...]' >&2
        exit 2
    fi
    exec "$@"
fi
