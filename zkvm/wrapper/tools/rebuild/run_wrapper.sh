#!/usr/bin/env bash
# Run only from the root scheduler; the Python runner owns shared proving locks.
set -euo pipefail
umask 077
script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
exec python3 "$script_dir/run_wrapper.py" "$@"
