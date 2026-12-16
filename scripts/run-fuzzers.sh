#!/bin/bash

set -Eeuo pipefail

# Seconds one input may run before libFuzzer counts it as a hang.
input_timeout=60

usage() {
  cat <<EOF
Usage: $0 [-t SECONDS] [-s SEED] [-c CORPUS_DIR] [-b BUILD_DIR] [-m]
       $0 -l

Runs every fuzzer in BUILD_DIR (default build), configured with the
clang-fuzz toolchain, at the same time for SECONDS (default 300):

  - the libFuzzer targets: the mpt fuzz tests and fuzz_statesync. Each keeps
    its corpus in CORPUS_DIR/<target> (default fuzz-corpus), which it starts
    from and adds new inputs to. Inputs that crash, run for more than
    ${input_timeout}s or run out of memory are written to CORPUS_DIR/artifacts.
  - monad_staking_contract_fuzzer, which is not coverage-guided, with seeds
    from SEED (default 0) upwards. Pass a different SEED on each run, such as
    the time, to try new simulations; a failure is reproduced from its seed.

A fuzzer fails if it exits non-zero or, for a libFuzzer target, if it adds a
file to CORPUS_DIR/artifacts: in fork mode libFuzzer's exit status reflects
only the last of its jobs. Exits non-zero if any fuzzer fails; the log of
each failure is printed.

-m minimizes each libFuzzer corpus after the run (libFuzzer -merge=1),
keeping only the inputs that add coverage. libFuzzer runs every input in the
corpus before it starts fuzzing, so a corpus kept from run to run needs this
now and then, or loading it comes to take up the whole run. The corpus of a
target that failed is left as it was, so the input that failed stays in it;
an input that crashes or hangs while minimizing is written to
CORPUS_DIR/artifacts, and fails the run like any other minimizing failure,
which also leaves the corpus as it was.

-l prints the fuzzers' CMake target names, for building them, and exits.
EOF
}

seconds=300
seed=0
corpus_dir=fuzz-corpus
build_dir=build
minimize=false
list=false
while getopts t:s:c:b:mlh opt; do
  case $opt in
  t) seconds=$OPTARG ;;
  s) seed=$OPTARG ;;
  c) corpus_dir=$OPTARG ;;
  b) build_dir=$OPTARG ;;
  m) minimize=true ;;
  l) list=true ;;
  h)
    usage
    exit 0
    ;;
  *)
    usage >&2
    exit 1
    ;;
  esac
done

libfuzzer_targets=(
  category/mpt/test/fuzz/monad-trie-fuzz-generated_kv-in_memory_trie_fixture_t
  category/mpt/test/fuzz/monad-trie-fuzz-generated_kv-on_disk_fixture_t
  category/mpt/test/fuzz/monad-trie-fuzz-one_hundred_updates-in_memory_trie_fixture_t
  category/mpt/test/fuzz/monad-trie-fuzz-one_hundred_updates-on_disk_fixture_t
  category/statesync/fuzz_statesync
)
staking_fuzzer=category/execution/monad_staking_contract_fuzzer

# Extra libFuzzer flags per target. fuzz_statesync sets up two on-disk
# databases per input, so it runs only a few inputs a second; at that rate
# libFuzzer would keep inputs to 8 bytes for the whole run unless told to
# allow longer ones from the start.
declare -A libfuzzer_flags=(
  [fuzz_statesync]="-len_control=0"
)

if $list; then
  for target in "${libfuzzer_targets[@]}" "$staking_fuzzer"; do
    basename "$target"
  done
  exit 0
fi

# Share the cores between the fuzzers: each libFuzzer target forks this many
# workers, and this many staking fuzzers run.
nprocs=$(nproc)
jobs=$((nprocs / (${#libfuzzer_targets[@]} + 1)))
jobs=$((jobs > 0 ? jobs : 1))

if [ -z "${ASAN_SYMBOLIZER_PATH:-}" ] && ! command -v llvm-symbolizer >/dev/null; then
  for symbolizer in /usr/lib/llvm-*/bin/llvm-symbolizer; do
    [ -x "$symbolizer" ] && export ASAN_SYMBOLIZER_PATH=$symbolizer
  done
fi
export ASAN_OPTIONS="${ASAN_OPTIONS:-abort_on_error=1}"
export UBSAN_OPTIONS="${UBSAN_OPTIONS:-halt_on_error=1:print_stacktrace=1}"

log_dir=$(mktemp -d)
artifacts=$corpus_dir/artifacts
mkdir -p "$artifacts"
# Artifacts newer than this were written by this run.
touch "$log_dir/start"

# Fork mode ignores hangs and running out of memory unless told not to.
common_flags=(-timeout="$input_timeout" -ignore_timeouts=0 -ignore_ooms=0)

names=()
pids=()
for target in "${libfuzzer_targets[@]}"; do
  name=$(basename "$target")
  mkdir -p "$corpus_dir/$name"
  # shellcheck disable=SC2086 # the flags are split into words on purpose
  "$build_dir/$target" ${libfuzzer_flags[$name]:-} "${common_flags[@]}" \
    -max_total_time="$seconds" \
    -fork="$jobs" \
    -artifact_prefix="$artifacts/$name-" \
    "$corpus_dir/$name" >"$log_dir/$name.log" 2>&1 &
  names+=("$name")
  pids+=($!)
done
for ((i = 0; i < jobs; i++)); do
  name="monad_staking_contract_fuzzer-seed-$((seed + i))"
  # It runs until stopped: reaching the time limit (status 124) is a pass.
  (timeout "$seconds" "$build_dir/$staking_fuzzer" --seed $((seed + i)) ||
    [ $? -eq 124 ]) >"$log_dir/$name.log" 2>&1 &
  names+=("$name")
  pids+=($!)
done

echo "Running ${#names[@]} fuzzers for ${seconds}s, ${jobs} worker(s) each"

# Each failure, and the log to print for it.
failed=()
failed_logs=()
for i in "${!pids[@]}"; do
  name=${names[$i]}
  status=0
  wait "${pids[$i]}" || status=$?
  found=$(find "$artifacts" -maxdepth 1 -type f -name "$name-*" \
    -newer "$log_dir/start" | sort)
  if [ "$status" -eq 0 ] && [ -z "$found" ]; then
    echo "PASS $name"
  else
    echo "FAIL $name (exit status $status)"
    [ -z "$found" ] || sed 's/^/  new artifact: /' <<<"$found"
    failed+=("$name")
    failed_logs+=("$log_dir/$name.log")
  fi
done

if $minimize; then
  # libFuzzer -merge=1 leaves out an input that crashes or hangs and still
  # exits 0. So a target that failed keeps its corpus, which holds the input
  # that reproduces the failure, and a merge that writes an artifact or exits
  # non-zero counts as a failure and keeps the corpus too.
  touch "$log_dir/merge-start"
  pids=()
  merged=()
  for target in "${libfuzzer_targets[@]}"; do
    name=$(basename "$target")
    if [[ " ${failed[*]} " == *" $name "* ]]; then
      echo "Not minimizing the corpus of $name, which failed"
      continue
    fi
    (
      min=$corpus_dir/$name.min
      rm -rf "$min"
      mkdir "$min"
      before=$(find "$corpus_dir/$name" -type f | wc -l)
      # shellcheck disable=SC2086 # the flags are split into words on purpose
      if "$build_dir/$target" ${libfuzzer_flags[$name]:-} \
        -timeout="$input_timeout" -merge=1 \
        -artifact_prefix="$artifacts/$name-" \
        "$min" "$corpus_dir/$name" \
        >"$log_dir/$name.minimize.log" 2>&1 &&
        [ -z "$(find "$artifacts" -maxdepth 1 -type f -name "$name-*" \
          -newer "$log_dir/merge-start")" ]; then
        rm -rf "${corpus_dir:?}/$name"
        mv "$min" "$corpus_dir/$name"
        after=$(find "$corpus_dir/$name" -type f | wc -l)
        echo "Minimized the corpus of $name: $before -> $after inputs"
      else
        rm -rf "$min"
        echo "Could not minimize the corpus of $name, left as it was"
        exit 1
      fi
    ) &
    pids+=($!)
    merged+=("$name")
  done

  for i in "${!merged[@]}"; do
    name=${merged[$i]}
    status=0
    wait "${pids[$i]}" || status=$?
    [ "$status" -eq 0 ] && continue
    found=$(find "$artifacts" -maxdepth 1 -type f -name "$name-*" \
      -newer "$log_dir/merge-start" | sort)
    echo "FAIL $name, minimizing its corpus"
    [ -z "$found" ] || sed 's/^/  new artifact: /' <<<"$found"
    failed+=("$name (minimizing)")
    failed_logs+=("$log_dir/$name.minimize.log")
  done
fi

for i in "${!failed[@]}"; do
  echo "==== ${failed[$i]}: last 200 lines of its log"
  tail -n 200 "${failed_logs[$i]}"
done
rm -rf "$log_dir"

if [ ${#failed[@]} -ne 0 ]; then
  echo "${#failed[@]} fuzzer(s) failed: ${failed[*]}" >&2
  exit 1
fi
