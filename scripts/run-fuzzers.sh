#!/bin/bash

set -Eeuo pipefail

usage() {
  cat <<EOF
Usage: $0 [-t SECONDS] [-s SEED] [-c CORPUS_DIR] [-b BUILD_DIR]
       $0 -l

Runs every fuzzer in BUILD_DIR (default build), configured with the
clang-fuzz toolchain, at the same time for SECONDS (default 300):

  - the libFuzzer targets: the mpt fuzz tests and fuzz_statesync. Each keeps
    its corpus in CORPUS_DIR/<target> (default fuzz-corpus), which it starts
    from and adds new inputs to, and writes a crashing input to
    CORPUS_DIR/artifacts.
  - monad_staking_contract_fuzzer, which is not coverage-guided, with seeds
    from SEED (default 0) upwards. A failure is reproduced from its seed.

Exits non-zero if any fuzzer fails; the log of each failure is printed.

-l prints the fuzzers' CMake target names, for building them, and exits.
EOF
}

seconds=300
seed=0
corpus_dir=fuzz-corpus
build_dir=build
list=false
while getopts t:s:c:b:lh opt; do
  case $opt in
  t) seconds=$OPTARG ;;
  s) seed=$OPTARG ;;
  c) corpus_dir=$OPTARG ;;
  b) build_dir=$OPTARG ;;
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
mkdir -p "$corpus_dir/artifacts"

names=()
pids=()
for target in "${libfuzzer_targets[@]}"; do
  name=$(basename "$target")
  mkdir -p "$corpus_dir/$name"
  # shellcheck disable=SC2086 # the flags are split into words on purpose
  "$build_dir/$target" ${libfuzzer_flags[$name]:-} \
    -max_total_time="$seconds" \
    -fork="$jobs" \
    -artifact_prefix="$corpus_dir/artifacts/$name-" \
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

failed=()
for i in "${!pids[@]}"; do
  if wait "${pids[$i]}"; then
    echo "PASS ${names[$i]}"
  else
    echo "FAIL ${names[$i]}"
    failed+=("${names[$i]}")
  fi
done

for name in "${failed[@]}"; do
  echo "==== ${name}: last 200 lines of its log"
  tail -n 200 "$log_dir/$name.log"
done
rm -rf "$log_dir"

if [ ${#failed[@]} -ne 0 ]; then
  echo "${#failed[@]} fuzzer(s) failed: ${failed[*]}" >&2
  exit 1
fi
