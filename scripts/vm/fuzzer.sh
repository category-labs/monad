#!/usr/bin/env bash

root_dir=$(dirname "$0")/../..
fuzzer=$root_dir/build/test/vm/fuzzer/monad-compiler-fuzzer

# Bind the spec VM's symbols at load: a lazy PLT resolve runs on OCaml's small
# fiber stack and can overflow it.
MONAD_COMPILER_FUZZING=1 LD_BIND_NOW=1 exec -a "$0" "$fuzzer" "$@"
