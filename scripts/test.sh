#!/bin/bash

set -Eeuo pipefail

# In a sanitizer build, UBSan reports an error and carries on unless told to
# halt. Most tests are told to through their ctest properties; this covers
# the rest.
export UBSAN_OPTIONS="${UBSAN_OPTIONS:-halt_on_error=1:print_stacktrace=1}"

CTEST_PARALLEL_LEVEL=${CTEST_PARALLEL_LEVEL:-$(nproc)} \
  ctest --output-on-failure --timeout "${CTEST_TIMEOUT:-1500}" --test-dir build

# test_disas pins x86-64 codegen and is only stable under clang* + RelWithDebInfo
# (goldens captured with Clang 19; regenerate on a compiler upgrade). On the
# supported toolchain we require collection and all tests to pass; on everything
# else we filter it out and tolerate an empty collection (exit 5), since the
# dir currently holds no non-disas tests.
if [[ "${CC}" == clang* ]] && [ "${CMAKE_BUILD_TYPE}" = "RelWithDebInfo" ]; then
  pytest-3 category/core/monad/tests/
else
  pytest-3 category/core/monad/tests/ -k "not test_disas" || [ $? -eq 5 ]
fi
