# Copyright (C) 2025 Category Labs, Inc.
#
# This program is free software: you can redistribute it and/or modify
# it under the terms of the GNU General Public License as published by
# the Free Software Foundation, either version 3 of the License, or
# (at your option) any later version.
#
# This program is distributed in the hope that it will be useful,
# but WITHOUT ANY WARRANTY; without even the implied warranty of
# MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
# GNU General Public License for more details.
#
# You should have received a copy of the GNU General Public License
# along with this program.  If not, see <http://www.gnu.org/licenses/>.

cmake_minimum_required(VERSION 3.30)

project(monad)

set(CATEGORY_MAIN_DIR ${PROJECT_SOURCE_DIR})

if(CMAKE_CXX_COMPILER_ID STREQUAL "GNU")
  if(CMAKE_CXX_COMPILER_VERSION VERSION_LESS 15)
    message(FATAL_ERROR "GCC version 15 or higher is required.")
  endif()
elseif(CMAKE_CXX_COMPILER_ID STREQUAL "Clang")
  if(CMAKE_CXX_COMPILER_VERSION VERSION_LESS 19)
    message(FATAL_ERROR "Clang version 19 or higher is required.")
  endif()
endif()

if(BUILD_SHARED_LIBS)
  # BUILD_SHARED_LIBS=ON does not automatically set -fPIC, leading to
  # relocations being emitted in object files that can't be patched
  set(CMAKE_POSITION_INDEPENDENT_CODE ON)
endif()

set(CMAKE_EXPORT_COMPILE_COMMANDS ON)

option(MONAD_COMPILER_COVERAGE "Build with coverage" OFF)
option(MONAD_COMPILER_TESTING "Build compiler tests" OFF)
option(MONAD_COMPILER_BENCHMARKS "Build compiler benchmarks" OFF)
option(MONAD_COMPILER_DUMP_ASM "Dump assembly files into build/asm" OFF)
option(MONAD_COMPILER_STATS "Print statistics about the compiler" OFF)
option(MONAD_COMPILER_HOT_PATH_STATS "Print statistics about the vm" OFF)
option(MONAD_GRAPH_EVAL_IREE
       "Build the IREE runtime, graph_eval's IREE kernels and its graph compiler (needs scripts/build_iree.sh)"
       OFF)
option(MONAD_GRAPH_EVAL_HALIDE
       "Build graph_eval's Halide graph compiler (needs scripts/build_halide.sh)"
       OFF)
option(MONAD_GRAPH_EVAL_XLA
       "Build graph_eval's XLA graph compiler (needs scripts/build_xla.sh)"
       OFF)

include(cmake/test.cmake)

# ##############################################################################
# deps
# ##############################################################################

set(THIRD_PARTY_DIR "${PROJECT_SOURCE_DIR}/third_party")

include(cmake/compile_options.cmake)

find_package(Boost REQUIRED COMPONENTS context json CONFIG)
find_package(PkgConfig REQUIRED)
pkg_check_modules(brotli REQUIRED IMPORTED_TARGET libbrotlienc libbrotlidec)
pkg_check_modules(zstd REQUIRED IMPORTED_TARGET libzstd)

# asmjit
set(ASMJIT_STATIC ON)
add_subdirectory(third_party/asmjit)

# AWS-LC, for P256VERIFY. Always static and never re-exported, so that its
# OpenSSL-named API cannot clash with another libcrypto in the same process.
block()
  set(CMAKE_POLICY_DEFAULT_CMP0077 NEW)
  set(BUILD_SHARED_LIBS OFF)
  set(BUILD_TESTING OFF)
  set(BUILD_LIBSSL OFF)
  set(BUILD_TOOL OFF)
  set(DISABLE_GO ON)
  set(DISABLE_PERL ON)
  set(ENABLE_SOURCE_MODIFICATION OFF)
  set(CMAKE_POSITION_INDEPENDENT_CODE ON)
  add_subdirectory(third_party/aws-lc EXCLUDE_FROM_ALL SYSTEM)
endblock()
add_library(aws_lc::crypto ALIAS crypto)
target_link_options(crypto INTERFACE "LINKER:--exclude-libs,libcrypto.a")

# BLAKE3
add_subdirectory(third_party/BLAKE3/c)
set_target_properties(blake3 PROPERTIES C_VISIBILITY_PRESET default)

# blst
set(DOWNLOAD_BLST OFF)
include(cmake/blst.cmake)

# c-kzg-4844
add_subdirectory("third_party/c-kzg-4844-builder")

# cli11
find_package(CLI11 REQUIRED)

# concurrentqueue
add_subdirectory("third_party/concurrentqueue")

# cthash
add_subdirectory("third_party/cthash")

# ethash
# No monad code uses ethash: hashing goes through category/crypto/keccak.h and
# the digest type is monad_hash256 (category/crypto/hash256.h). It is still
# configured because silkpre links ethash::keccak privately. Retiring the
# submodule means finishing the silkpre -> silkpre_vendor migration.
set(ETHASH_TESTING NO)
add_subdirectory("third_party/ethash")
# ethash carries clang::no_sanitize attributes that GCC ignores and warns about.
# Match the narrow, GNU-only form monad_compile_options() uses above.
target_compile_options(
  ethash PRIVATE $<$<CXX_COMPILER_ID:GNU>:-Wno-attributes=clang::no_sanitize>)

# fiber (boost)
# Boost.Fiber's CMakeLists.txt expects granular Boost targets from the
# superproject build. The system-installed Boost only provides Boost::headers
# for header-only libs. Create shim targets so fiber can link them.
foreach(_boost_hdr_lib assert config core intrusive predef smart_ptr algorithm format)
  if(NOT TARGET Boost::${_boost_hdr_lib})
    add_library(boost_${_boost_hdr_lib} INTERFACE)
    target_link_libraries(boost_${_boost_hdr_lib} INTERFACE Boost::headers)
    add_library(Boost::${_boost_hdr_lib} ALIAS boost_${_boost_hdr_lib})
  endif()
endforeach()
add_subdirectory("third_party/fiber" SYSTEM)
# Boost.Fiber triggers warnings under C++23 strict flags.
target_compile_options(boost_fiber PRIVATE -Wno-deprecated-declarations -Wno-conversion)
# Some upstream fiber tests include <boost/bind.hpp>, which emits a #pragma
# message about global-namespace placeholders. It's a raw message (not a
# deprecation warning), so -Wno-* can't suppress it; retain the legacy
# behavior to silence it. The test subdirectory is only traversed under the
# same condition fiber itself uses, so mirror it before querying the targets.
if(BUILD_TESTING AND EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/third_party/fiber/test/CMakeLists.txt")
  get_property(_fiber_test_targets DIRECTORY "third_party/fiber/test"
    PROPERTY BUILDSYSTEM_TARGETS)
  foreach(_t ${_fiber_test_targets})
    target_compile_definitions(${_t} PRIVATE BOOST_BIND_GLOBAL_PLACEHOLDERS)
  endforeach()
endif()

# immer
option(immer_BUILD_TESTS OFF)
option(immer_BUILD_EXAMPLES OFF)
option(immer_BUILD_EXTRAS OFF)
add_subdirectory("third_party/immer" SYSTEM)

# intx
add_subdirectory("third_party/intx")

# evmc: only the test adapter for the OCaml spec VM uses it
set(HUNTER_ENABLED OFF)
add_subdirectory("third_party/evmc" EXCLUDE_FROM_ALL)

# komihash
add_library(komihash INTERFACE)
target_include_directories(komihash INTERFACE "third_party/komihash")

# magic_enum
add_subdirectory("third_party/magic_enum")

# nlohmann_json
add_subdirectory("third_party/nlohmann_json" SYSTEM)

# quill
add_subdirectory("third_party/quill")
# hide warnings from quill
include_directories(SYSTEM ${CMAKE_CURRENT_SOURCE_DIR}/third_party/quill/include)

# silkpre
set(OPTIONAL_BUILD_TESTS OFF)
set(OLD_CMAKE_POLICY_VERSION_MINIMUM "${CMAKE_POLICY_VERSION_MINIMUM}")
set(CMAKE_POLICY_VERSION_MINIMUM "3.5")
add_subdirectory(third_party/silkpre)
set(CMAKE_POLICY_VERSION_MINIMUM "${OLD_CMAKE_POLICY_VERSION_MINIMUM}")
# undo the injection of ccache silkpre/ff does
set_property(GLOBAL PROPERTY RULE_LAUNCH_COMPILE)
set_property(GLOBAL PROPERTY RULE_LAUNCH_LINK)
# libff (pulled in by silkpre) trips several warnings under our flags: unused
# parameters/constants in stubbed-out code, and an uninitialized timespec in its
# profiling clock helper (only flagged once the optimizer runs).
target_compile_options(
  ff
  PRIVATE -Wno-unused-parameter -Wno-unused-const-variable -Wno-uninitialized)

# tbb
find_package(TBB REQUIRED)

# unordered_dense
add_subdirectory("third_party/unordered_dense")

# iree, for graph_eval's IREE kernels and compiled graphs, which the interpreter
# doesn't use, so it's only built with MONAD_GRAPH_EVAL_IREE. The runtime is
# built here. The compiler (LLVM/MLIR) is built out of tree by
# scripts/build_iree.sh, used at build time to AOT-compile kernels and linked
# to compile graphs at run time.
if(MONAD_GRAPH_EVAL_IREE)
  set(IREE_BUILD_COMPILER OFF)
  set(IREE_BUILD_TESTS OFF)
  set(IREE_BUILD_BENCHMARKS OFF)
  set(IREE_BUILD_SAMPLES OFF)
  set(IREE_BUILD_PYTHON_BINDINGS OFF)
  # Third-party warnings under new compilers or sanitizers should not break
  # the monad build
  set(IREE_ENABLE_WERROR_FLAG OFF)
  # Runtime: disable non-CPU backends
  set(IREE_HAL_DRIVER_DEFAULTS OFF)
  set(IREE_HAL_DRIVER_LOCAL_TASK ON)
  set(IREE_HAL_DRIVER_LOCAL_SYNC ON)
  set(IREE_HAL_EXECUTABLE_LOADER_DEFAULTS OFF)
  set(IREE_HAL_EXECUTABLE_LOADER_EMBEDDED_ELF ON)
  add_subdirectory(third_party/iree EXCLUDE_FROM_ALL SYSTEM)

  # Out-of-tree IREE compiler, used to compile graph_eval kernels ahead of time
  set(MONAD_IREE_BUILD_DIR "${PROJECT_SOURCE_DIR}/build-iree"
      CACHE PATH "IREE compiler build directory (see scripts/build_iree.sh)")
  set(MONAD_IREE_COMPILE "${MONAD_IREE_BUILD_DIR}/tools/iree-compile")
  if(NOT EXISTS "${MONAD_IREE_COMPILE}")
    message(FATAL_ERROR
      "${MONAD_IREE_COMPILE} does not exist; run scripts/build_iree.sh or set "
      "MONAD_IREE_BUILD_DIR")
  endif()
  # The kernels run on every node, so this must not be the build machine's CPU
  set(MONAD_IREE_TARGET_CPU "znver4" CACHE STRING
      "LLVM CPU that graph_eval kernels are compiled for")

  # The same compiler as a library, for graph_eval's compiler. It exports the
  # embedding API (iree/compiler/*.h) and the MLIR C API (mlir-c/*.h), which
  # builds graphs. Linked directly: the loader stub
  # (compiler/bindings/c/iree/compiler/loader) dlopens it, but only forwards
  # the ireeCompiler* functions
  add_library(iree_compiler SHARED IMPORTED)
  set_target_properties(
    iree_compiler PROPERTIES IMPORTED_LOCATION
                             "${MONAD_IREE_BUILD_DIR}/lib/libIREECompiler.so")
  target_include_directories(
    iree_compiler SYSTEM
    INTERFACE "${THIRD_PARTY_DIR}/iree/compiler/bindings/c"
              "${THIRD_PARTY_DIR}/iree/third_party/llvm-project/mlir/include"
              # Generated: mlir-c/Dialect/Linalg.h includes
              # mlir/Dialect/Linalg/Passes.capi.h.inc
              "${MONAD_IREE_BUILD_DIR}/llvm-project/tools/mlir/include")
endif()

# halide, for graph_eval's Halide graph compiler, which the interpreter doesn't
# use, so it's only built with MONAD_GRAPH_EVAL_HALIDE. libHalide.so is both
# the compiler and the runtime that compiled graphs link, so nothing is built
# here: scripts/build_halide.sh builds it out of tree, against the system's
# LLVM, whose libLLVM.so it also needs at run time
if(MONAD_GRAPH_EVAL_HALIDE)
  set(MONAD_HALIDE_BUILD_DIR "${PROJECT_SOURCE_DIR}/build-halide"
      CACHE PATH "Halide build directory (see scripts/build_halide.sh)")
  set(MONAD_HALIDE_LIBRARY "${MONAD_HALIDE_BUILD_DIR}/src/libHalide.so")
  if(NOT EXISTS "${MONAD_HALIDE_LIBRARY}")
    message(FATAL_ERROR
      "${MONAD_HALIDE_LIBRARY} does not exist; run scripts/build_halide.sh or "
      "set MONAD_HALIDE_BUILD_DIR")
  endif()
  add_library(halide SHARED IMPORTED)
  set_target_properties(halide PROPERTIES IMPORTED_LOCATION
                                          "${MONAD_HALIDE_LIBRARY}")
  # SYSTEM: Halide.h doesn't build with monad's warnings as errors
  target_include_directories(halide SYSTEM
                             INTERFACE "${MONAD_HALIDE_BUILD_DIR}/include")
endif()

# monad_xla, for graph_eval's XLA graph compiler, which the interpreter doesn't
# use, so it's only built with MONAD_GRAPH_EVAL_XLA. libmonad_xla.so holds
# XLA's CPU compiler and runtime behind a C API, whose header is in
# category/execution/monad/graph_eval/xla/monad_xla, so nothing is built
# here: scripts/build_xla.sh builds it out of tree, with Bazel
if(MONAD_GRAPH_EVAL_XLA)
  set(MONAD_XLA_BUILD_DIR "${PROJECT_SOURCE_DIR}/build-xla"
      CACHE PATH "XLA build directory (see scripts/build_xla.sh)")
  set(MONAD_XLA_LIBRARY "${MONAD_XLA_BUILD_DIR}/libmonad_xla.so")
  if(NOT EXISTS "${MONAD_XLA_LIBRARY}")
    message(FATAL_ERROR
      "${MONAD_XLA_LIBRARY} does not exist; run scripts/build_xla.sh or set "
      "MONAD_XLA_BUILD_DIR")
  endif()
  add_library(monad_xla SHARED IMPORTED)
  set_target_properties(monad_xla PROPERTIES IMPORTED_LOCATION
                                             "${MONAD_XLA_LIBRARY}")
endif()

# ##############################################################################
# unit tests
# ##############################################################################

set(TEST_DATA_DIR "${PROJECT_SOURCE_DIR}/test")
set(VM_DATA_DIR "${PROJECT_SOURCE_DIR}/test/vm/data")
configure_file(cmake/test_resource_data.h.in test/test_resource_data.h @ONLY)

set(TOP_CURRENT_BINARY_DIR "${CMAKE_CURRENT_BINARY_DIR}")
function(monad_add_test target)
  cmake_parse_arguments(AT "NO_CUSTOM_MAIN" "" "PROPERTIES" ${ARGN})
  # Exactly one main provider per branch: gtest's main for NO_CUSTOM_MAIN,
  # otherwise monad_gtest_main. Linking both would make the resolution of
  # main order-dependent between the two archives.
  if(AT_NO_CUSTOM_MAIN)
    add_executable(${target} ${AT_UNPARSED_ARGUMENTS})
    target_link_libraries(${target} GTest::Main)
  else()
    add_executable(${target} ${AT_UNPARSED_ARGUMENTS})
    target_include_directories(
      ${target}
      PRIVATE "${CMAKE_CURRENT_FUNCTION_LIST_DIR}/test/unit/common/include")
    target_link_libraries(${target} monad_gtest_main)
  endif()
  monad_compile_options(${target})
  target_compile_options(${target} PUBLIC "-Wno-missing-field-initializers"
  )# TODO
  target_include_directories(${target} PRIVATE "${TOP_CURRENT_BINARY_DIR}/test")
  target_link_libraries(${target} monad_execution GTest::GTest)
  gtest_discover_tests(
    ${target} DISCOVERY_MODE PRE_TEST
    PROPERTIES ENVIRONMENT ASAN_OPTIONS=abort_on_error=1 ENVIRONMENT
               UBSAN_OPTIONS=halt_on_error=1,print_stacktrace=1 ENVIRONMENT
               TSAN_OPTIONS=external_symbolizer_path=/usr/bin/llvm-symbolizer
               ${AT_PROPERTIES})
endfunction()

function(monad_add_test_folder target)
  cmake_parse_arguments(ATF "" "" "EXCLUDE" ${ARGN})
  file(GLOB_RECURSE test_files CONFIGURE_DEPENDS ${target}/test_*.cpp
       ${target}/*_test.cpp)
  if(ATF_EXCLUDE)
    list(REMOVE_ITEM test_files ${ATF_EXCLUDE})
  endif()
  foreach(test_file ${test_files})
    get_filename_component(test_name ${test_file} NAME_WLE)
    monad_add_test(${test_name} ${test_file})
  endforeach()
endfunction()

function(monad_add_test_death target)
  cmake_parse_arguments(ADD_DEATH_TEST "" "FAIL_REGEX"
                        "SOURCES;LINK_LIBRARIES;TEST_PROPERTIES" ${ARGN})
  if(NOT ADD_DEATH_TEST_FAIL_REGEX)
    message(FATAL_ERROR "FATAL: FAIL_REGEX is mandatory")
  endif()
  add_executable(${target} ${ADD_DEATH_TEST_SOURCES})
  monad_compile_options(${target})
  target_link_libraries(${target} PUBLIC GTest::gtest_main
                                         ${ADD_DEATH_TEST_LINK_LIBRARIES})
  add_test(NAME "${PROJECT_NAME}/${target}" COMMAND ${CMAKE_COMMAND} -E env
                                                    $<TARGET_FILE:${target}>)
  set_tests_properties(
    "${PROJECT_NAME}/${target}"
    PROPERTIES PASS_REGULAR_EXPRESSION
               "${ADD_DEATH_TEST_FAIL_REGEX}"
               ${ADD_DEATH_TEST_TEST_PROPERTIES}
               ENVIRONMENT
               ASAN_OPTIONS=abort_on_error=1
               ENVIRONMENT
               UBSAN_OPTIONS=halt_on_error=1,print_stacktrace=1
               ENVIRONMENT
               TSAN_OPTIONS=external_symbolizer_path=/usr/bin/llvm-symbolizer)
endfunction()

# ##############################################################################
# version
# ##############################################################################

# Embedded in --help output of the C++ binaries. Honors a build-time override
# (e.g. set by CI) so containerized builds without a .git directory can still
# stamp the binary.
if(DEFINED ENV{GIT_COMMIT_HASH})
  set(GIT_COMMIT_HASH $ENV{GIT_COMMIT_HASH})
else()
  execute_process(
    COMMAND git rev-parse HEAD
    WORKING_DIRECTORY ${CMAKE_SOURCE_DIR}
    OUTPUT_VARIABLE GIT_COMMIT_HASH
    OUTPUT_STRIP_TRAILING_WHITESPACE)
endif()

# ##############################################################################
# libs
# ##############################################################################

add_subdirectory("category/async")
# crypto before core: monad_core links monad_crypto for keccak256()
add_subdirectory("category/crypto")
add_subdirectory("category/core")
add_subdirectory("category/mpt")
add_subdirectory("category/event")
add_subdirectory("category/execution")
add_subdirectory("category/execution/domain")
add_subdirectory("category/rpc")
add_subdirectory("category/statesync")
add_subdirectory("category/vm")

# Assemble all the object libraries into complete monad runtime library,
# monad_execution
add_library(monad_execution)
target_link_libraries(
  monad_execution
  PUBLIC monad_core
         monad_async
         monad_trie
         monad_execution_ethereum
         monad_execution_native
         monad_execution_runloop
         monad_precompiles
         monad_rpc
         monad_statesync
         monad-vm
         monad-vm-compiler
         monad-vm-evm
         monad-vm-interpreter
         monad-vm-runtime
         monad-vm-utils)

include(cmake/c_headers.cmake)

# ##############################################################################
# cmds
# ##############################################################################

add_subdirectory(${PROJECT_SOURCE_DIR}/cmd)

# ##############################################################################
# unit tests
# ##############################################################################

add_subdirectory(${PROJECT_SOURCE_DIR}/test/utils)
add_subdirectory(${PROJECT_SOURCE_DIR}/test/ethereum_test)
add_subdirectory(${PROJECT_SOURCE_DIR}/test/unit/common)
add_subdirectory(${PROJECT_SOURCE_DIR}/test/vm)

# ##############################################################################
# utilities
# ##############################################################################

if(UTILS_CLANG_TIDY_AUTO_CONST)
  add_subdirectory(${PROJECT_SOURCE_DIR}/utils)
endif()

add_subdirectory(${PROJECT_SOURCE_DIR}/zkvm/guest)
