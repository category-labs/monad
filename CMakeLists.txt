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
option(MONAD_HARDENING "Build with hardening runtime checks" ON)

find_program(CCACHE_EXECUTABLE ccache)
if(CCACHE_EXECUTABLE)
  set(MONAD_CCACHE_DEFAULT ON)
else()
  set(MONAD_CCACHE_DEFAULT OFF)
endif()
option(MONAD_CCACHE "Compile via ccache" ${MONAD_CCACHE_DEFAULT})

if(MONAD_CCACHE)
  if(NOT CCACHE_EXECUTABLE)
    message(FATAL_ERROR "MONAD_CCACHE is ON but ccache was not found")
  endif()
  if(NOT CMAKE_C_COMPILER_LAUNCHER)
    set(CMAKE_C_COMPILER_LAUNCHER "${CCACHE_EXECUTABLE}")
  endif()
  if(NOT CMAKE_CXX_COMPILER_LAUNCHER)
    set(CMAKE_CXX_COMPILER_LAUNCHER "${CCACHE_EXECUTABLE}")
  endif()
  # Make __FILE__ and debug info checkout-relative so that object files are
  # byte-identical no matter which checkout (main tree or worktree) compiled
  # them, allowing ccache hits to be shared between checkouts. ccache excludes
  # -f*-prefix-map options from its hash, so the per-checkout flag value does
  # not itself cause misses.
  add_compile_options("-ffile-prefix-map=${PROJECT_SOURCE_DIR}=."
                      "-ffile-prefix-map=${CMAKE_BINARY_DIR}=.")
endif()

include(cmake/test.cmake)

# ##############################################################################
# deps
# ##############################################################################

set(THIRD_PARTY_DIR "${PROJECT_SOURCE_DIR}/third_party")

include(cmake/compile_options.cmake)

# Clang's -fsanitize=undefined includes -fsanitize=function, which reads a type
# signature from the 8 bytes before the target of every indirect call. Code
# emitted by the VM compiler and libffi trampolines (the OCaml spec VM's
# callbacks in the compiler tests and fuzzer) have none, and when the target
# starts a page with nothing readable before it, the check itself faults.
# GCC has no such check.
if(CMAKE_CXX_COMPILER_ID STREQUAL "Clang" AND CMAKE_CXX_FLAGS MATCHES
                                                "-fsanitize=undefined")
  add_compile_options(-fno-sanitize=function)
endif()

find_package(Boost REQUIRED COMPONENTS context json CONFIG)
find_package(PkgConfig REQUIRED)
pkg_check_modules(brotli REQUIRED IMPORTED_TARGET libbrotlienc libbrotlidec)
pkg_check_modules(zstd REQUIRED IMPORTED_TARGET libzstd)

# asmjit
set(ASMJIT_STATIC ON)
add_subdirectory(third_party/asmjit)

# AWS-LC, for P256VERIFY. Always static and global symbols are exported with
# an AWS_ prefix, so that its OpenSSL-named API cannot clash with another
# libcrypto in the same process.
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
  set(CMAKE_C_ARCHIVE_FINISH
      "sh ${CMAKE_CURRENT_SOURCE_DIR}/cmake/prefix_symbols.sh ${CMAKE_NM} ${CMAKE_OBJCOPY} <TARGET> AWS"
      "<CMAKE_RANLIB> <TARGET>")
  add_subdirectory(third_party/aws-lc EXCLUDE_FROM_ALL SYSTEM)
endblock()
# Override the OUTPUT_NAME aws-lc sets; if we link libmonad_execution
# statically (e.g., from Rust) we'll need to specify this library again on the
# final link line, and don't want it accidentally finding the system libcrypto
set_target_properties(crypto PROPERTIES OUTPUT_NAME aws_lc_crypto)
add_library(aws_lc::crypto ALIAS crypto)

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
# immer allocates nodes smaller than their type which trips UBSAN's object-size check.
target_compile_options(
  immer
  INTERFACE
    "$<$<CXX_COMPILER_ID:Clang>:-fsanitize-ignorelist=${PROJECT_SOURCE_DIR}/category/core/toolchains/ubsan-immer.ignorelist>"
)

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
    "ASAN_OPTIONS=abort_on_error=1;UBSAN_OPTIONS=halt_on_error=1,print_stacktrace=1;TSAN_OPTIONS=external_symbolizer_path=/usr/bin/llvm-symbolizer")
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

if(BUILD_SHARED_LIBS)
  target_link_options(monad_execution PRIVATE LINKER:-z,defs)
endif()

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
