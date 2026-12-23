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

include(ExternalProject)

# Directory of pre-downloaded fixture tarballs. The CI Docker image fills it
# from the `test_fixtures` stage of docker/Dockerfile, so the build does not
# have to fetch the (large) tarballs from GitHub on every run. Tarballs that
# are missing from it are downloaded instead; a tarball whose hash does not
# match is an error, as it means docker/Dockerfile is out of sync with this
# file.
set(MONAD_TEST_FIXTURES_DIR
    "$ENV{MONAD_TEST_FIXTURES_DIR}"
    CACHE PATH "Directory of pre-downloaded spec test fixture tarballs")

# The URLs, hashes and FILENAMEs here are mirrored in the `test_fixtures` stage
# of docker/Dockerfile; update both together.
#
# FILENAME names the tarball in MONAD_TEST_FIXTURES_DIR, for releases whose
# asset name is too generic to cache under. MEMBERS lists the tarball paths to
# extract, top-level directory included; the rest of the tarball is skipped.
function(add_test_fixtures name url sha256)
  cmake_parse_arguments(ARG "" "FILENAME" "MEMBERS" ${ARGN})
  if(ARG_FILENAME)
    set(filename "${ARG_FILENAME}")
  else()
    get_filename_component(filename "${url}" NAME)
  endif()
  set(cached "${MONAD_TEST_FIXTURES_DIR}/${filename}")
  if(MONAD_TEST_FIXTURES_DIR AND EXISTS "${cached}")
    file(SHA256 "${cached}" cached_sha256)
    if(cached_sha256 STREQUAL sha256)
      set(url "${cached}")
    else()
      message(FATAL_ERROR
        "${cached} has SHA256 ${cached_sha256}, expected ${sha256}. "
        "Update the `test_fixtures` stage of docker/Dockerfile to match "
        "${url}, or remove the stale tarball from MONAD_TEST_FIXTURES_DIR.")
    endif()
  endif()

  if(ARG_MEMBERS)
    set(no_extract DOWNLOAD_NO_EXTRACT TRUE)
    # ExternalProject's extract step, skipped here, is what clears <SOURCE_DIR>
    # when the tarball changes; clear it before extracting instead.
    set(build_command
        ${CMAKE_COMMAND} -E rm -rf <SOURCE_DIR>
        COMMAND ${CMAKE_COMMAND} -E make_directory <SOURCE_DIR>
        COMMAND tar -xzf <DOWNLOADED_FILE> -C <SOURCE_DIR> --strip-components=1
                ${ARG_MEMBERS})
  else()
    set(no_extract)
    set(build_command ${CMAKE_COMMAND} -E true)
  endif()

  ExternalProject_Add(
    ${name}
    URL "${url}"
    URL_HASH "SHA256=${sha256}"
    DOWNLOAD_NAME "${filename}"
    PREFIX ${CMAKE_BINARY_DIR}
    ${no_extract}
    CONFIGURE_COMMAND ""
    BUILD_COMMAND ${build_command}
    INSTALL_COMMAND ""
    LOG_DOWNLOAD ON)
endfunction()

# Upstream spec test fixtures are released from ethereum/execution-specs as
# `tests@vX.Y.Z` (ethereum/execution-spec-tests is archived). Only the
# blockchain and transaction tests are extracted; the other formats are unused
# here.
add_test_fixtures(
  ExecutionSpecTestFixtures
  "https://github.com/ethereum/execution-specs/releases/download/tests@v21.0.3/fixtures.tar.gz"
  46bd48fb71a23da084218fe856fe442ab0c8d00c85c1c1aead0d2a965804fd24
  FILENAME execution-specs-tests-v21.0.3.tar.gz
  MEMBERS fixtures/blockchain_tests fixtures/transaction_tests)

add_test_fixtures(
  MonadSpecTestFixtures
  "https://github.com/monad-developers/execution-specs/releases/download/tests-monad@v1.3.0/fixtures_monad.tar.gz"
  a19da286fec086ecd82ce06057e0afa3219d4f28bc1e07a3adffad2e1bd4757e)

add_executable(monad-ethereum-test)
target_link_libraries(monad-ethereum-test PRIVATE GTest::gtest monad-test-utils)
target_sources(
  monad-ethereum-test
  PRIVATE include/blockchain_test.hpp
          include/event.hpp
          include/revision_map.hpp
          include/transaction_test.hpp
          src/blockchain_test.cpp
          src/event.cpp
          src/main.cpp
          src/transaction_test.cpp)

target_include_directories(
  monad-ethereum-test PUBLIC ${CATEGORY_MAIN_DIR})
target_include_directories(
  monad-ethereum-test PUBLIC ${PROJECT_SOURCE_DIR}/test/ethereum_test/include)
target_include_directories(
  monad-ethereum-test PUBLIC ${PROJECT_SOURCE_DIR}/test/unit/common/include)
target_include_directories(monad-ethereum-test
                           PRIVATE "${TOP_CURRENT_BINARY_DIR}/test")
monad_compile_options(monad-ethereum-test)

target_link_libraries(monad-ethereum-test PRIVATE monad_unit_test_common)

# Shard the long spec suites and start them first so ctest -j keeps every core
# busy.
set(ETHEREUM_TEST_SHARDS 4)

function(add_sharded_test name)
  math(EXPR last_shard "${ETHEREUM_TEST_SHARDS} - 1")
  foreach(shard RANGE ${last_shard})
    add_test(NAME ${name}_${shard} ${ARGN})
    set_tests_properties(
      ${name}_${shard}
      PROPERTIES
        COST 1000
        ENVIRONMENT
        "GTEST_TOTAL_SHARDS=${ETHEREUM_TEST_SHARDS};GTEST_SHARD_INDEX=${shard};ASAN_OPTIONS=abort_on_error=1;UBSAN_OPTIONS=halt_on_error=1,print_stacktrace=1;TSAN_OPTIONS=external_symbolizer_path=/usr/bin/llvm-symbolizer"
    )
  endforeach()
endfunction()

function(add_ethereum_test)
  set(ONE_VALUE_ARGS FORK)
  cmake_parse_arguments(ADD_ETHEREUM_TEST "" "${ONE_VALUE_ARGS}" "" ${ARGN})

  set(EXCLUSION_FILE
      "${CMAKE_CURRENT_SOURCE_DIR}/exclude/${ADD_ETHEREUM_TEST_FORK}.cmake")
  include(${EXCLUSION_FILE})
  set(TESTS_EXCLUDED "${ADD_ETHEREUM_TEST_FORK}_excluded_tests")

  list(JOIN ${TESTS_EXCLUDED} ":" TESTS_EXCLUDED)
  set(FILTER "-:${TESTS_EXCLUDED}")

  add_sharded_test(${ADD_ETHEREUM_TEST_FORK}_monad_ethereum_test
                   COMMAND monad-ethereum-test --fork ${ADD_ETHEREUM_TEST_FORK}
                           --record-exec-events --gtest_filter=${FILTER})
endfunction()

function(add_monad_test)
  set(ONE_VALUE_ARGS FORK)
  cmake_parse_arguments(ADD_MONAD_TEST "" "${ONE_VALUE_ARGS}" "" ${ARGN})

  set(EXCLUSION_FILE
      "${CMAKE_CURRENT_SOURCE_DIR}/exclude/${ADD_MONAD_TEST_FORK}.cmake")
  include(${EXCLUSION_FILE})
  set(TESTS_EXCLUDED "${ADD_MONAD_TEST_FORK}_excluded_tests")

  list(JOIN ${TESTS_EXCLUDED} ":" TESTS_EXCLUDED)
  set(FILTER "-:${TESTS_EXCLUDED}")

  add_sharded_test(${ADD_MONAD_TEST_FORK}_monad_ethereum_test
                   COMMAND monad-ethereum-test --fork ${ADD_MONAD_TEST_FORK}
                          # TODO: not ready yet
                          #  --record-exec-events
                           --blockchain-tests ${CMAKE_BINARY_DIR}/src/MonadSpecTestFixtures/blockchain_tests
                           --gtest_filter=${FILTER})
endfunction()

add_monad_test(FORK MONAD_EIGHT)
add_monad_test(FORK MONAD_NINE)
add_monad_test(FORK MONAD_TEN)

add_monad_test(FORK MONAD_NEXT_AMSTERDAM)

add_ethereum_test(FORK berlin)
add_ethereum_test(FORK london)
add_ethereum_test(FORK paris)
add_ethereum_test(FORK shanghai)
add_ethereum_test(FORK cancun)
add_ethereum_test(FORK prague)
add_ethereum_test(FORK osaka)
