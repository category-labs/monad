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

include(CheckCXXSourceCompiles)
include(CheckCXXSourceRuns)
include(CheckCXXSymbolExists)

project(monad_core LANGUAGES C CXX ASM)

option(CMAKE_EXPORT_COMPILE_COMMANDS ON)

option(MONAD_CORE_FORCE_DEBUG_ASSERT
       "Enable MONAD_DEBUG_ASSERT in any build mode" OFF)

# ##############################################################################
# deps
# ##############################################################################

include("cmake/find_our_dependency.cmake")

find_package(
  Boost CONFIG REQUIRED
  COMPONENTS context stacktrace_basic
  OPTIONAL_COMPONENTS stacktrace_backtrace)

function(check_if_boost_fiber_needs_ucontext_macro)
  set(prog
      "#include <boost/context/fiber.hpp>\nint main(void){\n::boost::context::fiber foo;\nreturn 0;\n}"
  )
  set(CMAKE_REQUIRED_LIBRARIES "Boost::context")
  check_cxx_source_runs("${prog}" BOOST_FIBER_LINKS_WITHOUT_ADDITIONAL_MACROS)
  if(NOT BOOST_FIBER_LINKS_WITHOUT_ADDITIONAL_MACROS)
    set(CMAKE_REQUIRED_DEFINITIONS "-DBOOST_USE_UCONTEXT=1")
    check_cxx_source_runs("${prog}"
                          BOOST_FIBER_LINKS_WITH_BOOST_USE_UCONTEXT_MACRO)
    if(BOOST_FIBER_LINKS_WITH_BOOST_USE_UCONTEXT_MACRO)
      get_target_property(var Boost::context INTERFACE_COMPILE_DEFINITIONS)
      list(APPEND var "-DBOOST_USE_UCONTEXT=1")
      set_target_properties(Boost::context
                            PROPERTIES INTERFACE_COMPILE_DEFINITIONS "${var}")
    else()
      message(
        FATAL_ERROR
          "FATAL: Boost.Context needs additional help to link, and I need to be taught what"
      )
    endif()
  endif()
  # Boost.Context only annotates fiber switches for ASAN and TSAN in its
  # ucontext backend.
  check_cxx_source_compiles("
  #if defined(__SANITIZE_ADDRESS__)
  #elif defined(__has_feature)
  #  if !__has_feature(address_sanitizer)
  #    error
  #  endif
  #else
  #  error
  #endif
  int main() { return 0; }" MONAD_HAVE_ASAN)
  check_cxx_source_compiles("
  #if defined(__SANITIZE_THREAD__)
  #elif defined(__has_feature)
  #  if !__has_feature(thread_sanitizer)
  #    error
  #  endif
  #else
  #  error
  #endif
  int main() { return 0; }" MONAD_HAVE_TSAN)
  if(MONAD_HAVE_ASAN)
    set_property(
      TARGET Boost::context
      APPEND
      PROPERTY INTERFACE_COMPILE_DEFINITIONS BOOST_USE_ASAN BOOST_USE_UCONTEXT)
    target_sources(boost_fiber PRIVATE fiber/boost_context_ucontext.cpp)
  elseif(MONAD_HAVE_TSAN)
    set_property(
      TARGET Boost::context
      APPEND
      PROPERTY INTERFACE_COMPILE_DEFINITIONS BOOST_USE_TSAN BOOST_USE_UCONTEXT)
    target_sources(boost_fiber PRIVATE fiber/boost_context_ucontext.cpp)
  endif()
endfunction()
check_if_boost_fiber_needs_ucontext_macro()

# ##############################################################################
# libs
# ##############################################################################

add_library(
  monad_core OBJECT
  # config
  "config.hpp"
  # core
  "address.h"
  "address.hpp"
  "asan.h"
  "assert.c"
  "assert.h"
  "assume.h"
  "backtrace.cpp"
  "backtrace.hpp"
  "basic_formatter.hpp"
  "blake3.hpp"
  "byte_string.hpp"
  "bytes.hpp"
  "bytes32.h"
  "bytes_hash_compare.hpp"
  "cases.hpp"
  "checked_math.cpp"
  "checked_math.hpp"
  "cleanup.h"
  "cleanup.c"
  "cpu_features.cpp"
  "cpu_features.hpp"
  "cpu_relax.h"
  "endian.hpp"
  "format_err.c"
  "format_err.h"
  "hash.hpp"
  "hex.cpp"
  "hex.hpp"
  "int.hpp"
  "is_specialization_of.hpp"
  "keccak.hpp"
  "likely.h"
  "log.cpp"
  "log.hpp"
  "log_ffi.cpp"
  "log_ffi.h"
  "math.hpp"
  "monad_exception.cpp"
  "monad_exception.hpp"
  "nibble.h"
  "path_util.c"
  "path_util.h"
  "result.hpp"
  "seeded_fast_hash.cpp"
  "seeded_fast_hash.hpp"
  "size_of.hpp"
  "small_prng.hpp"
  "spinlock.h"
  "srcloc.h"
  "thread_idle.cpp"
  "thread_idle.hpp"
  "thread_local.h"
  "throw.hpp"
  "tl_tid.c"
  "tl_tid.h"
  "detail/start_lifetime_as_polyfill.hpp"
  "lru/lru_cache.hpp"
  "lru/static_lru_cache.hpp"
  "mem/batch_mem_pool.hpp"
  "synchronization/spin_lock.hpp"
  # cli
  "cli/help_formatter.cpp"
  "cli/help_formatter.hpp"
  # event
  "event/event_iterator.h"
  "event/event_iterator_inline.h"
  "event/event_metadata.h"
  "event/event_recorder.cpp"
  "event/event_recorder.h"
  "event/event_recorder.hpp"
  "event/event_recorder_inline.h"
  "event/event_ring.c"
  "event/event_ring.h"
  "event/event_ring_util.c"
  "event/event_ring_util.h"
  "event/owned_event_ring.cpp"
  "event/owned_event_ring.hpp"
  "event/test_event_ctypes.h"
  "event/test_event_ctypes_metadata.c"
  # fiber
  "fiber/config.hpp"
  "fiber/fiber_group.cpp"
  "fiber/fiber_group.hpp"
  "fiber/fiber_thread_pool.cpp"
  "fiber/fiber_thread_pool.hpp"
  "fiber/priority_algorithm.cpp"
  "fiber/priority_algorithm.hpp"
  "fiber/priority_pool.cpp"
  "fiber/priority_pool.hpp"
  "fiber/priority_properties.hpp"
  "fiber/priority_queue.cpp"
  "fiber/priority_queue.hpp"
  "fiber/priority_task.hpp"
  # io
  "io/buffer_pool.cpp"
  "io/buffer_pool.hpp"
  "io/config.hpp"
  # mem
  "mem/align.h"
  # rlp
  "rlp/config.hpp"
  "rlp/decode_error.cpp"
  "rlp/decode_error.hpp"
  "rlp/encode.hpp"
  # runtime
  "runtime/bit.hpp"
  "runtime/non_temporal_memory.hpp"
  "runtime/uint256.hpp"
  "runtime/uint256/intrinsics.hpp"
  "runtime/uint256/operations.hpp"
  "runtime/uint256/operations_impl.hpp"
  "runtime/uint256/portable.hpp"
  "runtime/uint256/types.hpp"
  "runtime/unaligned.hpp"
  # test
  "test_util/gtest_signal_stacktrace_printer.hpp"
  # util
  "util/stopwatch.hpp")

if(${CMAKE_SYSTEM_NAME} MATCHES "Linux")
  # Append Linux-specific implementation files
  target_sources(
    monad_core
    PRIVATE # core
            "cpuset.c"
            "cpuset.h"
            # event
            "event/event_ring_util_linux.c"
            # io
            "io/buffers.cpp"
            "io/buffers.hpp"
            "io/ring.hpp"
            "io/ring.cpp"
            # mem
            "mem/huge_mem.hpp"
            "mem/huge_mem.cpp"
            "mem/hugetlb_path.c"
            "mem/hugetlb_path.h"
            # procfs
            "procfs/statm.c"
            "procfs/statm.h")
endif()

monad_compile_options(monad_core)
target_include_directories(monad_core PUBLIC ${CATEGORY_MAIN_DIR})
target_include_directories(monad_core SYSTEM BEFORE
                           PUBLIC "${THIRD_PARTY_DIR}/fiber/include")
if(COMMAND monad_target_include_boost_outcome_status_code_overlay)
  monad_target_include_boost_outcome_status_code_overlay(monad_core)
endif()

if(MONAD_CORE_FORCE_DEBUG_ASSERT)
  target_compile_definitions(monad_core PUBLIC "MONAD_CORE_FORCE_DEBUG_ASSERT")
endif()

target_compile_definitions(monad_core PRIVATE "BOOST_STACKTRACE_LINK=1")
if(TARGET Boost::stacktrace_backtrace)
  target_compile_definitions(monad_core
                             PRIVATE BOOST_STACKTRACE_USE_BACKTRACE=1)
  target_link_libraries(monad_core PRIVATE Boost::stacktrace_backtrace)
else()
  message(WARNING "using suboptimal basic backtrace library")
  target_link_libraries(monad_core PRIVATE Boost::stacktrace_basic)
endif()

target_link_libraries(monad_core PUBLIC Boost::fiber TBB::tbb)
target_link_libraries(monad_core PUBLIC CLI11::CLI11)
target_link_libraries(monad_core PUBLIC komihash)
target_link_libraries(monad_core PUBLIC blake3)
target_link_libraries(monad_core PUBLIC monad_crypto)
target_link_libraries(monad_core PUBLIC quill)
target_link_libraries(monad_core PUBLIC unordered_dense)
target_link_libraries(monad_core PUBLIC PkgConfig::zstd)
if(${CMAKE_SYSTEM_NAME} MATCHES "Linux")
  target_link_libraries(monad_core PUBLIC uring)
endif()

add_library(
  monad_core_disas STATIC
  # core
  "math_disas.cpp" "spinlock_disas.c"
  # rlp
  "rlp/encode_disas.cpp")
monad_compile_options(monad_core_disas)
target_link_libraries(monad_core_disas PUBLIC monad_core)

# ##############################################################################
# tests
# ##############################################################################

monad_add_test_folder("${CMAKE_CURRENT_SOURCE_DIR}"
  EXCLUDE "${CMAKE_CURRENT_SOURCE_DIR}/log_ffi_test.cpp"
          "${CMAKE_CURRENT_SOURCE_DIR}/event/event_recorder_test.cpp"
          "${CMAKE_CURRENT_SOURCE_DIR}/fiber/priority_pool_test.cpp"
          "${CMAKE_CURRENT_SOURCE_DIR}/fiber/fiber_thread_pool_idle_test.cpp")

# log_ffi_test needs default gtest main — incompatible with monad test
# environment which pre-initializes logging
monad_add_test(log_ffi_test NO_CUSTOM_MAIN log_ffi_test.cpp)
monad_add_test(event_recorder_test event/event_recorder_test.cpp
  PROPERTIES RUN_SERIAL TRUE)
monad_add_test(priority_pool_test fiber/priority_pool_test.cpp
  PROPERTIES RUN_SERIAL TRUE)
monad_add_test(fiber_thread_pool_idle_test fiber/fiber_thread_pool_idle_test.cpp
  PROPERTIES RUN_SERIAL TRUE)
target_compile_definitions(event_reader_extra_test PRIVATE "TEST_DATA_DIR=\"${TEST_DATA_DIR}\"")
