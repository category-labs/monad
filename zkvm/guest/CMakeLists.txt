# Copyright (C) 2025-26 Category Labs, Inc.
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

# The monad zkVM guest library. The guest sources proper live in the
# monad-zkvm-guest OBJECT library, defined once at the bottom of this file
# and consumed by both modes:
#
# 1. Cross-compile (RISC-V): invoked standalone as the top-level CMake
#    project (via `cmake -S zkvm/guest ...`, typically from the build-support
#    crate). The caller sets MONAD_ZKVM_GUEST_TARGET to a backend suffix
#    (currently only zisk), which selects backend-specific flags and names
#    the resulting archive (monad-zkvm-guest-<suffix>). This file drives the
#    full bare-metal build and bundles everything, monad-zkvm-guest included,
#    into a single STATIC archive.
#
# 2. Host x86: invoked from the root host CMakeLists.txt via
#    add_subdirectory(zkvm/guest). MONAD_ZKVM_GUEST_TARGET is not set;
#    this file defines the monad-zkvm-x86-test-runner executable, the
#    guest pipeline on the host, and the guest state's unit tests. The
#    runner compiles the execution sources a second time, so it is left
#    out of the default build: build it by name.

cmake_minimum_required(VERSION 3.30)

# ---- Shared by both modes ----

# monad_zkvm_drop_sources and monad_zkvm_drop_libraries.
include("${CMAKE_CURRENT_SOURCE_DIR}/../../cmake/zkvm.cmake")

# Execution sources the guest does not compile: host-only paths, and the native
# State stack that zkvm/state/ replaces.
set(MONAD_ZKVM_DROPPED_EXECUTION_SOURCES
    "dispatch_transaction.cpp"
    "execute_block.cpp"
    "execute_block_header.cpp"
    "execute_transaction.cpp"
    "block_db.cpp"
    "block_hash_buffer/util.cpp"
    "block_hash_history_impl.cpp"
    "db_snapshot.cpp"
    "db_snapshot_filesystem.cpp"
    "file_db.cpp"
    "trie_db.cpp"
    "db/util.cpp"
    "db/commit_builder.cpp"
    "ecrecover/impl.cpp"
    "exec_event_ctypes_metadata.c"
    "exec_event_recorder.cpp"
    "record_block_events.cpp"
    "record_consensus_events.cpp"
    "record_txn_events.cpp"
    "state2/block_state.cpp"
    "state3/account_state.cpp"
    "state3/state.cpp"
    "state_machine_init.cpp"
    "trace/event_trace.cpp"
    "trace/call_frame.cpp"
    "trace/call_tracer.cpp"
    "trace/state_tracer.cpp"
    "trace/rlp/call_frame_rlp.cpp"
    "genesis_state.cpp"
    "hive_net.cpp"
)

# Puts the shadow headers (guest State, no-op tracers and event records) first
# on the include path and defines MONAD_ZKVM_GUEST, without which the shadow
# state3/state.hpp refuses to compile.
function(monad_zkvm_guest_pipeline target)
    target_include_directories(${target}
        BEFORE PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}/shadow")
    target_compile_definitions(${target} PRIVATE MONAD_ZKVM_GUEST)
endfunction()

if(DEFINED MONAD_ZKVM_GUEST_TARGET)
    # ---- Cross-compile mode ----

    project(monad-zkvm-guest LANGUAGES C CXX ASM)

    if(NOT MONAD_ZKVM_GUEST_TARGET MATCHES "^(zisk)$")
        message(FATAL_ERROR
            "MONAD_ZKVM_GUEST_TARGET must be 'zisk', got "
            "'${MONAD_ZKVM_GUEST_TARGET}'")
    endif()
    if(MONAD_COMPILER_TESTING)
        message(FATAL_ERROR
            "MONAD_COMPILER_TESTING is not supported in zkVM builds")
    endif()

    # The riscv64-elf toolchain file specifies these as CMAKE_*_FLAGS_INIT,
    # but cmake-rs (driving this cmake invocation from build.rs) overrides
    # CMAKE_*_FLAGS with cc-rs's target-arch flags only — dropping the
    # bare-metal / C++ABI knobs. Append them here so they're applied
    # regardless of who set the initial flags.
    string(APPEND CMAKE_C_FLAGS
        " -mcmodel=medany -nostartfiles -nostdlib")
    string(APPEND CMAKE_CXX_FLAGS
        " -mcmodel=medany -nostartfiles -nostdlib++ -fno-exceptions -fno-rtti")

    # ZisK supports Zba/Zbb/Zbs/Zbkb.
    # The fixed-address guest needs no PIC/GOT indirections.
    # -mtune=size favors direct unaligned word accesses over byte-wise loads.
    # The interpreter keeps -mtune=generic-ooo, which runs fewer steps in its
    # PUSH and DIV handlers.
    #
    # Append after cmake-rs's flags: the last -march wins.
    if(MONAD_ZKVM_GUEST_TARGET STREQUAL "zisk")
        set(_zisk_march "-march=rv64ima_zicsr_zba_zbb_zbs_zbkb -mabi=lp64")
        # Override the Nix GCC wrapper's default frame pointers on both build paths.
        string(APPEND CMAKE_C_FLAGS " ${_zisk_march} -fno-pic -mtune=size -fomit-frame-pointer")
        string(APPEND CMAKE_CXX_FLAGS " ${_zisk_march} -fno-pic -mtune=size -fomit-frame-pointer")
        string(APPEND CMAKE_ASM_FLAGS " ${_zisk_march}")
        set(_monad_zkvm_interpreter_tune "-mtune=generic-ooo")
    endif()

    # Tune C++ inlining to reduce call overhead.
    # Allow more overall growth while limiting individual inlining candidates.
    # Unroll eligible loops to reduce comparisons and branches.
    string(APPEND CMAKE_CXX_FLAGS
        " --param inline-unit-growth=800"
        " --param large-function-growth=1500"
        " --param max-inline-insns-auto=200"
        " --param max-inline-insns-single=800"
        " --param inline-min-speedup=1"
        " -finline-functions"
        " -funroll-loops")

    # The guest's allocation functions advance a global heap position, and the
    # same code is inlined into callers (zkvm/core/zisk_alloc.hpp). By default
    # GCC assumes that calls to operator new, malloc, calloc and aligned_alloc
    # neither read nor write globals, so it could carry the position in a
    # register across such a call and hand out the same address twice. Make
    # GCC treat them as ordinary calls.
    set(_monad_zkvm_alloc_flags
        " -fno-builtin-malloc -fno-builtin-calloc -fno-builtin-aligned_alloc")
    string(APPEND CMAKE_C_FLAGS "${_monad_zkvm_alloc_flags}")
    string(APPEND CMAKE_CXX_FLAGS
        "${_monad_zkvm_alloc_flags} -fno-assume-sane-operators-new-delete")

    set(_guest_target "monad-zkvm-guest-${MONAD_ZKVM_GUEST_TARGET}")

    if(MONAD_ZKVM_GUEST_TARGET STREQUAL "zisk")
        # Lower eligible block memory operations, including struct copies,
        # directly to ZisK DMA. Requires Zicsr and the patched GCC.
        # Nix checks the emitted markers when building the toolchain.
        option(MONAD_ZKVM_ZISK_DMA
               "lower block mem* to the ZisK DMA precompile" OFF)
        if(MONAD_ZKVM_ZISK_DMA)
            string(APPEND CMAKE_C_FLAGS " -mzisk-dma")
            string(APPEND CMAKE_CXX_FLAGS " -mzisk-dma")
        endif()

        # Compile to GIMPLE, then use GCC to produce native code before
        # rust-lld links the guest: rust-lld cannot run GCC's LTO plugin.
        # LTO also eliminates calls to the guest's empty delete/free bodies.
        option(MONAD_ZKVM_ZISK_LTO
               "link-time optimize the ZisK guest archive with GCC" OFF)
        if(MONAD_ZKVM_ZISK_LTO)
            string(APPEND CMAKE_C_FLAGS " -flto")
            string(APPEND CMAKE_CXX_FLAGS " -flto")
        endif()
    endif()

    if(DEFINED MONAD_ZKVM_GIT_COMMIT AND NOT MONAD_ZKVM_GIT_COMMIT STREQUAL "")
        string(LENGTH "${MONAD_ZKVM_GIT_COMMIT}" _git_commit_length)
        if(NOT _git_commit_length EQUAL 40 OR
           NOT MONAD_ZKVM_GIT_COMMIT MATCHES "^[0-9a-f]+$")
            message(FATAL_ERROR
                "MONAD_ZKVM_GIT_COMMIT must be a full lowercase Git SHA")
        endif()
        set(_monad_zkvm_build_commit "${MONAD_ZKVM_GIT_COMMIT}")
    else()
        set(_monad_zkvm_build_commit "none")
    endif()
    # Free-form build ID; Nix supplies the output store path's basename.
    if(DEFINED MONAD_ZKVM_BUILD_ID)
        set(_monad_zkvm_build_id "${MONAD_ZKVM_BUILD_ID}")
    else()
        set(_monad_zkvm_build_id "none")
    endif()
    set(_monad_zkvm_stamp_defs
        "MONAD_ZKVM_BUILD_COMMIT=\"${_monad_zkvm_build_commit}\""
        "MONAD_ZKVM_BUILD_ID=\"${_monad_zkvm_build_id}\"")

    # Repo + third-party paths.
    set(MONAD_ROOT "${CMAKE_CURRENT_SOURCE_DIR}/../..")
    set(CATEGORY_MAIN_DIR "${MONAD_ROOT}")
    set(THIRD_PARTY_DIR "${MONAD_ROOT}/third_party")
    set(ZKVM_INCLUDE_DIR "${MONAD_ROOT}/zkvm")

    include("${MONAD_ROOT}/cmake/compile_options.cmake")
    include("${MONAD_ROOT}/cmake/zkvm.cmake")

    # ---- Third-party dependencies (minimal for bare-metal) ----

    # Boost.Outcome (header-only) is used via category/core/result.hpp.
    # Mirror the host build's discovery (CMakeLists.txt:67) but without any
    # compiled COMPONENTS — those won't link for RISC-V.
    #
    # The cross-compile toolchain sets CMAKE_SYSTEM_NAME=Generic, which
    # disables CMAKE_LIBRARY_ARCHITECTURE; that means find_package won't
    # search the Ubuntu multi-arch path /usr/lib/x86_64-linux-gnu/cmake/Boost-*
    # where the system BoostConfig.cmake actually lives. Locate it ourselves
    # and set Boost_DIR before delegating to find_package.
    if(NOT DEFINED Boost_DIR)
        file(GLOB _boost_cmake_dirs
            "/usr/lib/x86_64-linux-gnu/cmake/Boost-*"
            "/usr/lib/cmake/Boost-*"
            "/usr/lib64/cmake/Boost-*"
            "/usr/local/lib/cmake/Boost-*")
        foreach(_d IN LISTS _boost_cmake_dirs)
            if(EXISTS "${_d}/BoostConfig.cmake")
                set(Boost_DIR "${_d}")
                break()
            endif()
        endforeach()
    endif()
    find_package(Boost CONFIG REQUIRED)
    # Boost::headers's INTERFACE_INCLUDE_DIRECTORIES is /usr/include — that
    # dir contains glibc headers (<stdint.h>, <linux/types.h>) that would
    # hijack the RISC-V cross-toolchain's own copies if searched before them.
    # Even -isystem puts the path before the compiler's built-in dirs, so use
    # -idirafter to search /usr/include *last* — only <boost/...> resolves
    # from there since the cross-toolchain doesn't ship Boost.
    get_target_property(_boost_inc Boost::headers INTERFACE_INCLUDE_DIRECTORIES)

    add_subdirectory("${THIRD_PARTY_DIR}/unordered_dense" unordered_dense)

    # Use integer 2/5 capacity thresholds to reduce probes and soft-float calls,
    # and native 64-bit bucket fields to avoid narrow arithmetic on RV64.
    # Together they roughly quadruple bucket memory per element (16-byte
    # buckets at half the occupancy), on a heap that never frees the old
    # bucket array after a rehash.
    target_compile_definitions(unordered_dense INTERFACE
        ANKERL_UNORDERED_DENSE_FIXED_LOAD_FACTOR=1
        ANKERL_UNORDERED_DENSE_64BIT_BUCKETS=1
        ANKERL_UNORDERED_DENSE_LOW_OCCUPANCY=1)
    if(MONAD_ZKVM_GUEST_TARGET STREQUAL "zisk")
        # ZisK's bump allocator never reuses memory; fresh buckets read as zero
        # (zkvm/core/zisk_alloc.hpp).
        target_compile_definitions(unordered_dense INTERFACE
            ANKERL_UNORDERED_DENSE_ZERO_INITIALIZED_BUCKETS=1)
    endif()

    # cthash — header-only constexpr hashing, used by abi_signatures.hpp
    # for compile-time ABI selector derivation. Has its own add_subdirectory
    # CMakeLists, exposes the include dir on the cthash target.
    if(NOT TARGET cthash)
        add_subdirectory("${THIRD_PARTY_DIR}/cthash" cthash SYSTEM)
    endif()

    # immer — header-only, used by category/execution/ethereum/state3/.
    # Mirrors the immer options set in the root CMakeLists.txt.
    option(immer_BUILD_TESTS OFF)
    option(immer_BUILD_EXAMPLES OFF)
    option(immer_BUILD_EXTRAS OFF)
    add_subdirectory("${THIRD_PARTY_DIR}/immer" immer SYSTEM)

    # komihash — header-only, used by category/core/bytes_hash_compare.hpp.
    # Mirrors root CMakeLists.txt:138.
    if(NOT TARGET komihash)
        add_library(komihash INTERFACE)
        target_include_directories(komihash INTERFACE "${THIRD_PARTY_DIR}/komihash")
    endif()

    # nlohmann_json — header-only. The guest only needs the forward-declaration
    # header (json_fwd.hpp): call_frame.hpp / db/util.hpp forward-declare
    # nlohmann::json, and the TUs that actually serialise (call_frame.cpp,
    # db/util.cpp, ...) are dropped from the guest build. Providing just the
    # include dir keeps the full library out of the bare-metal build.
    if(NOT TARGET nlohmann_json::nlohmann_json)
        add_library(nlohmann_json INTERFACE)
        add_library(nlohmann_json::nlohmann_json ALIAS nlohmann_json)
        target_include_directories(nlohmann_json INTERFACE
            "${THIRD_PARTY_DIR}/nlohmann_json/include")
    endif()

    # blst — header-only INTERFACE in zkVM mode. precompiles_bls12.hpp
    # unconditionally `#include`s <blst.h> for the type aliases, but no
    # surviving zkVM TU calls a blst_* function — the host
    # precompiles_bls12.cpp is dropped in favour of the zkVM shadow, which
    # only provides the msm_discount gas tables. So no link symbols are
    # needed; just the header on the include path.
    if(NOT TARGET blst)
        add_library(blst INTERFACE)
        add_library(blst::blst ALIAS blst)
        target_include_directories(blst INTERFACE "${THIRD_PARTY_DIR}/blst/bindings")
    endif()

    # ---- VM component libraries ----

    # Stub for monad-vm-utils — the interpreter unconditionally links it, but
    # the utils library itself is not buildable in the zkVM environment (TBB,
    # Boost, etc.). Header-only utils used by the interpreter (debug.hpp,
    # traits.hpp, scope_exit.hpp) are reached via the MONAD_ROOT include
    # path added by monad_riscv_compile_options.
    add_library(monad-vm-utils INTERFACE)
    add_library(monad-vm::monad-vm-utils ALIAS monad-vm-utils)

    add_subdirectory("${MONAD_ROOT}/category/vm/evm" evm)
    add_subdirectory("${MONAD_ROOT}/category/vm/runtime" runtime)
    add_subdirectory("${MONAD_ROOT}/category/vm/interpreter" interpreter)
    if(MONAD_ZKVM_GUEST_TARGET STREQUAL "zisk")
        target_compile_options(monad-vm-interpreter PRIVATE
                               ${_monad_zkvm_interpreter_tune})
    endif()

    # Strip x86-only assembly from the otherwise shared targets.
    monad_zkvm_drop_sources(monad-vm-runtime
        "context.S" "exit.S" "math.S" "transmute.S")
    # jumpdest_scan.cpp is replaced by the inline ZisK precompile call in
    # zkvm/category/vm/interpreter/jumpdest_scan.hpp.
    monad_zkvm_drop_sources(monad-vm-interpreter
        "entry.S" "jumpdest_scan.cpp")

    foreach(tgt monad-vm-evm monad-vm-runtime monad-vm-interpreter)
        monad_riscv_compile_options(${tgt})
        target_link_libraries(${tgt} PUBLIC unordered_dense)
    endforeach()

    # The interpreter-only slice of the host's monad-vm target. The zkVM
    # shadow of vm.hpp still owns a MemoryPool, so its out-of-line definitions
    # are needed, but the rest of monad-vm (compiler.cpp, varcode_cache.cpp,
    # vm.cpp) pulls in asmjit, TBB and quill and stays out of the guest.
    add_library(monad-vm-mempool OBJECT
        "${MONAD_ROOT}/category/vm/memory_pool.cpp")
    monad_compile_options(monad-vm-mempool)
    monad_riscv_compile_options(monad-vm-mempool)

    # ---- Extract setjmp/longjmp from the compiler's newlib libc.a ----

    # Match the guest's -march/-mabi when selecting multilib libraries.
    # The compiler default may otherwise select incompatible RV32 objects.
    separate_arguments(_arch_query UNIX_COMMAND "${CMAKE_C_FLAGS}")

    execute_process(
        COMMAND ${CMAKE_C_COMPILER} ${_arch_query} -print-file-name=libc.a
        OUTPUT_VARIABLE _libc_a
        OUTPUT_STRIP_TRAILING_WHITESPACE
    )

    set(_newlib_dir "${CMAKE_CURRENT_BINARY_DIR}/_libc_objs")
    file(MAKE_DIRECTORY "${_newlib_dir}")

    if(EXISTS "${_libc_a}")
        # Extract objects we need from newlib's libc.a. Listed individually
        # rather than -all-extract so we don't drag in heavy initialisation
        # objects (atexit, malloc, syscalls) that the zkVM stubs replace.
        # Add more here as the link surface grows; each entry is the object
        # file name inside libc.a as produced by `ar t`.
        set(_libc_obj_names
            "libc_a-setjmp.o"
            "libc_a-strcmp.o"
        )
        foreach(_obj IN LISTS _libc_obj_names)
            execute_process(
                COMMAND ${CMAKE_AR} x "${_libc_a}" "${_obj}"
                WORKING_DIRECTORY "${_newlib_dir}"
            )
        endforeach()
        file(GLOB _libc_objs "${_newlib_dir}/*.o")
        if(NOT _libc_objs)
            message(FATAL_ERROR
                "Failed to extract any objects from ${_libc_a}")
        endif()
    else()
        message(FATAL_ERROR
            "libc.a not found via compiler query")
    endif()

    # ---- Bare-metal libc / libstdc++ stubs ----

    add_library(monad-zkvm-core OBJECT
        "${MONAD_ROOT}/zkvm/core/libc.cpp"
        "${MONAD_ROOT}/zkvm/core/libstdcxx.cpp"
    )
    monad_compile_options(monad-zkvm-core)
    monad_riscv_compile_options(monad-zkvm-core)

    # ---- category/core subset ----
    # zkVM-compatible mirror of the host's monad_core. The host target is
    # heavy (Boost::context, stacktrace, fiber, event ring, Linux I/O) and
    # can't add_subdirectory cleanly on RISC-V, so we build an OBJECT lib
    # with just the symbols the guest actually links against. The host's
    # assert.c (POSIX write / strlcpy / stack-backtrace) is replaced by
    # the macro substitution in zkvm/category/core/assert.h — every
    # assertion call site expands to zkvm_halt(1) inline, so no separate
    # TU is needed. seeded_fast_hash.cpp is replaced the same way, by the
    # inline zkvm/category/core/seeded_fast_hash.hpp.
    add_library(monad-core OBJECT
        "${MONAD_ROOT}/category/core/hex.cpp"
        "${MONAD_ROOT}/category/core/rlp/decode_error.cpp"
        "${MONAD_ROOT}/category/core/checked_math.cpp"
    )
    monad_compile_options(monad-core)
    monad_riscv_compile_options(monad-core)
    target_link_libraries(monad-core PUBLIC komihash)
    # decode_error.cpp pulls boost/outcome/experimental/status-code/...
    target_compile_options(monad-core PUBLIC "-idirafter${_boost_inc}")

    # ---- category/execution (host-defined targets, adapted for zkVM here) ----
    # category/execution/CMakeLists.txt is zkVM-unaware: it defines the
    # monad_execution_{ethereum,native} OBJECT libs with the full host source
    # list and host link deps. We adapt them for the bare-metal guest — drop
    # host-only sources, drop host-only link libraries (whose targets don't
    # exist in this project), add the reduced guest deps, and apply
    # monad_riscv_compile_options. The host link list is the single source of
    # truth; the drop/add lists below mirror it (as monad_zkvm_drop_sources
    # already does for the file list).
    add_subdirectory("${MONAD_ROOT}/category/execution" execution)

    monad_zkvm_drop_sources(monad_execution_ethereum
        ${MONAD_ZKVM_DROPPED_EXECUTION_SOURCES})
    monad_zkvm_guest_pipeline(monad_execution_ethereum)
    # Host-only link deps — their targets don't exist (or aren't wanted) in
    # the bare-metal guest. The shared deps (immer, unordered_dense,
    # blst, nlohmann_json) are inherited as-is. monad_crypto (vendored
    # sha256/rmd160) is dropped — the guest only needs its headers, added
    # separately if/when a surviving TU actually calls those symbols.
    monad_zkvm_drop_libraries(monad_execution_ethereum
        monad-vm
        monad_core
        monad_crypto
        monad_trie
        Boost::fiber
        Boost::json
        c-kzg-4844
        PkgConfig::brotli
        PkgConfig::secp256k1
        intx::intx
        quill::quill
        silkpre
        TBB::tbb)

    # validate_block.cpp carries the validators and the BlockError
    # value_mappings() the shadow used to provide alone.

    # Keep changing build stamps isolated from the other guest objects.
    if(_monad_zkvm_stamp_defs)
        set_source_files_properties("${CMAKE_CURRENT_SOURCE_DIR}/build_identity.cpp"
            PROPERTIES COMPILE_DEFINITIONS "${_monad_zkvm_stamp_defs}")
    endif()

    # Reduced guest deps not present in the inherited host link list.
    target_link_libraries(monad_execution_ethereum
        PUBLIC komihash
        PUBLIC cthash
        PUBLIC monad-vm-evm
        PUBLIC monad-vm-runtime
        PUBLIC monad-vm-interpreter)
    monad_riscv_compile_options(monad_execution_ethereum)
    target_compile_options(monad_execution_ethereum
        PUBLIC "-idirafter${_boost_inc}")
    # Vendored sha256/rmd160 headers (declarations only; e.g.
    # process_requests.cpp) — symbols resolved at final link by the Rust
    # runtime.
    target_include_directories(monad_execution_ethereum
        PUBLIC "${THIRD_PARTY_DIR}/silkpre_vendor/src")

    # monad_precompiles (extracted by the precompiles refactor) gets the same
    # host-target adaptation as monad_execution_ethereum: drop the BLS12 source
    # and host-only link deps, add the reduced guest deps, apply
    # monad_riscv_compile_options. Its objects are pulled into the guest
    # archive below (the EXPLICIT_TRAITS instantiations in precompiles.cpp are
    # needed at link).
    monad_zkvm_drop_sources(monad_precompiles
        "precompiles_bls12.cpp")

    # zkVM shadow for precompiles_bls12.cpp — provides just the msm_discount
    # gas tables reached from precompiles_gas_cost_impl.cpp; the blst-backed
    # execute paths stay out of the guest.
    target_sources(monad_precompiles PRIVATE
        "${MONAD_ROOT}/zkvm/category/execution/ethereum/precompiles_bls12.cpp"
    )

    monad_zkvm_drop_libraries(monad_precompiles
        monad-vm
        monad_core
        monad_crypto
        c-kzg-4844
        ethash::keccak
        aws_lc::crypto
        intx::intx
        silkpre)
    target_link_libraries(monad_precompiles
        PUBLIC komihash
        PUBLIC cthash
        PUBLIC monad-vm-evm
        PUBLIC monad-vm-runtime
        PUBLIC monad-vm-interpreter)
    # Vendored sha256/rmd160 headers (declarations only) — the symbols are
    # resolved at final link by the backend's Rust runtime.
    target_include_directories(monad_precompiles
        PUBLIC "${THIRD_PARTY_DIR}/silkpre_vendor/src")
    monad_riscv_compile_options(monad_precompiles)
    monad_zkvm_guest_pipeline(monad_precompiles)
    target_compile_options(monad_precompiles
        PUBLIC "-idirafter${_boost_inc}")

    # The guest links no Monad-only source, but their link targets still have to
    # resolve for CMake.
    monad_zkvm_drop_libraries(monad_execution_native
        monad_core
        monad_crypto
        monad_trie
        magic_enum::magic_enum
        PkgConfig::secp256k1
        quill::quill)
    set_target_properties(monad_execution_native monad_execution_runloop
        PROPERTIES EXCLUDE_FROM_ALL ON)

    # ---- Final guest static archive ----
    add_library(${_guest_target} STATIC
        $<TARGET_OBJECTS:monad-zkvm-guest>
        $<TARGET_OBJECTS:monad-zkvm-state>
        $<TARGET_OBJECTS:monad-core>
        $<TARGET_OBJECTS:monad-zkvm-core>
        $<TARGET_OBJECTS:monad_precompiles>
        $<TARGET_OBJECTS:monad_execution_ethereum>
        $<TARGET_OBJECTS:monad-vm-evm>
        $<TARGET_OBJECTS:monad-vm-runtime>
        $<TARGET_OBJECTS:monad-vm-interpreter>
        $<TARGET_OBJECTS:monad-vm-mempool>
        ${_libc_objs}
    )
    monad_compile_options(${_guest_target})
    monad_riscv_compile_options(${_guest_target})

    # Partially link the archive with GCC, emitting native code for rust-lld.
    # Keep per-function sections for --gc-sections; newlib/libgcc objects
    # already contain native code.
    if(MONAD_ZKVM_ZISK_LTO)
        separate_arguments(_lto_flags UNIX_COMMAND
            "${CMAKE_CXX_FLAGS} ${CMAKE_CXX_FLAGS_RELEASE}")
        set(_lto_merged "$<TARGET_FILE_DIR:${_guest_target}>/lto-merged.o")
        add_custom_command(TARGET ${_guest_target} POST_BUILD
            COMMAND ${CMAKE_CXX_COMPILER} ${_lto_flags}
                -flto=auto -flinker-output=nolto-rel
                -ffunction-sections -fdata-sections
                -r -nostdlib -nostartfiles
                -o "${_lto_merged}"
                -Wl,--whole-archive "$<TARGET_FILE:${_guest_target}>"
                -Wl,--no-whole-archive
            COMMAND ${CMAKE_COMMAND} -E rm -f "$<TARGET_FILE:${_guest_target}>"
            COMMAND ${CMAKE_AR} rcs "$<TARGET_FILE:${_guest_target}>"
                "${_lto_merged}"
            COMMENT "Link-time optimizing ${_guest_target}"
            VERBATIM)
    endif()

else()
    # ---- Host x86 mode ----
    # The runner compiles the guest's execution sources a second time, against
    # the guest State. It never links monad_execution, whose objects define the
    # same functions over the native State.

    set(MONAD_ROOT "${CMAKE_CURRENT_SOURCE_DIR}/../..")
    get_target_property(_exec_srcs monad_execution_ethereum SOURCES)
    get_target_property(_precompile_srcs monad_precompiles SOURCES)
    set(_guest_exec_srcs "")
    foreach(_src ${_exec_srcs} ${_precompile_srcs})
        if(IS_ABSOLUTE "${_src}")
            list(APPEND _guest_exec_srcs "${_src}")
        else()
            list(APPEND _guest_exec_srcs
                "${MONAD_ROOT}/category/execution/${_src}")
        endif()
    endforeach()
    add_library(monad-zkvm-execution OBJECT EXCLUDE_FROM_ALL
        ${_guest_exec_srcs})
    monad_zkvm_drop_sources(monad-zkvm-execution
        ${MONAD_ZKVM_DROPPED_EXECUTION_SOURCES})
    monad_compile_options(monad-zkvm-execution)
    monad_zkvm_guest_pipeline(monad-zkvm-execution)
    # The Monad-revision instantiations reference functions the guest never
    # links; --gc-sections discards them, as in the bare-metal link.
    target_compile_options(monad-zkvm-execution
        PRIVATE -ffunction-sections -fdata-sections)
    foreach(_from monad_execution_ethereum monad_precompiles)
        foreach(_prop INCLUDE_DIRECTORIES INTERFACE_INCLUDE_DIRECTORIES)
            get_target_property(_dirs ${_from} ${_prop})
            if(_dirs)
                target_include_directories(monad-zkvm-execution PUBLIC ${_dirs})
            endif()
        endforeach()
        get_target_property(_defs ${_from} INTERFACE_COMPILE_DEFINITIONS)
        if(_defs)
            target_compile_definitions(monad-zkvm-execution PUBLIC ${_defs})
        endif()
    endforeach()
    target_link_libraries(monad-zkvm-execution
        PUBLIC monad-vm
        PUBLIC monad_core
        PUBLIC monad_crypto
        PUBLIC monad_trie
        PUBLIC blst::blst
        PUBLIC Boost::fiber
        PUBLIC Boost::json
        PUBLIC c-kzg-4844
        PUBLIC PkgConfig::brotli
        PUBLIC secp256k1
        PUBLIC aws_lc::crypto
        PUBLIC ethash::keccak
        PUBLIC immer
        PUBLIC intx::intx
        PUBLIC nlohmann_json::nlohmann_json
        PUBLIC quill::quill
        PUBLIC silkpre
        PUBLIC unordered_dense
        PUBLIC TBB::tbb)

    # The bare-metal tree replaces ecrecover with an accelerator.
    target_sources(monad-zkvm-execution PRIVATE
        "${MONAD_ROOT}/category/execution/ethereum/core/ecrecover/impl.cpp"
        # Under Clang, .debug_addr still names the Monad precompile gas costs
        # after --gc-sections, which GNU ld reports as undefined references.
        "${MONAD_ROOT}/category/execution/monad/monad_precompiles_gas_cost_impl.cpp")

    # Named as objects: linking the target would bring in monad_execution.
    add_executable(monad-zkvm-x86-test-runner EXCLUDE_FROM_ALL
        "${CMAKE_CURRENT_SOURCE_DIR}/x86/test_runner.cpp"
        $<TARGET_OBJECTS:monad-zkvm-guest>
        $<TARGET_OBJECTS:monad-zkvm-state>
        $<TARGET_OBJECTS:monad-zkvm-x86-backend>
    )
    monad_compile_options(monad-zkvm-x86-test-runner)
    target_link_options(monad-zkvm-x86-test-runner
        PRIVATE LINKER:--gc-sections)
    # Object libraries do not hand their objects on transitively.
    target_link_libraries(monad-zkvm-x86-test-runner
        PRIVATE monad-zkvm-execution
                monad_core
                monad_async
                monad_trie
                monad-vm
                monad-vm-compiler
                monad-vm-evm
                monad-vm-interpreter
                monad-vm-runtime
                monad-vm-utils
                zkevm-standards)

    monad_add_test(monad-zkvm-state-test
        "${CMAKE_CURRENT_SOURCE_DIR}/../state/state_test.cpp")
    target_link_libraries(monad-zkvm-state-test monad-zkvm-state)
    monad_add_test(monad-zkvm-state-interface-offset-trie-test
        "${CMAKE_CURRENT_SOURCE_DIR}/../state/state_interface_offset_trie_test.cpp")
    target_link_libraries(monad-zkvm-state-interface-offset-trie-test
        monad-zkvm-state)
    monad_add_test(monad-zkvm-commit-test
        "${CMAKE_CURRENT_SOURCE_DIR}/../state/commit_test.cpp")
    target_link_libraries(monad-zkvm-commit-test monad-zkvm-state)

    # The x86 backend (see the guest sources below), shared by the runner's
    # guest objects and the tests.
    add_library(monad-zkvm-x86-backend OBJECT
        "${CMAKE_CURRENT_SOURCE_DIR}/x86/keccak.cpp"
        "${CMAKE_CURRENT_SOURCE_DIR}/x86/map_hash.cpp")
    monad_compile_options(monad-zkvm-x86-backend)
    target_link_libraries(monad-zkvm-x86-backend PRIVATE monad_execution)

    # Each x86/test/*_test.cpp is one GTest executable over the x86 backend,
    # named monad-zkvm-<file name, with dashes>.
    file(GLOB _x86_tests CONFIGURE_DEPENDS
        "${CMAKE_CURRENT_SOURCE_DIR}/x86/test/*_test.cpp")
    foreach(_test IN LISTS _x86_tests)
        get_filename_component(_name "${_test}" NAME_WE)
        string(REPLACE "_" "-" _name "${_name}")
        monad_add_test(monad-zkvm-${_name} "${_test}"
            $<TARGET_OBJECTS:monad-zkvm-x86-backend>)
    endforeach()

    # Exercise the guest output-buffer mirrors on the host. Do not link
    # monad_execution: its native precompile definitions could replace them.
    add_executable(monad-zkvm-output-buffer-test
        x86/test/output_buffer_tests.cpp)
    monad_compile_options(monad-zkvm-output-buffer-test)
    target_compile_options(monad-zkvm-output-buffer-test PRIVATE -mno-avx2)
    target_include_directories(monad-zkvm-output-buffer-test BEFORE PRIVATE
        "${CMAKE_CURRENT_SOURCE_DIR}/..")
    target_include_directories(monad-zkvm-output-buffer-test PRIVATE
        "${CMAKE_CURRENT_SOURCE_DIR}/../..")
    target_link_libraries(monad-zkvm-output-buffer-test PRIVATE
        intx::intx unordered_dense GTest::Main zkevm-standards)
    gtest_discover_tests(monad-zkvm-output-buffer-test DISCOVERY_MODE PRE_TEST)

    add_executable(monad-zkvm-borrowed-intercode-test
        x86/test/borrowed_intercode_tests.cpp
        zisk/borrowed_varcode.cpp)
    monad_compile_options(monad-zkvm-borrowed-intercode-test)
    target_link_libraries(monad-zkvm-borrowed-intercode-test PRIVATE
        monad_execution GTest::Main)
    gtest_discover_tests(monad-zkvm-borrowed-intercode-test DISCOVERY_MODE PRE_TEST)

    # Exercise guest memory-buffer reuse and real frame ownership methods.
    # No host runtime is linked: it would use free rather than the guest cache.
    add_executable(monad-zkvm-memory-buffer-test
        x86/test/memory_buffer_tests.cpp
        "${CMAKE_CURRENT_SOURCE_DIR}/../../category/vm/runtime/context.cpp")
    monad_compile_options(monad-zkvm-memory-buffer-test)
    # Keep the real growth implementation; discard unrelated runtime entry
    # points whose dependencies are deliberately not linked into this test.
    target_compile_options(monad-zkvm-memory-buffer-test PRIVATE
        -mno-avx2 -ffunction-sections -fdata-sections)
    if(APPLE)
        target_link_options(monad-zkvm-memory-buffer-test PRIVATE -Wl,-dead_strip)
    else()
        target_link_options(monad-zkvm-memory-buffer-test PRIVATE -Wl,--gc-sections)
    endif()
    target_include_directories(monad-zkvm-memory-buffer-test BEFORE PRIVATE
        "${CMAKE_CURRENT_SOURCE_DIR}/..")
    target_include_directories(monad-zkvm-memory-buffer-test PRIVATE
        "${CMAKE_CURRENT_SOURCE_DIR}/../..")
    target_link_libraries(monad-zkvm-memory-buffer-test PRIVATE
        intx::intx unordered_dense GTest::Main zkevm-standards)
    gtest_discover_tests(monad-zkvm-memory-buffer-test DISCOVERY_MODE PRE_TEST)

    # uint256_t over the guest's 256-bit operations, software paths only, run
    # on the host. The shadow tree comes first on the include path, and no
    # host Monad library is linked: one could replace the guest's inline
    # definitions with the host's.
    add_executable(monad-zkvm-uint256-test test/uint256_zisk_test.cpp)
    monad_compile_options(monad-zkvm-uint256-test)
    # Without AVX2, as on a guest: uint256.hpp's AVX2 code needs immintrin.h,
    # which the shadow of uint256/intrinsics.hpp does not include.
    target_compile_options(monad-zkvm-uint256-test PRIVATE -mno-avx2)
    target_include_directories(monad-zkvm-uint256-test BEFORE PRIVATE
        "${CMAKE_CURRENT_SOURCE_DIR}/..")
    target_include_directories(monad-zkvm-uint256-test PRIVATE
        "${CMAKE_CURRENT_SOURCE_DIR}/../..")
    target_link_libraries(monad-zkvm-uint256-test PRIVATE intx::intx)
    add_test(NAME monad-zkvm-uint256-test COMMAND monad-zkvm-uint256-test)

endif()

# ---- Guest sources, shared by both modes ----
# Both modes share the witness pipeline; only guests carry an ELF build stamp.
set(_guest_entry_source "${CMAKE_CURRENT_SOURCE_DIR}/execute_witness.cpp")
if(DEFINED MONAD_ZKVM_GUEST_TARGET)
    # The precompile and division hint paths of the uint256 operations only
    # run inside the zkVM, so their test replaces the guest's entry point. Run the
    # resulting ELF with test/run_uint256_zisk_test.py.
    option(MONAD_ZKVM_UINT256_SELFTEST
        "Run the uint256 tests instead of executing a witness" OFF)
    option(MONAD_ZKVM_OUTPUT_BUFFER_SELFTEST
        "Run nested output-buffer EVM tests instead of executing a witness" OFF)
    if(MONAD_ZKVM_UINT256_SELFTEST AND MONAD_ZKVM_OUTPUT_BUFFER_SELFTEST)
        message(FATAL_ERROR "Select only one guest self-test entry point")
    endif()
    if(MONAD_ZKVM_OUTPUT_BUFFER_SELFTEST)
        set(_guest_entry_source
            "${CMAKE_CURRENT_SOURCE_DIR}/test/output_buffer_selftest.cpp")
    endif()
    if(MONAD_ZKVM_UINT256_SELFTEST)
        set(_guest_entry_source
            "${CMAKE_CURRENT_SOURCE_DIR}/test/uint256_zisk_test.cpp")
    endif()
endif()
add_library(monad-zkvm-guest OBJECT
    "${CMAKE_CURRENT_SOURCE_DIR}/block_hash_history_impl.cpp"
    "${CMAKE_CURRENT_SOURCE_DIR}/execute_block.cpp"
    "${_guest_entry_source}"
    "${CMAKE_CURRENT_SOURCE_DIR}/witness_block_hash_buffer.cpp"
)
monad_compile_options(monad-zkvm-guest)
target_link_libraries(monad-zkvm-guest PRIVATE zkevm-standards)
monad_zkvm_guest_pipeline(monad-zkvm-guest)
if(NOT DEFINED MONAD_ZKVM_GUEST_TARGET)
    # See monad-zkvm-execution.
    target_compile_options(monad-zkvm-guest
        PRIVATE -ffunction-sections -fdata-sections)
    # Only the runner uses these objects.
    set_target_properties(monad-zkvm-guest PROPERTIES EXCLUDE_FROM_ALL ON)
endif()
# Each backend's keccak.cpp instantiates keccak_accel.hpp with its Keccak-f,
# and its map_hash.cpp defines seed_map_hash. On x86 they are the
# monad-zkvm-x86-backend objects, which the runner links alongside.
if(DEFINED MONAD_ZKVM_GUEST_TARGET)
    target_sources(monad-zkvm-guest PRIVATE
        "${CMAKE_CURRENT_SOURCE_DIR}/${MONAD_ZKVM_GUEST_TARGET}/keccak.cpp"
        "${CMAKE_CURRENT_SOURCE_DIR}/${MONAD_ZKVM_GUEST_TARGET}/map_hash.cpp"
        "${CMAKE_CURRENT_SOURCE_DIR}/build_identity.cpp")
    if(MONAD_ZKVM_UINT256_SELFTEST)
        target_compile_definitions(monad-zkvm-guest
            PRIVATE MONAD_ZKVM_UINT256_SELFTEST)
        target_include_directories(monad-zkvm-guest PRIVATE
            "${THIRD_PARTY_DIR}/intx/include")
    endif()
    monad_riscv_compile_options(monad-zkvm-guest)
    target_link_libraries(monad-zkvm-guest
        PRIVATE monad-core monad_execution_ethereum)
else()
    target_link_libraries(monad-zkvm-guest PRIVATE monad-zkvm-execution)
endif()

# ---- Guest state (zkvm/state/), shared by both modes ----
add_library(monad-zkvm-state OBJECT
    "${CMAKE_CURRENT_SOURCE_DIR}/../state/account_state.cpp"
    "${CMAKE_CURRENT_SOURCE_DIR}/../state/state.cpp"
)
monad_compile_options(monad-zkvm-state)
if(DEFINED MONAD_ZKVM_GUEST_TARGET)
    monad_riscv_compile_options(monad-zkvm-state)
    target_sources(monad-zkvm-state PRIVATE
        "${CMAKE_CURRENT_SOURCE_DIR}/zisk/borrowed_varcode.cpp")
    target_link_libraries(monad-zkvm-state
        PRIVATE monad-core monad_execution_ethereum)
else()
    target_sources(monad-zkvm-state PRIVATE
        "${CMAKE_CURRENT_SOURCE_DIR}/../state/borrowed_varcode_host.cpp")
    target_link_libraries(monad-zkvm-state PRIVATE monad_execution)
endif()

# ---- eth-act zkEVM standards (header-only), shared by both modes ----
# The vendored zkevm-standards submodule: io-interface/zkvm_io.h (the guest's
# read_input / write_output ABI) and c-interface-accelerators/
# zkvm_accelerators.h (the crypto accelerator ABI the RISC-V shadows call).
# Targets take it as a link dependency rather than adding the include dir
# by hand; monad_riscv_compile_options links it for every bare-metal target.
add_library(zkevm-standards INTERFACE)
target_include_directories(zkevm-standards
    INTERFACE "${THIRD_PARTY_DIR}/zkevm-standards/standards")
