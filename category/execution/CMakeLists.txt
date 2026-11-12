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

cmake_minimum_required(VERSION 3.27)

cmake_policy(SET CMP0144 NEW) # find_package uses upper-case _ROOT variables

project(monad_execution)

# ##############################################################################
# deps
# ##############################################################################

# ##############################################################################
# libs
# ##############################################################################

add_library(
  monad_execution_ethereum OBJECT
  # ethereum/chain
  "ethereum/chain/chain_config.h"
  "ethereum/chain/chain.hpp"
  "ethereum/chain/ethereum_mainnet.cpp"
  "ethereum/chain/ethereum_mainnet.hpp"
  "ethereum/chain/ethereum_mainnet_alloc.hpp"
  "ethereum/chain/genesis_state.cpp"
  "ethereum/chain/genesis_state.hpp"
  "ethereum/chain/hive_net.cpp"
  "ethereum/chain/hive_net.hpp"
  "ethereum/chain/hive_net_alloc.hpp"
  # ethereum/core
  "ethereum/core/account.hpp"
  "ethereum/core/base_ctypes.h"
  "ethereum/core/block.hpp"
  "ethereum/core/eth_ctypes.h"
  "ethereum/core/contract/abi_decode_error.cpp"
  "ethereum/core/contract/abi_decode_error.hpp"
  "ethereum/core/contract/abi_decode.hpp"
  "ethereum/core/contract/abi_encode.hpp"
  "ethereum/core/contract/abi_signatures.hpp"
  "ethereum/core/contract/big_endian.hpp"
  "ethereum/core/contract/events.hpp"
  "ethereum/core/contract/storage_array.hpp"
  "ethereum/core/contract/storage_variable.hpp"
  "ethereum/core/ecrecover.hpp"
  "ethereum/core/ecrecover/impl.cpp"
  "ethereum/core/ecrecover/impl.hpp"
  "ethereum/core/fmt/account_fmt.hpp"
  "ethereum/core/fmt/address_fmt.hpp"
  "ethereum/core/fmt/block_fmt.hpp"
  "ethereum/core/fmt/bytes_fmt.hpp"
  "ethereum/core/fmt/int_fmt.hpp"
  "ethereum/core/fmt/receipt_fmt.hpp"
  "ethereum/core/fmt/signature_fmt.hpp"
  "ethereum/core/fmt/transaction_fmt.hpp"
  "ethereum/core/fmt/withdrawal_fmt.hpp"
  "ethereum/core/log_level_map.hpp"
  "ethereum/core/receipt.cpp"
  "ethereum/core/receipt.hpp"
  "ethereum/core/rlp/account_rlp.cpp"
  "ethereum/core/rlp/account_rlp.hpp"
  "ethereum/core/rlp/address_rlp.hpp"
  "ethereum/core/rlp/block_rlp.cpp"
  "ethereum/core/rlp/block_rlp.hpp"
  "ethereum/core/rlp/bytes_rlp.hpp"
  "ethereum/core/rlp/int_rlp.hpp"
  "ethereum/core/rlp/receipt_rlp.cpp"
  "ethereum/core/rlp/receipt_rlp.hpp"
  "ethereum/core/rlp/signature_rlp.cpp"
  "ethereum/core/rlp/signature_rlp.hpp"
  "ethereum/core/rlp/transaction_rlp.cpp"
  "ethereum/core/rlp/transaction_rlp.hpp"
  "ethereum/core/rlp/withdrawal_rlp.cpp"
  "ethereum/core/rlp/withdrawal_rlp.hpp"
  "ethereum/core/signature.cpp"
  "ethereum/core/signature.hpp"
  "ethereum/core/transaction.cpp"
  "ethereum/core/transaction.hpp"
  "ethereum/core/units.hpp"
  "ethereum/core/withdrawal.hpp"
  # ethereum/db
  "ethereum/db/ordered_trie.cpp"
  "ethereum/db/ordered_trie.hpp"
  "ethereum/db/block_db.cpp"
  "ethereum/db/block_db.hpp"
  "ethereum/db/commit_builder.cpp"
  "ethereum/db/commit_builder.hpp"
  "ethereum/db/db.hpp"
  "ethereum/db/db_cache.hpp"
  "ethereum/db/db_snapshot.cpp"
  "ethereum/db/db_snapshot.h"
  "ethereum/db/db_snapshot_filesystem.cpp"
  "ethereum/db/db_snapshot_filesystem.h"
  "ethereum/db/file_db.cpp"
  "ethereum/db/file_db.hpp"
  "ethereum/db/offset_trie.hpp"
  "ethereum/db/offset_trie.cpp"
  "ethereum/db/partial_trie_db.hpp"
  "ethereum/db/partial_trie_db.cpp"
  "ethereum/db/state_machine_init.cpp"
  "ethereum/db/state_machine_init.hpp"
  "ethereum/db/storage_key.hpp"
  "ethereum/db/trie_db.cpp"
  "ethereum/db/trie_db.hpp"
  "ethereum/db/trie_rodb.hpp"
  "ethereum/db/util.cpp"
  "ethereum/db/util.hpp"
  # ethereum/event
  "ethereum/event/exec_event_ctypes.h"
  "ethereum/event/exec_event_ctypes_metadata.c"
  "ethereum/event/exec_event_recorder.hpp"
  "ethereum/event/exec_iter_help.h"
  "ethereum/event/record_block_events.cpp"
  "ethereum/event/record_block_events.hpp"
  "ethereum/event/record_consensus_events.cpp"
  "ethereum/event/record_consensus_events.hpp"
  "ethereum/event/record_txn_events.cpp"
  "ethereum/event/record_txn_events.hpp"
  # ethereum/execution
  "ethereum/block_hash_buffer.cpp"
  "ethereum/block_hash_buffer.hpp"
  "ethereum/block_hash_buffer/util.cpp"
  "ethereum/block_hash_buffer/util.hpp"
  "ethereum/block_hash_history.cpp"
  "ethereum/block_hash_history.hpp"
  "ethereum/block_reward.cpp"
  "ethereum/block_reward.hpp"
  "ethereum/create_contract_address.cpp"
  "ethereum/create_contract_address.hpp"
  "ethereum/dispatch_transaction.cpp"
  "ethereum/dispatch_transaction.hpp"
  "ethereum/evmc_host.cpp"
  "ethereum/evmc_host.hpp"
  "ethereum/execute_block.cpp"
  "ethereum/execute_block.hpp"
  "ethereum/execute_block_header.cpp"
  "ethereum/execute_block_header.hpp"
  "ethereum/execute_message.cpp"
  "ethereum/execute_message.hpp"
  "ethereum/execute_transaction.cpp"
  "ethereum/execute_transaction.hpp"
  "ethereum/fmt/event_trace_fmt.hpp"
  "ethereum/process_requests.cpp"
  "ethereum/process_requests.hpp"
  "ethereum/reserve_balance.cpp"
  "ethereum/reserve_balance.hpp"
  "ethereum/trace/call_frame.cpp"
  "ethereum/trace/call_frame.hpp"
  "ethereum/trace/call_tracer.cpp"
  "ethereum/trace/call_tracer.hpp"
  "ethereum/trace/event_trace.cpp"
  "ethereum/trace/event_trace.hpp"
  "ethereum/trace/state_tracer.cpp"
  "ethereum/trace/state_tracer.hpp"
  "ethereum/trace/rlp/call_frame_rlp.cpp"
  "ethereum/trace/rlp/call_frame_rlp.hpp"
  "ethereum/trace/tracer_config.h"
  "ethereum/transaction_gas.cpp"
  "ethereum/transaction_gas.hpp"
  "ethereum/tx_context.cpp"
  "ethereum/tx_context.hpp"
  "ethereum/validate_block.cpp"
  "ethereum/validate_block.hpp"
  "ethereum/validate_transaction.cpp"
  "ethereum/validate_transaction.hpp"
  "ethereum/validate_transaction_error.cpp"
  "ethereum/validate_transaction_error.hpp"
  # ethereum/metrics
  "ethereum/metrics/block_metrics.hpp"
  # ethereum/rlp
  "ethereum/rlp/config.hpp"
  "ethereum/rlp/decode.hpp"
  "ethereum/rlp/encode2.hpp"
  "ethereum/rlp/execution_witness.cpp"
  "ethereum/rlp/execution_witness.hpp"
  # ethereum/state2
  "ethereum/state2/block_state.cpp"
  "ethereum/state2/block_state.hpp"
  "ethereum/state2/fmt/state_deltas_fmt.hpp"
  "ethereum/state2/proposal_post_state.hpp"
  "ethereum/state2/state_deltas.hpp"
  # ethereum/state3
  "ethereum/state3/account_state.cpp"
  "ethereum/state3/account_state.hpp"
  "ethereum/state3/account_substate.hpp"
  "ethereum/state3/page_tracker.hpp"
  "ethereum/state3/state.cpp"
  "ethereum/state3/state.hpp"
  "ethereum/state3/version_stack.hpp"
  # ethereum/test
  "ethereum/test/test_traits_state.hpp"
  # ethereum/types
  "ethereum/types/incarnation.hpp"
  "ethereum/types/fmt/incarnation_fmt.hpp")

add_library(
  monad_execution_native OBJECT
  # monad/db
  "monad/db/commit_block_migration.cpp"
  "monad/db/commit_block_migration.hpp"
  "monad/db/page_commit_builder.hpp"
  "monad/db/page_commit_builder.cpp"
  "monad/db/state_machine_init.cpp"
  "monad/db/state_machine_init.hpp"
  "monad/db/storage_page.cpp"
  "monad/db/storage_page.hpp"
  # monad/chain
  "monad/chain/chain_factory.cpp"
  "monad/chain/chain_factory.hpp"
  "monad/chain/monad_chain.cpp"
  "monad/chain/monad_chain.hpp"
  "monad/chain/monad_devnet.cpp"
  "monad/chain/monad_devnet.hpp"
  "monad/chain/monad_devnet_alloc.hpp"
  "monad/chain/monad_mainnet.cpp"
  "monad/chain/monad_mainnet.hpp"
  "monad/chain/monad_mainnet_alloc.hpp"
  "monad/chain/monad_testnet.cpp"
  "monad/chain/monad_testnet.hpp"
  "monad/chain/monad_testnet_alloc.hpp"
  # monad/core
  "monad/core/monad_block.hpp"
  "monad/core/monad_ctypes.h"
  "monad/core/rlp/monad_block_rlp.cpp"
  "monad/core/rlp/monad_block_rlp.hpp"
  # monad/event
  "monad/event/record_consensus_events.cpp"
  "monad/event/record_consensus_events.hpp"
  # monad/execution
  "monad/execute_system_transaction.cpp"
  "monad/execute_system_transaction.hpp"
  "monad/dispatch_transaction.cpp"
  "monad/dispatch_transaction.hpp"
  "monad/min_base_fee.cpp"
  "monad/min_base_fee.h"
  "monad/monad_precompiles.cpp"
  "monad/monad_precompiles.hpp"
  "monad/monad_precompiles_gas_cost_impl.cpp"
  "monad/monad_transaction_gas.cpp"
  "monad/monad_transaction_gas.hpp"
  "monad/reserve_balance.cpp"
  "monad/reserve_balance.h"
  "monad/reserve_balance.hpp"
  "monad/system_sender.hpp"
  "monad/validate_monad_block.cpp"
  "monad/validate_monad_block.hpp"
  "monad/validate_monad_transaction.cpp"
  "monad/validate_monad_transaction.hpp"
  "monad/validate_system_transaction.cpp"
  "monad/validate_system_transaction.hpp"
  # monad/graph_eval
  "monad/graph_eval/broadcasting.hpp"
  "monad/graph_eval/graph_eval.cpp"
  "monad/graph_eval/graph_eval.hpp"
  "monad/graph_eval/tensor.cpp"
  "monad/graph_eval/tensor.hpp"
  "monad/graph_eval/graph.cpp"
  "monad/graph_eval/graph.hpp"
  "monad/graph_eval/graphcode.cpp"
  "monad/graph_eval/graphcode.hpp"
  "monad/graph_eval/matmul.cpp"
  "monad/graph_eval/matmul.hpp"
  "monad/graph_eval/interpreter.cpp"
  "monad/graph_eval/interpreter.hpp"
  "monad/graph_eval/lite_compiler.cpp"
  "monad/graph_eval/lite_compiler.hpp"
  "monad/graph_eval/fine.cpp"
  "monad/graph_eval/fine.hpp"
  "monad/graph_eval/fine_interpreter.cpp"
  "monad/graph_eval/fine_interpreter.hpp"
  "monad/graph_eval/fuse_claude.cpp"
  "monad/graph_eval/fuse_claude.hpp"
  "monad/graph_eval/fuse_interpreted.cpp"
  "monad/graph_eval/fuse_interpreted.hpp"
  "monad/graph_eval/fuse_kernels.hpp"
  "monad/graph_eval/region_claude.cpp"
  "monad/graph_eval/region_claude.hpp"
  "monad/graph_eval/references.cpp"
  "monad/graph_eval/references.hpp"
  "monad/graph_eval/types.hpp"
  "monad/graph_eval/constants.hpp"
  "monad/graph_eval/fixed_point.hpp"
  "monad/graph_eval/graph_eval_error.cpp"
  "monad/graph_eval/graph_eval_error.hpp"
  "monad/graph_eval/config.hpp"
  # monad/reserve_balance
  "monad/reserve_balance/reserve_balance_contract.cpp"
  "monad/reserve_balance/reserve_balance_contract.hpp"
  "monad/reserve_balance/reserve_balance_error.cpp"
  "monad/reserve_balance/reserve_balance_error.hpp"
  # monad/staking
  "monad/staking/config.hpp"
  "monad/staking/execute_block_prelude.cpp"
  "monad/staking/execute_block_prelude.hpp"
  "monad/staking/priority_fee.cpp"
  "monad/staking/priority_fee.hpp"
  "monad/staking/fuzzer/staking_contract_machine.cpp"
  "monad/staking/fuzzer/staking_contract_machine.hpp"
  "monad/staking/fuzzer/staking_contract_model.cpp"
  "monad/staking/fuzzer/staking_contract_model.hpp"
  "monad/staking/read_valset.cpp"
  "monad/staking/read_valset.hpp"
  "monad/staking/staking_contract.cpp"
  "monad/staking/staking_contract.hpp"
  "monad/staking/test/input_generation.cpp"
  "monad/staking/test/input_generation.hpp"
  "monad/staking/util/bls.cpp"
  "monad/staking/util/bls.hpp"
  "monad/staking/util/consensus_view.cpp"
  "monad/staking/util/consensus_view.hpp"
  "monad/staking/util/constants.cpp"
  "monad/staking/util/constants.hpp"
  "monad/staking/util/delegator.cpp"
  "monad/staking/util/delegator.hpp"
  "monad/staking/util/secp256k1.cpp"
  "monad/staking/util/secp256k1.hpp"
  "monad/staking/util/staking_error.cpp"
  "monad/staking/util/staking_error.hpp"
  "monad/staking/util/val_execution.cpp"
  "monad/staking/util/val_execution.hpp"
  # monad/state2
  "monad/state2/proposal_state.hpp")

add_library(
  monad_execution_runloop OBJECT
  runloop/file_io.hpp
  runloop/file_io.cpp
  runloop/runloop_ethereum.cpp
  runloop/runloop_ethereum.hpp
  runloop/runloop_interface_monad.cpp
  runloop/runloop_interface_monad.h
  runloop/runloop_monad.cpp
  runloop/runloop_monad.hpp
  runloop/runloop_monad_ethblocks.cpp
  runloop/runloop_monad_ethblocks.hpp)

# ##############################################################################
# Precompiles — extracted into a standalone OBJECT library so that the zkvm
# build can reuse it without pulling in the full execution dependency tree.
# ##############################################################################

add_library(
  monad_precompiles OBJECT
  "ethereum/precompiles.cpp"
  "ethereum/precompiles.hpp"
  "ethereum/precompiles_gas_cost_impl.cpp"
  "ethereum/precompiles_bls12.cpp"
  "ethereum/precompiles_bls12.hpp"
)

target_include_directories(
  monad_execution_ethereum
  PUBLIC ${CATEGORY_MAIN_DIR}
  PUBLIC ${CMAKE_CURRENT_BINARY_DIR}/test
  PRIVATE ${Boost_INCLUDE_DIRS}
  PUBLIC ${cthash_SOURCE_DIR}/include
  PRIVATE ${silkpre_SOURCE_DIR}/lib)

target_include_directories(
  monad_execution_native
  PUBLIC ${CATEGORY_MAIN_DIR}
  PUBLIC ${CMAKE_CURRENT_BINARY_DIR}/test
  PRIVATE ${Boost_INCLUDE_DIRS})

target_compile_definitions(
  monad_execution_ethereum PUBLIC MONAD_CXX_CTYPES_USE_EVMC_HPP
                                  MONAD_CXX_CTYPES_USE_MONAD_INTS)

target_compile_definitions(
  monad_execution_native PUBLIC MONAD_CXX_CTYPES_USE_EVMC_HPP
                                MONAD_CXX_CTYPES_USE_MONAD_INTS)

target_compile_definitions(
  monad_execution_runloop PUBLIC MONAD_CXX_CTYPES_USE_EVMC_HPP
                                 MONAD_CXX_CTYPES_USE_INTX)

target_include_directories(
  monad_precompiles
  PUBLIC ${CATEGORY_MAIN_DIR}
  PUBLIC ${silkpre_SOURCE_DIR}/lib
  PUBLIC ${monad_crypto_SOURCE_DIR}/src)

target_link_libraries(
  monad_precompiles
  PUBLIC monad-vm
  PUBLIC monad_core
  PUBLIC monad_crypto
  PUBLIC blst::blst
  PUBLIC c-kzg-4844
  PRIVATE PkgConfig::crypto++
  PUBLIC ethash::keccak
  PUBLIC evmc
  PUBLIC immer
  PUBLIC intx::intx
  PUBLIC nlohmann_json::nlohmann_json
  PUBLIC silkpre
  PUBLIC unordered_dense)
monad_compile_options(monad_precompiles)

target_link_libraries(
  monad_execution_ethereum
  PUBLIC monad-vm
  PUBLIC monad_core
  PUBLIC monad_trie
  PUBLIC blst::blst
  PRIVATE Boost::fiber
  PRIVATE Boost::json
  PUBLIC c-kzg-4844
  PRIVATE monad_crypto
  PRIVATE PkgConfig::brotli
  PRIVATE secp256k1
  PUBLIC evmc
  PUBLIC immer
  PUBLIC intx::intx
  PUBLIC nlohmann_json::nlohmann_json
  PUBLIC quill::quill
  PRIVATE silkpre
  PUBLIC unordered_dense
  PUBLIC TBB::tbb)
monad_compile_options(monad_execution_ethereum)

target_link_options(monad_execution_ethereum PRIVATE LINKER:-z,defs)

target_link_libraries(
  monad_execution_native
  PUBLIC monad_execution_ethereum
  PUBLIC monad_core
  PUBLIC monad_trie
  PUBLIC evmc
  PUBLIC magic_enum::magic_enum
  PUBLIC secp256k1
  PUBLIC quill::quill)
monad_compile_options(monad_execution_native)

# graph_eval's IREE kernels, compiled ahead of time and embedded in kernel.cpp,
# and its compiler, which builds graphs as MLIR, compiles them with IREE and
# runs them. The interpreter doesn't use either, so they're only built with
# MONAD_GRAPH_EVAL_IREE
if(MONAD_GRAPH_EVAL_IREE)
  target_sources(
    monad_execution_native
    PRIVATE "monad/graph_eval/compiler.cpp" "monad/graph_eval/compiler.hpp"
            "monad/graph_eval/kernel.cpp" "monad/graph_eval/kernel.hpp")
  target_link_libraries(monad_execution_native PRIVATE iree_compiler
                                                       iree::runtime::unified)

  set(GRAPH_EVAL_KERNELS_MLIR
      "${CMAKE_CURRENT_SOURCE_DIR}/monad/graph_eval/kernels.mlir")
  set(GRAPH_EVAL_KERNELS_VMFB
      "${CMAKE_CURRENT_BINARY_DIR}/graph_eval_kernels.vmfb")
  add_custom_command(
    OUTPUT "${GRAPH_EVAL_KERNELS_VMFB}"
    COMMAND "${MONAD_IREE_COMPILE}"
            --iree-hal-target-device=local
            --iree-hal-local-target-device-backends=llvm-cpu
            --iree-llvmcpu-target-cpu=${MONAD_IREE_TARGET_CPU}
            --iree-opt-data-tiling
            --iree-opt-level=O2
            "${GRAPH_EVAL_KERNELS_MLIR}" -o "${GRAPH_EVAL_KERNELS_VMFB}"
    # libIREECompiler.so is the actual compiler behind iree-compile
    DEPENDS "${GRAPH_EVAL_KERNELS_MLIR}" "${MONAD_IREE_COMPILE}"
            "${MONAD_IREE_BUILD_DIR}/lib/libIREECompiler.so"
    COMMENT "Compiling graph_eval kernels with IREE"
    VERBATIM)
  # Listing the .vmfb as a source attaches the command to the target;
  # OBJECT_DEPENDS rebuilds kernel.cpp when it changes
  target_sources(monad_execution_native PRIVATE "${GRAPH_EVAL_KERNELS_VMFB}")
  set_property(
    SOURCE "monad/graph_eval/kernel.cpp"
    APPEND PROPERTY OBJECT_DEPENDS "${GRAPH_EVAL_KERNELS_VMFB}")
  set_property(
    SOURCE "monad/graph_eval/kernel.cpp"
    APPEND
    PROPERTY COMPILE_DEFINITIONS
             "MONAD_GRAPH_EVAL_KERNELS_VMFB=\"${GRAPH_EVAL_KERNELS_VMFB}\"")
endif()

# graph_eval's Halide compiler, which builds graphs as Halide pipelines and
# compiles them in-process. The interpreter doesn't use it, so it's only built
# with MONAD_GRAPH_EVAL_HALIDE. It loads autoscheduler plugins from the Halide
# build at run time
if(MONAD_GRAPH_EVAL_HALIDE)
  target_sources(
    monad_execution_native
    PRIVATE "monad/graph_eval/halide_compiler.cpp"
            "monad/graph_eval/halide_compiler.hpp")
  target_link_libraries(monad_execution_native PRIVATE halide)
  set_property(
    SOURCE "monad/graph_eval/halide_compiler.cpp"
    APPEND
    PROPERTY
      COMPILE_DEFINITIONS
      "MONAD_HALIDE_AUTOSCHEDULERS_DIR=\"${MONAD_HALIDE_BUILD_DIR}/src/autoschedulers\"")
endif()

# graph_eval's XLA compiler, which builds graphs as HLO modules and compiles
# them in-process, with libmonad_xla.so. The interpreter doesn't use it, so
# it's only built with MONAD_GRAPH_EVAL_XLA
if(MONAD_GRAPH_EVAL_XLA)
  target_sources(
    monad_execution_native
    PRIVATE "monad/graph_eval/xla_compiler.cpp"
            "monad/graph_eval/xla_compiler.hpp")
  target_link_libraries(monad_execution_native PRIVATE monad_xla)
endif()

# The graph kernels use AVX-512: the int8 matmul kernels with VNNI, the
# interpreter's, Lite's and the fuse engines' with 64-bit multiplies and
# 64-byte vectors. Every validator's CPU is a Zen 4, which has them, although
# the rest of the build targets an older CPU. All of graph_eval gets it, not
# only the kernels' sources: the op kernels are inline templates in ops.hpp,
# which other graph_eval sources instantiate too, and the linker keeps any one
# of the copies. This comes after the toolchain's -march, so it takes
# precedence
set_property(
  SOURCE "monad/graph_eval/compiler.cpp"
         "monad/graph_eval/fine.cpp"
         "monad/graph_eval/fine_interpreter.cpp"
         "monad/graph_eval/fuse_claude.cpp"
         "monad/graph_eval/fuse_interpreted.cpp"
         "monad/graph_eval/graph.cpp"
         "monad/graph_eval/graph_eval.cpp"
         "monad/graph_eval/graph_eval_error.cpp"
         "monad/graph_eval/graphcode.cpp"
         "monad/graph_eval/halide_compiler.cpp"
         "monad/graph_eval/interpreter.cpp"
         "monad/graph_eval/kernel.cpp"
         "monad/graph_eval/lite_compiler.cpp"
         "monad/graph_eval/matmul.cpp"
         "monad/graph_eval/references.cpp"
         "monad/graph_eval/region_claude.cpp"
         "monad/graph_eval/tensor.cpp"
         "monad/graph_eval/xla_compiler.cpp"
  APPEND PROPERTY COMPILE_OPTIONS "-march=znver4")

target_link_libraries(
    monad_execution_runloop
    PUBLIC monad_execution_native)
monad_compile_options(monad_execution_runloop)

# ##############################################################################
# unit tests
# ##############################################################################
if(NOT CMAKE_CROSSCOMPILING)
  monad_add_test_folder("ethereum")
  monad_add_test_folder("monad")

  add_executable(
      monad_staking_contract_fuzzer
      "monad/staking/fuzzer/staking_contract_fuzzer.cpp")
  target_include_directories(
      monad_staking_contract_fuzzer
      PRIVATE "${CMAKE_BINARY_DIR}/test")
  target_link_libraries(
      monad_staking_contract_fuzzer
      PRIVATE monad_execution)
  monad_compile_options(monad_staking_contract_fuzzer)
endif()
