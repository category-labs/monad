// Copyright (C) 2025 Category Labs, Inc.
//
// This program is free software: you can redistribute it and/or modify
// it under the terms of the GNU General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.
//
// This program is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
// GNU General Public License for more details.
//
// You should have received a copy of the GNU General Public License
// along with this program.  If not, see <http://www.gnu.org/licenses/>.

#include <category/async/config.hpp>
#include <category/async/util.hpp>
#include <category/core/address.hpp>
#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/event/event_iterator.h>
#include <category/core/event/event_ring.h>
#include <category/core/event/event_ring_util.h>
#include <category/core/hex.hpp>
#include <category/core/int.hpp>
#include <category/core/keccak.hpp>
#include <category/core/runtime/uint256.hpp>
#include <category/execution/ethereum/block_hash_history.hpp>
#include <category/execution/ethereum/chain/blob_schedule.hpp>
#include <category/execution/ethereum/chain/chain.hpp>
#include <category/execution/ethereum/chain/chain_config.h>
#include <category/execution/ethereum/chain/ethereum_mainnet.hpp>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/contract/abi_encode.hpp>
#include <category/execution/ethereum/core/contract/abi_signatures.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/rlp/address_rlp.hpp>
#include <category/execution/ethereum/core/rlp/block_rlp.hpp>
#include <category/execution/ethereum/core/rlp/bytes_rlp.hpp>
#include <category/execution/ethereum/core/rlp/receipt_rlp.hpp>
#include <category/execution/ethereum/core/rlp/transaction_rlp.hpp>
#include <category/execution/ethereum/core/signature.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/core/units.hpp>
#include <category/execution/ethereum/core/withdrawal.hpp>
#include <category/execution/ethereum/create_contract_address.hpp>
#include <category/execution/ethereum/db/ordered_trie.hpp>
#include <category/execution/ethereum/db/test/commit_simple.hpp>
#include <category/execution/ethereum/db/trie_db.hpp>
#include <category/execution/ethereum/db/util.hpp>
#include <category/execution/ethereum/event/exec_event_ctypes.h>
#include <category/execution/ethereum/native_transfer_log.hpp>
#include <category/execution/ethereum/process_requests.hpp>
#include <category/execution/ethereum/reserve_balance.hpp>
#include <category/execution/ethereum/rlp/encode2.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state2/state_deltas.hpp>
#include <category/execution/ethereum/state3/account_state.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/trace/call_frame.hpp>
#include <category/execution/ethereum/trace/rlp/call_frame_rlp.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/trace/tracer_config.h>
#include <category/execution/monad/chain/chain_factory.hpp>
#include <category/execution/monad/chain/monad_chain.hpp>
#include <category/execution/monad/chain/monad_devnet.hpp>
#include <category/mpt/db.hpp>
#include <category/mpt/node_cache.hpp>
#include <category/mpt/ondisk_db_config.hpp>
#include <category/rpc/monad_executor.h>
#include <category/rpc/overrides.h>
#include <category/rpc/overrides.hpp>
#include <category/rpc/simulate_call_tracer.hpp>
#include <category/rpc/utils/response_size.hpp>
#include <category/vm/code.hpp>
#include <category/vm/evm/call_status.hpp>
#include <category/vm/evm/delegation.hpp>
#include <category/vm/evm/monad/revision.h>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/interpreter/intercode.hpp>
#include <category/vm/utils/evm-as.hpp>
#include <category/vm/utils/evm-as/compiler.hpp>
#include <category/vm/utils/evm-as/validator.hpp>
#include <category/vm/vm.hpp>

#include <test_resource_data.h>

#include <ankerl/unordered_dense.h>

#include <boost/fiber/future/promise.hpp>

#include <gtest/gtest.h>

#include <nlohmann/json.hpp>

#include <secp256k1.h>
#include <secp256k1_recovery.h>

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <deque>
#include <filesystem>
#include <format>
#include <limits>
#include <memory>
#include <optional>
#include <ranges>
#include <span>
#include <stdexcept>
#include <stdio.h>
#include <stdlib.h>
#include <string>
#include <tuple>
#include <utility>
#include <variant>
#include <vector>

#include <unistd.h>

using namespace monad;
using namespace monad::test;
using namespace monad::trace;
using namespace monad::literals;

namespace
{
    constexpr uint64_t node_lru_max_mem =
        10240 * mpt::NodeCache::AVERAGE_NODE_SIZE;
    constexpr unsigned max_timeout = std::numeric_limits<unsigned>::max();
    auto const rlp_finalized_id = rlp::encode_bytes32(bytes32_t{});
    auto const simulate_gas_limit = std::numeric_limits<uint64_t>::max();
    constexpr size_t simulate_max_blocks = 256;
    constexpr size_t simulate_max_output_size = 1024 * 1024; // 1 MB
    constexpr size_t call_tracer_max_size = 1024 * 1024; // 1 MB
    constexpr monad_prestate_tracer_config prestate_tracer_config{};
    constexpr bytes32_t transfer_sig =
        abi_encode_event_signature("Transfer(address,address,uint256)");

    uint256_t const devnet_chain_id =
        make_chain(CHAIN_CONFIG_MONAD_DEVNET)->get_chain_id();
    uint256_t const mainnet_chain_id =
        make_chain(CHAIN_CONFIG_ETHEREUM_MAINNET)->get_chain_id();

    using DevnetTraits = MonadTraits<MONAD_NEXT>;

    monad_byte_view to_byte_view(std::span<uint8_t const> const bytes)
    {
        return {.data = bytes.data(), .size = bytes.size()};
    }

    monad_eth_simulate_config
    default_simulate_config(monad_chain_config const chain_config)
    {
        return monad_eth_simulate_config{
            .chain_config = chain_config,
            .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            .max_output_size = simulate_max_output_size,
            .validation = true,
            .emit_native_transfer_logs = false,
            .event_record_opts = {
                .exec_event_ring = nullptr,
                .emit_mock_consensus_events = false}};
    }

    // Rebuilds a block header from the header fields of an eth_simulateV1
    // block, taking each optional field only if the block reports it.
    BlockHeader header_from_json(nlohmann::json const &block)
    {
        auto const str = [&](std::string const &key) {
            return block.at(key).get<std::string>();
        };
        auto const hash = [&](std::string const &key) {
            return from_hex<bytes32_t>(str(key)).value();
        };
        auto const bytes = [&](std::string const &key) {
            return from_hex(str(key)).value();
        };
        auto const u64 = [&](std::string const &key) -> uint64_t {
            return std::stoull(str(key), nullptr, 16);
        };
        auto const u256 = [&](std::string const &key) {
            return uint256_t::from_string(str(key));
        };
        auto const opt = [&](std::string const &key, auto const &parse) {
            return block.contains(key) ? std::optional{parse(key)}
                                       : std::nullopt;
        };
        // Copies the bytes of a fixed-size field.
        auto const fixed = [&](std::string const &key, auto &out) {
            byte_string const b = bytes(key);
            if (b.size() != out.size()) {
                throw std::invalid_argument(key);
            }
            std::ranges::copy(b, out.begin());
        };

        BlockHeader header{
            .parent_hash = hash("parentHash"),
            .ommers_hash = hash("sha3Uncles"),
            .state_root = hash("stateRoot"),
            .transactions_root = hash("transactionsRoot"),
            .receipts_root = hash("receiptsRoot"),
            .prev_randao = hash("mixHash"),
            .difficulty = u256("difficulty"),
            .number = u64("number"),
            .gas_limit = u64("gasLimit"),
            .gas_used = u64("gasUsed"),
            .timestamp = u64("timestamp"),
            .extra_data = bytes("extraData"),
            .beneficiary = from_hex<Address>(str("miner")).value(),
            .base_fee_per_gas = opt("baseFeePerGas", u256),
            .withdrawals_root = opt("withdrawalsRoot", hash),
            .blob_gas_used = opt("blobGasUsed", u64),
            .excess_blob_gas = opt("excessBlobGas", u64),
            .parent_beacon_block_root = opt("parentBeaconBlockRoot", hash),
            .requests_hash = opt("requestsHash", hash),
            .block_access_list_hash = opt("blockAccessListHash", hash),
            .slot_number = opt("slotNumber", u64),
        };
        fixed("logsBloom", header.logs_bloom);
        fixed("nonce", header.nonce);
        return header;
    }

    auto create_executor(std::string const &dbname)
    {
        monad_executor_pool_config const conf = {
            1, 2, max_timeout, max_timeout, 1000};
        unsigned const tx_exec_num_fibers = 10;
        return monad_executor_create(
            conf,
            conf,
            conf,
            tx_exec_num_fibers,
            node_lru_max_mem,
            dbname.c_str());
    }

    auto create_executor_with_timeouts(
        std::string const &dbname, unsigned const short_execution_timeout_ms,
        unsigned const long_execution_timeout_ms)
    {
        monad_executor_pool_config const short_conf = {
            1, 2, max_timeout, short_execution_timeout_ms, 1000};
        monad_executor_pool_config const long_conf = {
            1, 2, max_timeout, long_execution_timeout_ms, 1000};
        monad_executor_pool_config const block_conf = {
            1, 2, max_timeout, max_timeout, 1000};
        unsigned const tx_exec_num_fibers = 10;
        return monad_executor_create(
            short_conf,
            long_conf,
            block_conf,
            tx_exec_num_fibers,
            node_lru_max_mem,
            dbname.c_str());
    }

    std::vector<uint8_t> to_vec(byte_string const &bs)
    {
        std::vector<uint8_t> v{bs.begin(), bs.end()};
        return v;
    }

    BlockHeader
    slotnum_header(uint64_t const number, uint64_t const slot_number)
    {
        return BlockHeader{
            .number = number,
            .base_fee_per_gas = 0,
            .withdrawals_root = bytes32_t{},
            .blob_gas_used = 0,
            .excess_blob_gas = 0,
            .parent_beacon_block_root = bytes32_t{},
            .requests_hash = bytes32_t{},
            .block_access_list_hash = bytes32_t{},
            .slot_number = slot_number};
    }

    // Machine selects the db state machine: OnDiskMachine = slot-encoded,
    // MonadOnDiskMachine = page-encoded. The executor opens its own read-only
    // Db on dbname, so the on-disk encoding drives TrieRODb's read path.
    template <class Machine>
    struct EthCallEncodingFixture : public ::testing::Test
    {
        std::filesystem::path dbname;
        mpt::Db db;
        TrieDb tdb;
        vm::VM vm;

        EthCallEncodingFixture()
            : dbname{[] {
                std::string dbpath =
                    (MONAD_ASYNC_NAMESPACE::working_temporary_directory() /
                     "monad_eth_call_test1_XXXXXX")
                        .string();
                int const fd = ::mkstemp(dbpath.data());
                MONAD_ASSERT(fd != -1);
                MONAD_ASSERT(
                    -1 !=
                    ::ftruncate(
                        fd, static_cast<off_t>(8ULL * 1024 * 1024 * 1024)));
                ::close(fd);
                return std::filesystem::path{dbpath};
            }()}
            , db{std::make_unique<Machine>(),
                 mpt::OnDiskDbConfig{
                     .append = false,
                     .dbname_path = dbname,
                     .chunk_capacity = 24}}
            , tdb{db}
        {
        }

        ~EthCallEncodingFixture()
        {
            std::filesystem::remove(dbname);
        }

        void test_transfer_call_with_trace();
    };

    // Slot-encoded db (the common case) for the bulk of TEST_F tests.
    using EthCallFixture = EthCallEncodingFixture<OnDiskMachine>;

    struct callback_context
    {
        monad_executor_result *result;
        boost::fibers::promise<void> promise;

        ~callback_context()
        {
            monad_executor_result_release(result);
        }
    };

    void
    complete_callback(monad_executor_result *const result, void *const user)
    {
        auto *c = (callback_context *)user;

        c->result = result;
        c->promise.set_value();
    }

    // Signs `auth` as the EOA owning `secret_key` would.
    AuthorizationEntry
    sign_authorization(AuthorizationEntry auth, bytes32_t const &secret_key)
    {
        std::unique_ptr<secp256k1_context, void (*)(secp256k1_context *)> const
            context{
                secp256k1_context_create(SECP256K1_CONTEXT_SIGN),
                &secp256k1_context_destroy};
        MONAD_ASSERT(context);
        auto const hash =
            keccak256(rlp::encode_authorization_entry_for_signing(auth));
        secp256k1_ecdsa_recoverable_signature signature;
        MONAD_ASSERT(
            secp256k1_ecdsa_sign_recoverable(
                context.get(),
                &signature,
                hash.bytes,
                secret_key.bytes,
                nullptr,
                nullptr) == 1);
        uint8_t compact[64];
        int recovery_id = 0;
        MONAD_ASSERT(
            secp256k1_ecdsa_recoverable_signature_serialize_compact(
                context.get(), compact, &recovery_id, &signature) == 1);
        auth.sc.signature.r = load_be_unsafe<uint256_t>(compact);
        auth.sc.signature.s = load_be_unsafe<uint256_t>(compact + 32);
        auth.sc.signature.y_parity = static_cast<uint8_t>(recovery_id);
        return auth;
    }

    template <class Machine>
    void EthCallEncodingFixture<Machine>::test_transfer_call_with_trace()
    {
        for (uint64_t i = 0; i < 256; ++i) {
            commit_sequential(
                tdb, StateDeltas({}), {}, BlockHeader{.number = i});
        }

        BlockHeader const header{.number = 256};

        commit_sequential(
            tdb,
            StateDeltas(
                {{ADDR_A,
                  StateDelta{
                      .account =
                          {std::nullopt,
                           Account{
                               .balance = 20'000'000u,
                               .code_hash = NULL_HASH,
                               .nonce = 0x0}}}},
                 {ADDR_B,
                  StateDelta{
                      .account =
                          {std::nullopt,
                           Account{.balance = 0, .code_hash = NULL_HASH}}}}}),
            Code{},
            header);

        Transaction const tx{
            .max_fee_per_gas = 1,
            .gas_limit = 9'000'000u,
            .value = 0x10000,
            .to = ADDR_B,
        };
        auto const &from = ADDR_A;

        auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
        auto const rlp_header = to_vec(rlp::encode_block_header(header));
        auto const rlp_sender =
            to_vec(rlp::encode_address(std::make_optional(from)));
        auto const rlp_block_id = to_vec(rlp_finalized_id);

        auto *executor = create_executor(dbname.string());
        auto *state_override = monad_state_override_create();

        struct callback_context ctx;
        boost::fibers::future<void> f = ctx.promise.get_future();

        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_header),
            to_byte_view(rlp_sender),
            header.number,
            to_byte_view(rlp_block_id),
            state_override,
            complete_callback,
            (void *)&ctx,
            CALL_TRACER,
            call_tracer_max_size,
            prestate_tracer_config);
        f.get();

        EXPECT_EQ(
            ctx.result->status_code, std::to_underlying(CallStatus::Success));

        byte_string const rlp_call_frames(
            ctx.result->encoded_trace, ctx.result->encoded_trace_len);

        std::vector<CallFrame::Log> expected_logs;
        if constexpr (DevnetTraits::eip_7708_active()) {
            // EIP-7708: log this transfer
            expected_logs.push_back(
                {Receipt::Log{
                     .data = byte_string{store_be_as<bytes32_t>(
                         uint256_t{0x10000})},
                     .topics =
                         std::vector{
                             transfer_sig,
                             abi_encode_address(from),
                             abi_encode_address(ADDR_B),
                         },
                     .address = ETH_SYSTEM_ADDRESS},
                 0});
        }

        CallFrame const expected{
            .type = CallType::CALL,
            .flags = 0,
            .from = from,
            .to = ADDR_B,
            .value = 0x10000,
            // The executor runs the call with the transaction's gas limit
            // as-is, whether or not the client specified one: calls are
            // bounded by the pool's execution timeout, not by a gas clamp.
            .gas = tx.gas_limit,
            .gas_used = tx.gas_limit,
            .status = CallStatus::Success,
            .depth = 0,
            .logs = std::move(expected_logs),
        };

        byte_string_view view(rlp_call_frames);
        auto const call_frames = rlp::decode_call_frames(view);

        ASSERT_TRUE(call_frames.has_value());
        ASSERT_TRUE(call_frames.value().size() == 1);
        EXPECT_EQ(call_frames.value()[0], expected);

        // The discrepancy between `ctx.result->gas_used` and the `gas_used` in
        // the final CallFrame is expected. This is because Monad currently does
        // not support gas refund — refunds are always zero. As a result, the
        // `gas_used` in the final CallFrame always equals the gas limit.
        // However, `eth_call` returns the actual gas used (not the full gas
        // limit) to ensure `eth_estimateGas` remains usable.
        EXPECT_EQ(ctx.result->gas_refund, 0);
        EXPECT_EQ(ctx.result->gas_used, 21000);

        monad_state_override_destroy(state_override);
        monad_executor_destroy(executor);
    }
}

// Storage-reading tests run on both encodings: slot (pre-mip8) and page
// (post-mip8).
using EthCallMachines = ::testing::Types<OnDiskMachine, MonadOnDiskMachine>;
TYPED_TEST_SUITE(EthCallEncodingFixture, EthCallMachines);

TEST_F(EthCallFixture, simple_success_call)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    static constexpr auto from{
        0xf8636377b7a998b51a3cf2bd711b870b3ab0ad56_address};
    static constexpr auto to{
        0x5353535353535353535353535353535353535353_address};

    Transaction const tx{
        .sc = {.chain_id = devnet_chain_id},
        .gas_limit = 100000u,
        .to = to,
        .type = TransactionType::eip1559};
    BlockHeader const header{.number = 256};

    commit_sequential(tdb, StateDeltas({}), {}, header);

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(from)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        NOOP_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    EXPECT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    EXPECT_EQ(ctx.result->encoded_trace_len, 0);
    EXPECT_EQ(ctx.result->gas_refund, 0);
    EXPECT_EQ(ctx.result->gas_used, 21000);

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, destroy_with_queued_calls)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    static constexpr auto from{
        0xf8636377b7a998b51a3cf2bd711b870b3ab0ad56_address};
    static constexpr auto to{
        0x5353535353535353535353535353535353535353_address};

    // A bounded loop long enough to reach the VM's amortized deadline check
    // (PUSH2 512; JUMPDEST; PUSH1 1; SWAP1; SUB; DUP1; PUSH1 3; JUMPI; STOP).
    // With a zero execution budget in the short pool every call is cancelled
    // there and resubmitted to the long pool, so destruction has to drain
    // calls queued in both pools.
    byte_string const code = 0x6102005b600190038060035700_bytes;
    auto const code_hash = to_bytes(keccak256(code));
    Transaction const tx{
        .sc = {.chain_id = devnet_chain_id},
        .gas_limit = 9'000'000,
        .to = to,
        .type = TransactionType::eip1559};
    BlockHeader const header{.number = 256};

    commit_sequential(
        tdb,
        StateDeltas{
            {to,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = code_hash}}}}},
        Code{{code_hash, vm::make_shared_intercode(code)}},
        header);

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(from)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor =
        create_executor_with_timeouts(dbname.string(), 0, max_timeout);
    auto *state_override = monad_state_override_create();

    std::array<callback_context, 32> ctxs{};
    for (auto &ctx : ctxs) {
        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_header),
            to_byte_view(rlp_sender),
            header.number,
            to_byte_view(rlp_block_id),
            state_override,
            complete_callback,
            (void *)&ctx,
            NOOP_TRACER,
            call_tracer_max_size,
            prestate_tracer_config);
    }
    monad_executor_destroy(executor);

    for (auto const &ctx : ctxs) {
        EXPECT_EQ(
            ctx.result->status_code, std::to_underlying(CallStatus::Success));
    }

    monad_state_override_destroy(state_override);
}

TEST_F(EthCallFixture, insufficient_balance)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    static constexpr auto from{
        0xf8636377b7a998b51a3cf2bd711b870b3ab0ad56_address};
    static constexpr auto to{
        0x5353535353535353535353535353535353535353_address};

    Transaction const tx{
        .sc = {.chain_id = devnet_chain_id},
        .gas_limit = 100000u,
        .value = 1000000000000,
        .to = to,
        .type = TransactionType::eip1559};
    BlockHeader const header{.number = 256};

    commit_sequential(tdb, StateDeltas({}), {}, header);

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(from)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        NOOP_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    EXPECT_TRUE(
        ctx.result->status_code == std::to_underlying(CallStatus::Rejected));
    EXPECT_TRUE(std::strcmp(ctx.result->message, "insufficient balance") == 0);
    EXPECT_TRUE(ctx.result->encoded_trace_len == 0);
    EXPECT_EQ(ctx.result->gas_refund, 0);
    EXPECT_EQ(ctx.result->gas_used, 0);

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, on_proposed_block)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    static constexpr auto from{
        0xf8636377b7a998b51a3cf2bd711b870b3ab0ad56_address};
    static constexpr auto to{
        0x5353535353535353535353535353535353535353_address};

    Transaction const tx{
        .sc = {.chain_id = devnet_chain_id},
        .gas_limit = 100000u,
        .to = to,
        .type = TransactionType::eip1559};
    BlockHeader const header{.number = 256};

    commit_simple(tdb, StateDeltas({}), {}, bytes32_t{256}, header);
    tdb.set_block_and_prefix(header.number, bytes32_t{256});

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(from)));
    auto const rlp_block_id = to_vec(rlp::encode_bytes32(bytes32_t{256}));

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        NOOP_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    EXPECT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    EXPECT_EQ(ctx.result->encoded_trace_len, 0);
    EXPECT_EQ(ctx.result->gas_refund, 0);
    EXPECT_EQ(ctx.result->gas_used, 21000);

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_call_slot_number)
{
    if constexpr (!DevnetTraits::eip_7843_active()) {
        GTEST_SKIP() << "devnet revision lacks EIP-7843";
    }
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    static constexpr auto sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr auto contract_address =
        0x00000000000000000000000000000000aaaaaaaa_address;

    using namespace monad::vm::utils;
    auto eb = evm_as::amsterdam();
    eb.slotnum().push0().mstore().return_(0, 32);
    std::vector<uint8_t> compiled{};
    ASSERT_TRUE(evm_as::validate(eb));
    evm_as::compile(eb, compiled);

    byte_string const contract_code{compiled.data(), compiled.size()};
    auto const contract_code_hash = to_bytes(keccak256(contract_code));
    auto const contract_icode = vm::make_shared_intercode(contract_code);

    // eth_call reads round/slot_number from the header passed over FFI
    uint64_t const round = 1234;
    BlockHeader const header = slotnum_header(256, round);

    commit_simple(
        tdb,
        StateDeltas(
            {{contract_address,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0, .code_hash = contract_code_hash}}}}}),
        Code{{contract_code_hash, contract_icode}},
        bytes32_t{256},
        header,
        {},
        {},
        {},
        {},
        {},
        std::vector<Withdrawal>{});
    tdb.set_block_and_prefix(header.number, bytes32_t{256});

    Transaction const tx{
        .gas_limit = 100000u,
        .to = contract_address,
        .type = TransactionType::eip1559};

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(sender)));
    auto const rlp_block_id = to_vec(rlp::encode_bytes32(bytes32_t{256}));

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        256,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        NOOP_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    ASSERT_TRUE(
        ctx.result->status_code == std::to_underlying(CallStatus::Success));
    ASSERT_EQ(ctx.result->output_data_len, sizeof(bytes32_t));

    bytes32_t result;
    std::memcpy(result.bytes, ctx.result->output_data, sizeof(bytes32_t));
    EXPECT_EQ(result, store_be_as<bytes32_t>(uint256_t{round}));

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, blockhash_before_fork)
{
    using namespace monad::vm::utils;

    // The behavior in evmc is that, if eip-2935 is
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    static constexpr auto from{
        0xf8636377b7a998b51a3cf2bd711b870b3ab0ad56_address};

    constexpr std::array<uint64_t, 7> blockhash_blocks{
        0, 255, 200, 100, 180, 195, 11};
    constexpr size_t output_buffer_size = blockhash_blocks.size() * 32;

    // create a contract which, on init, invokes blockhash
    auto eb = evm_as::prague();
    uint64_t offset = 0;
    for (uint64_t const b : blockhash_blocks) {
        eb.push(b).blockhash().push(offset).mstore();
        offset += 32;
    }
    eb.push(output_buffer_size).push0().return_();

    std::vector<uint8_t> bytecode{};
    ASSERT_TRUE(evm_as::validate(eb));
    evm_as::compile(eb, bytecode);

    Transaction const tx{
        .sc = {.chain_id = devnet_chain_id},
        .gas_limit = 100000u,
        .to = std::nullopt,
        .type = TransactionType::eip1559,
        .data = byte_string{bytecode.data(), bytecode.size()}};
    BlockHeader const header{.number = 256};

    commit_simple(tdb, StateDeltas({}), {}, bytes32_t{256}, header);
    tdb.set_block_and_prefix(header.number, bytes32_t{256});

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(from)));
    auto const rlp_block_id = to_vec(rlp::encode_bytes32(bytes32_t{256}));

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        NOOP_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    EXPECT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_EQ(ctx.result->output_data_len, output_buffer_size);

    // BLOCKHASH outputs are packed in a buffer, 32 bytes each. Iterate over and
    // check against expected. note that order matters here.
    uint8_t const *output_ptr = ctx.result->output_data;
    for (uint64_t const b : blockhash_blocks) {
        auto const actual_hash = to_bytes(byte_string_view{output_ptr, 32});
        auto const expected_hash = to_bytes(
            keccak256(rlp::encode_block_header(BlockHeader{.number = b})));
        EXPECT_EQ(actual_hash, expected_hash);
        output_ptr += 32;
    }

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, failed_to_read)
{
    using namespace monad::vm::utils;

    // missing 256 previous blocks
    tdb.reset_root(load_header(nullptr, db, BlockHeader{.number = 1199}), 1199);
    for (uint64_t i = 1200; i < 1256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    static constexpr auto from{
        0xf8636377b7a998b51a3cf2bd711b870b3ab0ad56_address};

    // create bytecode that is deployed and calls blockhash on 1000, which is
    // one of the missing blocks
    auto eb = evm_as::prague();
    eb.push(1000).blockhash().push0().mstore().push(0x20).push0().return_();
    std::vector<uint8_t> bytecode{};
    ASSERT_TRUE(evm_as::validate(eb));
    evm_as::compile(eb, bytecode);
    Transaction const tx{
        .sc = {.chain_id = devnet_chain_id},
        .gas_limit = 100000u,
        .to = std::nullopt,
        .type = TransactionType::eip1559,
        .data = byte_string{bytecode.data(), bytecode.size()}};
    BlockHeader const header{.number = 1256};

    commit_sequential(tdb, StateDeltas({}), {}, header);

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(from)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        NOOP_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    EXPECT_EQ(
        ctx.result->status_code, std::to_underlying(CallStatus::InternalError));
    EXPECT_STREQ(ctx.result->message, "blockhash: error querying DB");
    EXPECT_EQ(ctx.result->encoded_trace_len, 0);
    EXPECT_EQ(ctx.result->gas_refund, 0);
    EXPECT_EQ(ctx.result->gas_used, 0);

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, contract_deployment_success)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    static constexpr auto from = Address{};

    byte_string const tx_data =
        0x604580600e600039806000f350fe7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe03601600081602082378035828234f58015156039578182fd5b8082525050506014600cf3_bytes;

    Transaction const tx{.gas_limit = 200000u, .data = tx_data};
    BlockHeader const header{.number = 256};

    commit_sequential(tdb, StateDeltas({}), {}, header);

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(from)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        NOOP_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    byte_string const deployed_code_bytes =
        0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe03601600081602082378035828234f58015156039578182fd5b8082525050506014600cf3_bytes;

    std::vector<uint8_t> const deployed_code_vec = {
        deployed_code_bytes.data(),
        deployed_code_bytes.data() + deployed_code_bytes.size()};

    EXPECT_TRUE(
        ctx.result->status_code == std::to_underlying(CallStatus::Success));

    std::vector<uint8_t> const returned_code_vec(
        ctx.result->output_data,
        ctx.result->output_data + ctx.result->output_data_len);
    EXPECT_EQ(returned_code_vec, deployed_code_vec);
    EXPECT_EQ(ctx.result->encoded_trace_len, 0);
    EXPECT_EQ(ctx.result->gas_refund, 0);
    EXPECT_EQ(ctx.result->gas_used, 68'129);

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, assertion_exception_depth1)
{
    auto const from = ADDR_A;
    auto const to = ADDR_B;

    commit_sequential(
        tdb,
        StateDeltas(
            {{from,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 1, .code_hash = NULL_HASH}}}},
             {to,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = std::numeric_limits<uint256_t>::max(),
                           .code_hash = NULL_HASH}}}}}),
        Code{},
        BlockHeader{.number = 0});

    Transaction const tx{
        .gas_limit = 21'000u,
        .value = 1,
        .to = to,
        .data = {},
    };

    BlockHeader const header{.number = 0};

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(from)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        NOOP_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    EXPECT_EQ(
        ctx.result->status_code, std::to_underlying(CallStatus::InternalError));
    EXPECT_TRUE(std::strcmp(ctx.result->message, "balance overflow") == 0);
    EXPECT_EQ(ctx.result->output_data_len, 0);
    EXPECT_EQ(ctx.result->encoded_trace_len, 0);
    EXPECT_EQ(ctx.result->gas_refund, 0);
    EXPECT_EQ(ctx.result->gas_used, 0);

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, assertion_exception_depth2)
{
    auto const addr1 = Address{253};
    auto const addr2 = Address{254};
    auto const addr3 = Address{255};

    EXPECT_EQ(addr3.bytes[19], 255);
    for (size_t i = 0; i < 19; ++i) {
        EXPECT_EQ(addr3.bytes[i], 0);
    }

    // PUSH0
    // PUSH0
    // PUSH0
    // PUSH0
    // PUSH1 2
    // PUSH1 addr3
    // GAS
    // CALL
    auto const code2 = 0x59595959600260FF5AF1_bytes;
    auto const hash2 = to_bytes(keccak256(code2));
    auto const icode2 = vm::make_shared_intercode(code2);

    commit_sequential(
        tdb,
        StateDeltas(
            {{addr1,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 1, .code_hash = NULL_HASH}}}},
             {addr2,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 1, .code_hash = hash2}}}},
             {addr3,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = std::numeric_limits<uint256_t>::max() - 1,
                           .code_hash = NULL_HASH}}}}}),
        Code{{hash2, icode2}},
        BlockHeader{.number = 0});

    Transaction const tx{
        .sc = {.chain_id = devnet_chain_id},
        .gas_limit = 1'000'000u,
        .value = 1,
        .to = addr2,
        .type = TransactionType::eip1559,
    };

    BlockHeader const header{.number = 0};

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(addr1)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        NOOP_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    EXPECT_EQ(
        ctx.result->status_code, std::to_underlying(CallStatus::InternalError));
    EXPECT_TRUE(std::strcmp(ctx.result->message, "balance overflow") == 0);
    EXPECT_EQ(ctx.result->output_data_len, 0);
    EXPECT_EQ(ctx.result->encoded_trace_len, 0);
    EXPECT_EQ(ctx.result->gas_refund, 0);
    EXPECT_EQ(ctx.result->gas_used, 0);

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

// Regression test: eth_call's state-override feature lets a caller set an
// account's code directly, bypassing the max-code-size checks that normally
// run during contract creation. Overriding an account's code with something
// larger than Intercode's representable size limit must fail gracefully
// (CallStatus::InternalError) rather than aborting the whole executor
// process. See Intercode::allocate_padded's MONAD_ASSERT_THROW.
TEST_F(EthCallFixture, state_override_oversized_code_fails_gracefully)
{
    auto const from = ADDR_A;
    auto const to = ADDR_B;

    commit_sequential(
        tdb,
        StateDeltas(
            {{from,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 1'000'000, .code_hash = NULL_HASH}}}},
             {to,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 0, .code_hash = NULL_HASH}}}}}),
        Code{},
        BlockHeader{.number = 0});

    Transaction const tx{
        .gas_limit = 1'000'000u,
        .to = to,
    };

    BlockHeader const header{.number = 0};

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(from)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    std::vector<uint8_t> const oversized_code(
        *vm::interpreter::code_size_t::max() + 1, uint8_t{0});
    add_override_address(state_override, to.bytes, sizeof(Address));
    set_override_code(
        state_override,
        to.bytes,
        sizeof(Address),
        oversized_code.data(),
        oversized_code.size());

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        NOOP_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    EXPECT_EQ(
        ctx.result->status_code, std::to_underlying(CallStatus::InternalError));
    EXPECT_STREQ(
        ctx.result->message, "Code size exceeds maximum representable value");
    EXPECT_EQ(ctx.result->output_data_len, 0);
    EXPECT_EQ(ctx.result->encoded_trace_len, 0);
    EXPECT_EQ(ctx.result->gas_refund, 0);
    EXPECT_EQ(ctx.result->gas_used, 0);

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, loop_out_of_gas)
{
    auto const code = 0x5B5F56_bytes;
    auto const code_hash = to_bytes(keccak256(code));
    auto const icode = monad::vm::make_shared_intercode(code);

    auto const ca = 0xaaaf5374fce5edbc8e2a8697c15331677e6ebf0b_address;

    commit_sequential(
        tdb,
        StateDeltas(
            {{ca,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 0x1b58, .code_hash = code_hash}}}}}),
        Code{{code_hash, icode}},
        BlockHeader{.number = 0});

    Transaction const tx{.gas_limit = 100000u, .to = ca, .data = {}};

    BlockHeader const header{.number = 0};

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender = to_vec(rlp::encode_address(std::make_optional(ca)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        NOOP_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    EXPECT_TRUE(
        ctx.result->status_code == std::to_underlying(CallStatus::OutOfGas));
    EXPECT_EQ(ctx.result->output_data_len, 0);
    EXPECT_EQ(ctx.result->encoded_trace_len, 0);
    EXPECT_EQ(ctx.result->gas_refund, 0);
    EXPECT_EQ(ctx.result->gas_used, 100000u);

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, expensive_read_out_of_gas)
{
    auto const code =
        from_hex(
            "0x60806040526004361061007a575f3560e01c8063c3d0f1d01161004d578063c3"
            "d0f1d014610110578063c7c41c7514610138578063d0e30db014610160578063e7"
            "c9063e1461016a5761007a565b8063209652551461007e57806356cde25b146100"
            "a8578063819eb9bb146100e4578063c252ba36146100fa575b5f5ffd5b34801561"
            "0089575f5ffd5b50610092610194565b60405161009f91906103c0565b60405180"
            "910390f35b3480156100b3575f5ffd5b506100ce60048036038101906100c99190"
            "610407565b61019d565b6040516100db91906104fc565b60405180910390f35b34"
            "80156100ef575f5ffd5b506100f861024c565b005b348015610105575f5ffd5b50"
            "61010e610297565b005b34801561011b575f5ffd5b506101366004803603810190"
            "6101319190610407565b6102ec565b005b348015610143575f5ffd5b5061015e60"
            "04803603810190610159919061051c565b610321565b005b610168610341565b00"
            "5b348015610175575f5ffd5b5061017e61037c565b60405161018b91906103c056"
            "5b60405180910390f35b5f600354905090565b60605f83836101ac919061057456"
            "5b67ffffffffffffffff8111156101c5576101c46105a7565b5b60405190808252"
            "80602002602001820160405280156101f357816020016020820280368337808201"
            "91505090505b5090505f8490505b838110156102415760045f8281526020019081"
            "526020015f2054828281518110610228576102276105d4565b5b60200260200101"
            "818152505080806001019150506101fb565b508091505092915050565b5f61028c"
            "576040517f08c379a0000000000000000000000000000000000000000000000000"
            "0000000081526004016102839061065b565b60405180910390fd5b61162e600181"
            "905550565b5f5f90505b7fffffffffffffffffffffffffffffffffffffffffffff"
            "ffffffffffffffffffff8110156102e95760015460045f83815260200190815260"
            "20015f2081905550808060010191505061029c565b50565b5f8290505b81811015"
            "61031c578060045f8381526020019081526020015f208190555080806001019150"
            "506102f1565b505050565b6002548110610336578060028190555061033e565b80"
            "6003819055505b50565b7fe1fffcc4923d04b559f4d29a8bfc6cda04eb5b0d3c46"
            "0751c2402c5c5cc9109c33346040516103729291906106b8565b60405180910390"
            "a1565b5f607b6003819055505f60ff90505f613039905080825d815c6040518181"
            "52602081602083015e602081f35b5f819050919050565b6103ba816103a8565b82"
            "525050565b5f6020820190506103d35f8301846103b1565b92915050565b5f5ffd"
            "5b6103e6816103a8565b81146103f0575f5ffd5b50565b5f813590506104018161"
            "03dd565b92915050565b5f5f6040838503121561041d5761041c6103d9565b5b5f"
            "61042a858286016103f3565b925050602061043b858286016103f3565b91505092"
            "50929050565b5f81519050919050565b5f82825260208201905092915050565b5f"
            "819050602082019050919050565b610477816103a8565b82525050565b5f610488"
            "838361046e565b60208301905092915050565b5f602082019050919050565b5f61"
            "04aa82610445565b6104b4818561044f565b93506104bf8361045f565b805f5b83"
            "8110156104ef5781516104d6888261047d565b97506104e183610494565b925050"
            "6001810190506104c2565b5085935050505092915050565b5f6020820190508181"
            "035f83015261051481846104a0565b905092915050565b5f602082840312156105"
            "31576105306103d9565b5b5f61053e848285016103f3565b91505092915050565b"
            "7f4e487b7100000000000000000000000000000000000000000000000000000000"
            "5f52601160045260245ffd5b5f61057e826103a8565b9150610589836103a8565b"
            "92508282039050818111156105a1576105a0610547565b5b92915050565b7f4e48"
            "7b71000000000000000000000000000000000000000000000000000000005f5260"
            "4160045260245ffd5b7f4e487b7100000000000000000000000000000000000000"
            "0000000000000000005f52603260045260245ffd5b5f8282526020820190509291"
            "5050565b7f6a7573742074657374696e67206572726f72206d6573736167657300"
            "000000005f82015250565b5f610645601b83610601565b91506106508261061156"
            "5b602082019050919050565b5f6020820190508181035f83015261067281610639"
            "565b9050919050565b5f73ffffffffffffffffffffffffffffffffffffffff8216"
            "9050919050565b5f6106a282610679565b9050919050565b6106b281610698565b"
            "82525050565b5f6040820190506106cb5f8301856106a9565b6106d86020830184"
            "6103b1565b939250505056fea26469706673582212202210aaae8cb738bbb3e073"
            "496288d456725b3fbcf0489d86bd53a8f79be4091764736f6c634300081e0033")
            .value();
    auto const code_hash = to_bytes(keccak256(code));
    auto const icode = monad::vm::make_shared_intercode(code);

    auto const ca = 0xaaaf5374fce5edbc8e2a8697c15331677e6ebf0b_address;

    commit_sequential(
        tdb,
        StateDeltas(
            {{ca,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 0x1b58, .code_hash = code_hash}}}}}),
        Code{{code_hash, icode}},
        BlockHeader{.number = 0});

    auto const data =
        0x56cde25b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e20_bytes;
    Transaction const tx{.gas_limit = 30'000'000u, .to = ca, .data = data};

    BlockHeader const header{.number = 0};

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender = to_vec(rlp::encode_address(std::make_optional(ca)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        NOOP_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    EXPECT_TRUE(
        ctx.result->status_code == std::to_underlying(CallStatus::OutOfGas));
    EXPECT_EQ(ctx.result->output_data_len, 0);
    EXPECT_EQ(ctx.result->encoded_trace_len, 0);
    EXPECT_EQ(ctx.result->gas_refund, 0);
    EXPECT_EQ(ctx.result->gas_used, 30'000'000u);

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, from_contract_account)
{
    auto const code =
        0x6000600155600060025560006003556000600455600060055500_bytes;
    auto const code_hash = to_bytes(keccak256(code));
    auto const icode = monad::vm::make_shared_intercode(code);

    auto const ca = 0xaaaf5374fce5edbc8e2a8697c15331677e6ebf0b_address;

    commit_sequential(
        tdb,
        StateDeltas(
            {{ca,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 0x1b58, .code_hash = code_hash}}}}}),
        Code{{code_hash, icode}},
        BlockHeader{.number = 0});

    Transaction const tx{
        .gas_limit = 100000u, .to = ca, .data = 0x60025560_bytes};

    BlockHeader const header{.number = 0};

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender = to_vec(rlp::encode_address(std::make_optional(ca)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        NOOP_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    EXPECT_TRUE(
        ctx.result->status_code == std::to_underlying(CallStatus::Success));
    EXPECT_EQ(ctx.result->output_data_len, 0);
    EXPECT_EQ(ctx.result->encoded_trace_len, 0);
    EXPECT_EQ(ctx.result->gas_refund, 0);
    EXPECT_EQ(ctx.result->gas_used, 29594);

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, concurrent_eth_calls)
{
    auto const ca = 0xaaaf5374fce5edbc8e2a8697c15331677e6ebf0b_address;

    for (uint64_t i = 0; i < 300; ++i) {
        if (i == 200) {
            auto const code =
                0x6000600155600060025560006003556000600455600060055500_bytes;
            auto const code_hash = to_bytes(keccak256(code));
            auto const icode = monad::vm::make_shared_intercode(code);

            commit_sequential(
                tdb,
                StateDeltas(
                    {{ca,
                      StateDelta{
                          .account =
                              {std::nullopt,
                               Account{
                                   .balance = 0x1b58,
                                   .code_hash = code_hash}}}}}),
                Code{{code_hash, icode}},
                BlockHeader{.number = i});
        }
        else {
            commit_sequential(
                tdb, StateDeltas({}), {}, BlockHeader{.number = i});
        }
    }

    Transaction const tx{
        .gas_limit = 100000u, .to = ca, .data = 0x60025560_bytes};

    auto *executor = create_executor(dbname.string());

    std::deque<std::unique_ptr<callback_context>> ctxs;
    std::deque<boost::fibers::future<void>> futures;
    std::deque<monad_state_override *> state_overrides;

    for (uint64_t b = 200; b < 300; ++b) {
        auto &ctx = ctxs.emplace_back(std::make_unique<callback_context>());
        futures.emplace_back(ctx->promise.get_future());
        auto *const state_override =
            state_overrides.emplace_back(monad_state_override_create());

        BlockHeader const header{.number = b};

        auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
        auto const rlp_header = to_vec(rlp::encode_block_header(header));
        auto const rlp_sender =
            to_vec(rlp::encode_address(std::make_optional(ca)));
        auto const rlp_block_id = to_vec(rlp_finalized_id);

        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_header),
            to_byte_view(rlp_sender),
            header.number,
            to_byte_view(rlp_block_id),
            state_override,
            complete_callback,
            (void *)ctx.get(),
            NOOP_TRACER,
            call_tracer_max_size,
            prestate_tracer_config);
    }

    for (auto [ctx, f, state_override] :
         std::views::zip(ctxs, futures, state_overrides)) {
        f.get();

        EXPECT_TRUE(
            ctx->result->status_code ==
            std::to_underlying(CallStatus::Success));
        EXPECT_EQ(ctx->result->output_data_len, 0);
        EXPECT_EQ(ctx->result->encoded_trace_len, 0);
        EXPECT_EQ(ctx->result->gas_refund, 0);
        EXPECT_EQ(ctx->result->gas_used, 29594);

        monad_state_override_destroy(state_override);
    }

    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, transfer_success_with_call_trace)
{
    test_transfer_call_with_trace();
}

namespace
{
    // Shared setup for the timeout tests: a funded sender, a recipient, a
    // contract that loops forever (JUMPDEST PUSH0 JUMP) bounded only by
    // gas, and a contract that runs a bounded counting loop of a few
    // thousand opcodes (enough to guarantee the VM's amortized deadline
    // check fires) and then stops.
    constexpr auto TIMEOUT_LOOP_ADDR =
        0x00000000000000000000000000000000100b100b_address;
    constexpr auto BOUNDED_LOOP_ADDR =
        0x00000000000000000000000000000000200b200b_address;

    template <class Fixture>
    BlockHeader commit_timeout_test_state(Fixture &fix)
    {
        for (uint64_t i = 0; i < 256; ++i) {
            commit_sequential(
                fix.tdb, StateDeltas({}), {}, BlockHeader{.number = i});
        }

        BlockHeader const header{.number = 256};
        auto const loop_code = 0x5b5f56_bytes;
        auto const loop_code_hash = to_bytes(keccak256(loop_code));
        // PUSH2 512; JUMPDEST; PUSH1 1; SWAP1; SUB; DUP1; PUSH1 3; JUMPI;
        // STOP — counts 512 iterations (~3.5k opcodes) and returns.
        auto const bounded_loop_code = 0x6102005b600190038060035700_bytes;
        auto const bounded_loop_code_hash =
            to_bytes(keccak256(bounded_loop_code));

        commit_sequential(
            fix.tdb,
            StateDeltas(
                {{ADDR_A,
                  StateDelta{
                      .account =
                          {std::nullopt,
                           Account{
                               .balance = std::numeric_limits<uint256_t>::max(),
                               .code_hash = NULL_HASH,
                               .nonce = 0x0}}}},
                 {ADDR_B,
                  StateDelta{
                      .account =
                          {std::nullopt,
                           Account{.balance = 0, .code_hash = NULL_HASH}}}},
                 {TIMEOUT_LOOP_ADDR,
                  StateDelta{
                      .account =
                          {std::nullopt,
                           Account{
                               .balance = 0, .code_hash = loop_code_hash}}}},
                 {BOUNDED_LOOP_ADDR,
                  StateDelta{
                      .account =
                          {std::nullopt,
                           Account{
                               .balance = 0,
                               .code_hash = bounded_loop_code_hash}}}}}),
            Code{
                {loop_code_hash, monad::vm::make_shared_intercode(loop_code)},
                {bounded_loop_code_hash,
                 monad::vm::make_shared_intercode(bounded_loop_code)}},
            header);
        return header;
    }

    monad_executor_result const *submit_and_wait(
        monad_executor *const executor, Transaction const &tx,
        BlockHeader const &header, callback_context &ctx)
    {
        auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
        auto const rlp_header = to_vec(rlp::encode_block_header(header));
        auto const rlp_sender =
            to_vec(rlp::encode_address(std::make_optional(ADDR_A)));
        auto const rlp_block_id = to_vec(rlp_finalized_id);

        auto *state_override = monad_state_override_create();
        boost::fibers::future<void> f = ctx.promise.get_future();

        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_header),
            to_byte_view(rlp_sender),
            header.number,
            to_byte_view(rlp_block_id),
            state_override,
            complete_callback,
            (void *)&ctx,
            NOOP_TRACER,
            call_tracer_max_size,
            prestate_tracer_config);
        f.get();

        monad_state_override_destroy(state_override);
        return ctx.result;
    }
}

TEST_F(EthCallFixture, queue_timeout_reported_when_expired_at_pickup)
{
    auto const header = commit_timeout_test_state(*this);

    // Zero queue budget in the short pool: the call is picked up with its
    // queue wait already over the limit and is rejected with the queue
    // timeout error, without executing and without escalating (the
    // effectively unlimited execution budgets never come into play).
    monad_executor_pool_config const short_conf = {1, 2, 0, max_timeout, 1000};
    monad_executor_pool_config const default_conf = {
        1, 2, max_timeout, max_timeout, 1000};
    auto *executor = monad_executor_create(
        short_conf,
        default_conf,
        default_conf,
        10,
        node_lru_max_mem,
        dbname.string().c_str());

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 9'000'000u,
        .value = 0x10000,
        .to = ADDR_B,
    };

    callback_context ctx;
    auto const *result = submit_and_wait(executor, tx, header, ctx);

    EXPECT_EQ(result->status_code, std::to_underlying(CallStatus::Rejected));
    ASSERT_NE(result->message, nullptr);
    EXPECT_STREQ(
        result->message,
        "failure to execute eth_call: queuing time exceeded timeout "
        "threshold");

    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, timeout_in_short_pool_escalates_to_long_pool)
{
    auto const header = commit_timeout_test_state(*this);

    // Zero execution budget in the short pool, effectively unlimited in the
    // long pool, against a bounded loop long enough to hit the VM's
    // deadline check: the call is cancelled mid-run in the short pool,
    // escalates, and must then succeed, not fail with a timeout.
    auto *executor =
        create_executor_with_timeouts(dbname.string(), 0, max_timeout);

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 9'000'000u,
        .to = BOUNDED_LOOP_ADDR,
    };

    callback_context ctx;
    auto const *result = submit_and_wait(executor, tx, header, ctx);

    EXPECT_EQ(result->status_code, std::to_underlying(CallStatus::Success));
    EXPECT_GT(result->gas_used, 21000);

    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, execution_cancelled_by_deadline_mid_run)
{
    auto const header = commit_timeout_test_state(*this);

    // 150ms execution budget per pool against a contract that loops for far
    // longer than that if not cancelled: the VM's deadline check must abort
    // execution mid-run in the short pool, the escalated attempt must abort
    // again in the long pool, and the timeout is reported. The test
    // completing at all (in well under a second, not minutes) demonstrates
    // the mid-execution cancellation.
    auto *executor = create_executor_with_timeouts(dbname.string(), 150, 150);

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 50'000'000'000u,
        .to = TIMEOUT_LOOP_ADDR,
    };

    callback_context ctx;
    auto const *result = submit_and_wait(executor, tx, header, ctx);

    EXPECT_EQ(result->status_code, std::to_underlying(CallStatus::Rejected));
    ASSERT_NE(result->message, nullptr);
    EXPECT_STREQ(result->message, "execution timeout");

    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, call_trace_with_logs)
{
    static constexpr auto sender =
        0x00000000000000000000000000000000deadbeef_address;

    // LOG2(2, 1, 0, 0)
    // require(CALL(b_address))
    // require(CALL(c_address))
    // LOG1(3, 0, 0)
    static constexpr auto a_address =
        0x00000000000000000000000000000000aaaaaaaa_address;
    auto const a_code =
        0x600160025f5fa25f5f5f5f5f7300000000000000000000000000000000bbbbbbbb5af115604d575f5f5f5f5f7300000000000000000000000000000000cccccccc5af115604d5760035f5fa1005bfe_bytes;
    auto const a_code_hash = to_bytes(keccak256(a_code));
    auto const a_icode = monad::vm::make_shared_intercode(a_code);

    // CALL(d_address)
    static constexpr auto b_address =
        0x00000000000000000000000000000000bbbbbbbb_address;
    auto const b_code =
        0x5f5f5f5f5f7300000000000000000000000000000000dddddddd5af1_bytes;
    auto const b_code_hash = to_bytes(keccak256(b_code));
    auto const b_icode = monad::vm::make_shared_intercode(b_code);

    // MSTORE(0, 0xFF...FE); LOG1(1, 0, 32)
    static constexpr auto c_address =
        0x00000000000000000000000000000000cccccccc_address;
    auto const c_code = 0x60025f035f52600160205fa1_bytes;
    auto const c_code_hash = to_bytes(keccak256(c_code));
    auto const c_icode = monad::vm::make_shared_intercode(c_code);

    // STOP
    static constexpr auto d_address =
        0x00000000000000000000000000000000dddddddd_address;
    auto const d_code = 0x00_bytes;
    auto const d_code_hash = to_bytes(keccak256(d_code));
    auto const d_icode = monad::vm::make_shared_intercode(d_code);

    commit_sequential(
        tdb,
        StateDeltas(
            {{sender,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = std::numeric_limits<uint256_t>::max(),
                           .code_hash = NULL_HASH}}}},
             {a_address,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 0, .code_hash = a_code_hash}}}},
             {b_address,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 0, .code_hash = b_code_hash}}}},
             {c_address,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 0, .code_hash = c_code_hash}}}},
             {d_address,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 0, .code_hash = d_code_hash}}}}}),
        Code{
            {a_code_hash, a_icode},
            {b_code_hash, b_icode},
            {c_code_hash, c_icode},
            {d_code_hash, d_icode},
        },
        BlockHeader{.number = 0});
    BlockHeader const header{.number = 0};

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 100'000,
        .value = 0,
        .to = a_address,
        .data = byte_string{},
    };
    auto const &from = sender;

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(from)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        CALL_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    EXPECT_TRUE(
        ctx.result->status_code == std::to_underlying(CallStatus::Success));

    byte_string const rlp_call_frames(
        ctx.result->encoded_trace, ctx.result->encoded_trace_len);

    byte_string_view view(rlp_call_frames);
    auto const call_frames = rlp::decode_call_frames(view);

    ASSERT_TRUE(call_frames.has_value());
    ASSERT_TRUE(call_frames.value().size() == 4);

    auto const sender_to_a = CallFrame{
        .type = CallType::CALL,
        .flags = 0,
        .from = sender,
        .to = a_address,
        .value = 0,
        .gas = 100'000,
        .gas_used = 100'000,
        .input = byte_string{},
        .output = byte_string{},
        .status = CallStatus::Success,
        .depth = 0,
        .logs =
            std::vector{
                CallFrame::Log{
                    .log =
                        {.data = {},
                         .topics =
                             {
                                 store_be_as<bytes32_t, uint256_t>(2),
                                 store_be_as<bytes32_t, uint256_t>(1),
                             },
                         .address = a_address},
                    .position = 0,
                },
                CallFrame::Log{
                    .log =
                        {.data = {},
                         .topics =
                             {
                                 store_be_as<bytes32_t, uint256_t>(3),
                             },
                         .address = a_address},
                    .position = 2,
                },
            },
    };
    EXPECT_EQ(call_frames.value()[0], sender_to_a);

    auto const a_to_b = CallFrame{
        .type = CallType::CALL,
        .flags = 0,
        .from = a_address,
        .to = b_address,
        .value = 0,
        .gas = 66'692,
        .gas_used = 10'115,
        .input = byte_string{},
        .output = byte_string{},
        .status = CallStatus::Success,
        .depth = 1,
        .logs = std::vector<CallFrame::Log>{},
    };
    auto const ab = call_frames.value()[1];
    EXPECT_EQ(call_frames.value()[1], a_to_b);

    auto const b_to_d = CallFrame{
        .type = CallType::CALL,
        .flags = 0,
        .from = b_address,
        .to = d_address,
        .value = 0,
        .gas = 55'693,
        .gas_used = 0,
        .input = byte_string{},
        .output = byte_string{},
        .status = CallStatus::Success,
        .depth = 2,
        .logs = std::vector<CallFrame::Log>{},
    };
    EXPECT_EQ(call_frames.value()[2], b_to_d);

    auto const a_to_c = CallFrame{
        .type = CallType::CALL,
        .flags = 0,
        .from = a_address,
        .to = c_address,
        .value = 0,
        .gas = 46'762,
        .gas_used = 1027,
        .input = byte_string{},
        .output = byte_string{},
        .status = CallStatus::Success,
        .depth = 1,
        .logs = std::vector{CallFrame::Log{
            .log =
                {.data = byte_string{store_be_as<bytes32_t>(
                     std::numeric_limits<uint256_t>::max() - 1)},
                 .topics = {store_be_as<bytes32_t, uint256_t>(1)},
                 .address = c_address},
            .position = 0,
        }},
    };
    EXPECT_EQ(call_frames.value()[3], a_to_c);

    EXPECT_EQ(ctx.result->gas_refund, 0);
    EXPECT_EQ(ctx.result->gas_used, 54'296);

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, static_precompile_OOG_with_call_trace)
{
    static constexpr auto precompile_address{
        0x0000000000000000000000000000000000000001_address};
    static constexpr std::string s = "hello world";
    byte_string_view const data = to_byte_string_view(s);

    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    BlockHeader const header{.number = 256};

    commit_sequential(
        tdb,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 22000,
                           .code_hash = NULL_HASH,
                           .nonce = 0x0}}}},
             {precompile_address,
              StateDelta{.account = {std::nullopt, Account{.nonce = 6}}}}}),
        Code{},
        header);

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 22000, // bigger than intrinsic_gas, but smaller than
                            // intrinsic_gas + 3000 (precompile gas)
        .value = 0,
        .to = precompile_address,
        .data = byte_string(data),
    };
    auto const &from = ADDR_A;

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(from)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        CALL_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    EXPECT_TRUE(
        ctx.result->status_code == std::to_underlying(CallStatus::OutOfGas));

    byte_string const rlp_call_frames(
        ctx.result->encoded_trace, ctx.result->encoded_trace_len);

    CallFrame const expected{
        .type = CallType::CALL,
        .flags = 0,
        .from = from,
        .to = precompile_address,
        .value = 0,
        .gas = 22000,
        .gas_used = 22000,
        .input = byte_string(data),
        .status = CallStatus::OutOfGas,
        .depth = 0,
        .logs = std::vector<CallFrame::Log>{},
    };

    byte_string_view view(rlp_call_frames);
    auto const call_frames = rlp::decode_call_frames(view);

    ASSERT_TRUE(call_frames.has_value());
    ASSERT_TRUE(call_frames.value().size() == 1);
    EXPECT_EQ(call_frames.value()[0], expected);

    EXPECT_EQ(ctx.result->gas_refund, 0);
    EXPECT_EQ(ctx.result->gas_used, 22000);

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

// The point evaluation precompile needs the KZG trusted setup, which the
// executor must load itself: nothing on the RPC path calls into the daemon's
// startup code.
TEST_F(EthCallFixture, point_evaluation_precompile_with_call_trace)
{
    static constexpr auto precompile_address{
        0x000000000000000000000000000000000000000a_address};

    // go-ethereum core/vm/testdata/precompiles/pointEvaluation.json
    static auto const input =
        from_hex(
            std::string_view{
                "014edfed8547661f6cb416eba53061a2f6dce872c0497e6dd485a876fe2567"
                "f156"
                "4c0a11a0f704f4fc3e8acfe0f8245f0ad1347b378fbf96e206da11a5d36306"
                "6d92"
                "8e13fe443e957d82e3e71d48cb65d51028eb4483e719bf8efcdf12f7c321a4"
                "21e2"
                "29565952cfff4ef3517100a97da1d4fe57956fa50a442f92af03b1bf37adac"
                "c8ad"
                "4ed209b31287ea5bb94d9d06a444d6bb5aadc3ceb615b50d6606bd54bfe529"
                "f592"
                "47987cd1ab848d19de599a9052f1835fb0d0d44cf70183e19a68c9"})
            .value();
    static auto const expected_output =
        from_hex(std::string_view{"00000000000000000000000000000000000000"
                                  "0000000000000000000000100073"
                                  "eda753299d7d483339d80809a1d80553bda402"
                                  "fffe5bfeffffffff00000001"})
            .value();

    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    BlockHeader const header{.number = 256};

    commit_sequential(
        tdb,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 1'000'000,
                           .code_hash = NULL_HASH,
                           .nonce = 0x0}}}}}),
        Code{},
        header);

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 1'000'000,
        .value = 0,
        .to = precompile_address,
        .data = input,
    };
    auto const &from = ADDR_A;

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(from)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        CALL_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success))
        << (ctx.result->message ? ctx.result->message : "");
    EXPECT_EQ(
        byte_string(ctx.result->output_data, ctx.result->output_data_len),
        expected_output);

    byte_string const rlp_call_frames(
        ctx.result->encoded_trace, ctx.result->encoded_trace_len);
    byte_string_view view(rlp_call_frames);
    auto const call_frames = rlp::decode_call_frames(view);

    ASSERT_TRUE(call_frames.has_value());
    ASSERT_EQ(call_frames.value().size(), 1);
    EXPECT_EQ(call_frames.value()[0].to, precompile_address);
    EXPECT_EQ(call_frames.value()[0].status, CallStatus::Success);
    EXPECT_EQ(call_frames.value()[0].output, expected_output);

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

// Same setup as transfer_success_with_call_trace, include both prestate &
// statedelta trace checks
TEST_F(EthCallFixture, transfer_success_with_state_trace)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    BlockHeader const header{.number = 256};

    Account const acct_from{
        .balance = 0x200000,
        .code_hash = NULL_HASH,
        .nonce = 0x0,
    };

    Account const acct_to{};

    commit_sequential(
        tdb,
        StateDeltas(
            {{ADDR_A, StateDelta{.account = {std::nullopt, acct_from}}},
             {ADDR_B, StateDelta{.account = {std::nullopt, acct_to}}}}),
        Code{},
        header);

    BlockState bs{tdb, this->vm};
    State s{bs, Incarnation{0, 0}};

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 500'000u,
        .value = 0x10000,
        .to = ADDR_B,
    };
    auto const &from = ADDR_A;

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(from)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context prestate_ctx;
    struct callback_context statediff_ctx;

    // PreState
    {
        boost::fibers::future<void> f = prestate_ctx.promise.get_future();

        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_header),
            to_byte_view(rlp_sender),
            header.number,
            to_byte_view(rlp_block_id),
            state_override,
            complete_callback,
            (void *)&prestate_ctx,
            PRESTATE_TRACER,
            call_tracer_max_size,
            prestate_tracer_config);
        f.get();

        ASSERT_EQ(
            prestate_ctx.result->status_code,
            std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_pre_state_trace(
            prestate_ctx.result->encoded_trace,
            prestate_ctx.result->encoded_trace +
                prestate_ctx.result->encoded_trace_len);
        trace::Map<Address, OriginalAccountState> expected{};
        {
            OriginalAccountState const as_from{acct_from};
            expected.emplace(ADDR_A, as_from);

            OriginalAccountState const as_to{acct_to};
            expected.emplace(ADDR_B, as_to);

            OriginalAccountState const as_bene{std::nullopt};
            expected.emplace(header.beneficiary, as_bene);
        }

        EXPECT_EQ(
            state_to_json(expected, s, header.beneficiary),
            nlohmann::json::from_cbor(encoded_pre_state_trace));
    }

    // StateDelta
    {
        boost::fibers::future<void> f = statediff_ctx.promise.get_future();

        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_header),
            to_byte_view(rlp_sender),
            header.number,
            to_byte_view(rlp_block_id),
            state_override,
            complete_callback,
            (void *)&statediff_ctx,
            PRESTATE_TRACER,
            call_tracer_max_size,
            {.diff_mode = true});
        f.get();

        ASSERT_EQ(
            statediff_ctx.result->status_code,
            std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_state_delta_trace(
            statediff_ctx.result->encoded_trace,
            statediff_ctx.result->encoded_trace +
                statediff_ctx.result->encoded_trace_len);

        // monad charges gas_limit
        StateDeltas const expected = StateDeltas{
            {ADDR_A,
             StateDelta{
                 .account =
                     {Account{.balance = 0x200000, .nonce = 0},
                      Account{
                          .balance = 0x200000 - 0x10000 - 500'000u,
                          .nonce = 1}}}},
            {ADDR_B,
             StateDelta{
                 .account =
                     {Account{.balance = 0, .nonce = 0},
                      Account{.balance = 0x10000}}}},
        };

        EXPECT_EQ(
            state_deltas_to_json(expected, s),
            nlohmann::json::from_cbor(encoded_state_delta_trace));
    }

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

// same setup as contract_deployment_success, but with prestate and statediff
// tracer
TEST_F(EthCallFixture, contract_deployment_success_with_state_trace)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    static constexpr auto from = Address{};

    byte_string const tx_data =
        0x604580600e600039806000f350fe7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe03601600081602082378035828234f58015156039578182fd5b8082525050506014600cf3_bytes;

    Transaction const tx{.gas_limit = 200000u, .data = tx_data};
    BlockHeader const header{.number = 256};

    commit_sequential(tdb, StateDeltas({}), {}, header);

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(from)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    byte_string deployed_code_bytes =
        0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe03601600081602082378035828234f58015156039578182fd5b8082525050506014600cf3_bytes;

    std::vector<uint8_t> const deployed_code_vec = {
        deployed_code_bytes.data(),
        deployed_code_bytes.data() + deployed_code_bytes.size()};

    struct callback_context prestate_ctx;
    struct callback_context statediff_ctx;

    // PreState trace
    {
        boost::fibers::future<void> f = prestate_ctx.promise.get_future();
        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_header),
            to_byte_view(rlp_sender),
            header.number,
            to_byte_view(rlp_block_id),
            state_override,
            complete_callback,
            (void *)&prestate_ctx,
            PRESTATE_TRACER,
            call_tracer_max_size,
            prestate_tracer_config);
        f.get();

        ASSERT_TRUE(
            prestate_ctx.result->status_code ==
            std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_pre_state_trace(
            prestate_ctx.result->encoded_trace,
            prestate_ctx.result->encoded_trace +
                prestate_ctx.result->encoded_trace_len);

        auto const *const expected = R"({
            "0x0000000000000000000000000000000000000000": {
                "balance": "0x0"
            },
            "0xbd770416a3345f91e4b34576cb804a576fa48eb1": {
                "balance": "0x0"
            }
        })";
        EXPECT_EQ(
            nlohmann::json::parse(expected),
            nlohmann::json::from_cbor(encoded_pre_state_trace));
    }

    // StateDelta Trace
    {
        boost::fibers::future<void> f = statediff_ctx.promise.get_future();
        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_header),
            to_byte_view(rlp_sender),
            header.number,
            to_byte_view(rlp_block_id),
            state_override,
            complete_callback,
            (void *)&statediff_ctx,
            PRESTATE_TRACER,
            call_tracer_max_size,
            {.diff_mode = true});
        f.get();

        ASSERT_TRUE(
            statediff_ctx.result->status_code ==
            std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_state_deltas_trace(
            statediff_ctx.result->encoded_trace,
            statediff_ctx.result->encoded_trace +
                statediff_ctx.result->encoded_trace_len);

        auto const *const expected = R"({
            "post":{
                "0x0000000000000000000000000000000000000000": {
                    "balance": "0x0",
                    "nonce": 1
                },
                "0xbd770416a3345f91e4b34576cb804a576fa48eb1": {
                    "balance": "0x0",
                    "code": "0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe03601600081602082378035828234f58015156039578182fd5b8082525050506014600cf3",
                    "codeHash": "0x2fa86add0aed31f33a762c9d88e807c475bd51d0f52bd0955754b2608f7e4989",
                    "nonce": 1
                }
            },
            "pre":{}
        })";

        EXPECT_EQ(
            nlohmann::json::parse(expected),
            nlohmann::json::from_cbor(encoded_state_deltas_trace));
    }

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, trace_block_with_prestate)
{
    static constexpr Address ADDR_A =
        0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_address;
    {
        // Initial state.
        StateDeltas deltas{
            {ADDR_A,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = uint256_t{uint64_t{0x01}}, .nonce = 1}}}},
        };

        commit_sequential(
            tdb, StateDeltas(std::move(deltas)), {}, BlockHeader{.number = 0});
    }

    // Advance to block 256
    for (uint64_t i = 1; i < 255; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    // Setup block 256 transactions. Before committing them, we setup the
    // transaction senders and put them in block 255.
    auto const next_sig = [&]() -> SignatureAndChain {
        static uint64_t r = 1;
        MonadDevnet const devnet;
        return SignatureAndChain{{r++, 1, 1}, devnet.get_chain_id()};
    };

    auto const make_tx = [&]() -> Transaction {
        static uint64_t next_tx_nonce = 1;

        Transaction tx;
        tx.gas_limit = 200000u;
        tx.nonce = next_tx_nonce++;
        tx.to = ADDR_A;
        tx.sc = next_sig();
        tx.value = uint256_t{uint64_t{0xABBA}};
        return tx;
    };
    std::vector<Transaction> const transactions = {make_tx(), make_tx()};

    std::vector<Address> senders{};
    StateDeltas senders_state{};
    for (auto const &transaction : transactions) {
        auto const sender = recover_sender(transaction);
        ASSERT_TRUE(sender.has_value());
        senders.push_back(*sender);
        senders_state.emplace(
            *sender,
            StateDelta{
                .account = {
                    std::nullopt,
                    Account{
                        .balance = std::numeric_limits<uint256_t>::max(),
                        .nonce = transaction.nonce}}});
    }
    commit_sequential(
        tdb,
        StateDeltas(std::move(senders_state)),
        {},
        BlockHeader{.number = 255});

    // Now commit block 256.
    BlockHeader const header{.number = 256};
    std::vector<Receipt> const receipts = {
        Receipt{.status = 1, .gas_used = 20000u},
        Receipt{.status = 1, .gas_used = 20000u}};

    std::vector<std::vector<CallFrame>> const call_frames = {{}, {}};

    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);
    auto const rlp_parent_id = to_vec(rlp::encode_bytes32(bytes32_t{255}));
    auto const rlp_grandparent_id = to_vec(rlp::encode_bytes32(bytes32_t{254}));

    commit_sequential(
        tdb,
        StateDeltas({}),
        {},
        BlockHeader{.number = 256},
        receipts,
        call_frames,
        senders,
        transactions);

    auto *executor = create_executor(dbname.string());

    struct callback_context prestate_ctx;
    struct callback_context statediff_ctx;

    // PreState trace
    {
        boost::fibers::future<void> f = prestate_ctx.promise.get_future();
        monad_executor_run_transactions(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_header),
            256,
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_parent_id),
            to_byte_view(rlp_grandparent_id),
            -1,
            complete_callback,
            (void *)&prestate_ctx,
            PRESTATE_TRACER,
            prestate_tracer_config);
        f.get();

        ASSERT_TRUE(
            prestate_ctx.result->status_code ==
            std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_pre_state_trace(
            prestate_ctx.result->encoded_trace,
            prestate_ctx.result->encoded_trace +
                prestate_ctx.result->encoded_trace_len);

        auto const *const expected = R"([
            {
                "result": {
                    "0x4bbec6f9d3d530b49a622955e402a87adcbe99c2": {
                        "balance": "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
                        "nonce": 1
                    },
                    "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                        "balance": "0x1",
                        "nonce": 1
                    }
                },
                "txHash": "0x659b50d5b5c543fb681ace210eb175938d5b829297bcf579bc186ac0ea0874dd"
            },
            {
                "result": {
                    "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                        "balance": "0xabbb",
                        "nonce": 1
                    },
                    "0xc48513273d60b70ee2f25d5c4256612a91573e1e": {
                        "balance": "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
                        "nonce": 2
                    }
                },
                "txHash": "0x0b391cd83e5ebd2a5d5c0223c4258eaa364737cc6cb9f88c83eced5eb2543e8b"
            }
        ])";
        EXPECT_EQ(
            nlohmann::json::parse(expected),
            nlohmann::json::from_cbor(encoded_pre_state_trace));
    }

    // StateDelta Trace
    {
        boost::fibers::future<void> f = statediff_ctx.promise.get_future();
        monad_executor_run_transactions(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_header),
            256,
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_parent_id),
            to_byte_view(rlp_grandparent_id),
            -1,
            complete_callback,
            (void *)&statediff_ctx,
            PRESTATE_TRACER,
            {.diff_mode = true});
        f.get();

        ASSERT_TRUE(
            statediff_ctx.result->status_code ==
            std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_state_diff_trace(
            statediff_ctx.result->encoded_trace,
            statediff_ctx.result->encoded_trace +
                statediff_ctx.result->encoded_trace_len);

        auto const *const expected = R"([
            {
                "result": {
                    "post": {
                        "0x4bbec6f9d3d530b49a622955e402a87adcbe99c2": {
                            "balance": "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5445",
                            "nonce": 2
                        },
                        "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                            "balance": "0xabbb"
                        }
                    },
                    "pre": {
                        "0x4bbec6f9d3d530b49a622955e402a87adcbe99c2": {
                            "balance": "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
                            "nonce": 1
                        },
                        "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                            "balance": "0x1",
                            "nonce": 1
                        }
                    }
                },
                "txHash": "0x659b50d5b5c543fb681ace210eb175938d5b829297bcf579bc186ac0ea0874dd"
            },
            {
                "result": {
                    "post": {
                        "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                            "balance": "0x15775"
                        },
                        "0xc48513273d60b70ee2f25d5c4256612a91573e1e": {
                            "balance": "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5445",
                            "nonce": 3
                        }
                    },
                    "pre": {
                        "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                            "balance": "0xabbb",
                            "nonce": 1
                        },
                        "0xc48513273d60b70ee2f25d5c4256612a91573e1e": {
                            "balance": "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
                            "nonce": 2
                        }
                    }
                },
                "txHash": "0x0b391cd83e5ebd2a5d5c0223c4258eaa364737cc6cb9f88c83eced5eb2543e8b"
            }
        ])";
        EXPECT_EQ(
            nlohmann::json::parse(expected),
            nlohmann::json::from_cbor(encoded_state_diff_trace));
    }

    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, trace_block_slot_number)
{
    if constexpr (!DevnetTraits::eip_7843_active()) {
        GTEST_SKIP() << "devnet revision lacks EIP-7843";
    }
    static constexpr Address ADDR_A =
        0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_address;

    using namespace monad::vm::utils;
    auto eb = evm_as::amsterdam();
    eb.slotnum().push0().sstore();
    std::vector<uint8_t> compiled{};
    ASSERT_TRUE(evm_as::validate(eb));
    evm_as::compile(eb, compiled);

    byte_string const contract_code{compiled.data(), compiled.size()};
    auto const contract_code_hash = to_bytes(keccak256(contract_code));
    auto const contract_icode = vm::make_shared_intercode(contract_code);

    commit_sequential(
        tdb,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0, .code_hash = contract_code_hash}}}}}),
        Code{{contract_code_hash, contract_icode}},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 255; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    MonadDevnet const devnet;
    Transaction tx;
    tx.gas_limit = 100000u;
    tx.nonce = 1;
    tx.to = ADDR_A;
    tx.sc = SignatureAndChain{{1, 1, 1}, devnet.get_chain_id()};

    auto const sender = recover_sender(tx);
    ASSERT_TRUE(sender.has_value());

    commit_sequential(
        tdb,
        StateDeltas(
            {{*sender,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = std::numeric_limits<uint256_t>::max(),
                           .nonce = tx.nonce}}}}}),
        {},
        BlockHeader{.number = 255});

    uint64_t const round = 1234;
    BlockHeader const header = slotnum_header(256, round);
    std::vector<Receipt> const receipts = {Receipt{
        .status = std::to_underlying(CallStatus::Success), .gas_used = 20000u}};
    std::vector<std::vector<CallFrame>> const call_frames = {{}};
    std::vector<Transaction> const transactions = {tx};
    std::vector<Address> const senders = {*sender};

    commit_sequential(
        tdb,
        StateDeltas({}),
        {},
        header,
        receipts,
        call_frames,
        senders,
        transactions,
        {},
        std::vector<Withdrawal>{});

    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp::encode_bytes32(bytes32_t{256}));
    auto const rlp_parent_id = to_vec(rlp::encode_bytes32(bytes32_t{255}));
    auto const rlp_grandparent_id = to_vec(rlp::encode_bytes32(bytes32_t{254}));

    auto *executor = create_executor(dbname.string());
    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_run_transactions(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_header),
        256,
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_parent_id),
        to_byte_view(rlp_grandparent_id),
        -1,
        complete_callback,
        (void *)&ctx,
        PRESTATE_TRACER,
        {.diff_mode = true});
    f.get();

    ASSERT_TRUE(
        ctx.result->status_code == std::to_underlying(CallStatus::Success));

    std::vector<uint8_t> const encoded_trace(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);
    auto const trace_json = nlohmann::json::from_cbor(encoded_trace);

    ASSERT_EQ(trace_json.size(), 1);
    auto const &storage =
        trace_json[0]["result"]["post"]
                  ["0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"]["storage"];
    ASSERT_EQ(storage.size(), 1);
    auto const stored =
        from_hex<bytes32_t>(storage.begin().value().get<std::string>()).value();
    EXPECT_EQ(stored, store_be_as<bytes32_t>(uint256_t{round}));

    monad_executor_destroy(executor);
}

// The transactions of a traced block execute on fibers spread across the
// trace thread pool, and share a single lazy block hash buffer, so BLOCKHASH
// lookups must be safe to perform concurrently. Run under TSAN to detect races.
TEST_F(EthCallFixture, trace_block_concurrent_blockhash)
{
    static constexpr Address ADDR_A =
        0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_address;
    // Block 255 is the parent of the traced block, whose hash EIP-2935 serves
    // from state, so it is excluded to force every lookup through the buffer.
    static constexpr uint64_t num_blockhash_blocks = 255;
    static constexpr size_t num_transactions = 32;

    // Stores XOR(BLOCKHASH(0), ..., BLOCKHASH(254)) under the CALLER key.
    using namespace monad::vm::utils;
    auto eb = evm_as::latest();
    eb.push0();
    for (uint64_t b = 0; b < num_blockhash_blocks; ++b) {
        eb.push(b).blockhash().xor_();
    }
    eb.caller().sstore().stop();
    std::vector<uint8_t> compiled{};
    ASSERT_TRUE(evm_as::validate(eb));
    evm_as::compile(eb, compiled);

    byte_string const contract_code{compiled.data(), compiled.size()};
    auto const contract_code_hash = to_bytes(keccak256(contract_code));
    auto const contract_icode = vm::make_shared_intercode(contract_code);

    commit_sequential(
        tdb,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0, .code_hash = contract_code_hash}}}}}),
        Code{{contract_code_hash, contract_icode}},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 255; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    MonadDevnet const devnet;
    std::vector<Transaction> transactions;
    std::vector<Address> senders;
    StateDeltas senders_state{};
    for (size_t i = 0; i < num_transactions; ++i) {
        Transaction tx;
        tx.gas_limit = 1'000'000u;
        tx.nonce = i + 1;
        tx.to = ADDR_A;
        tx.sc = SignatureAndChain{{1, 1, 1}, devnet.get_chain_id()};
        auto const sender = recover_sender(tx);
        ASSERT_TRUE(sender.has_value());
        senders_state.emplace(
            *sender,
            StateDelta{
                .account = {
                    std::nullopt,
                    Account{
                        .balance = std::numeric_limits<uint256_t>::max(),
                        .nonce = tx.nonce}}});
        senders.push_back(*sender);
        transactions.push_back(std::move(tx));
    }
    ASSERT_EQ(senders_state.size(), num_transactions);

    commit_sequential(
        tdb,
        StateDeltas(std::move(senders_state)),
        {},
        BlockHeader{.number = 255});

    BlockHeader const header{.number = 256};
    std::vector<Receipt> const receipts(
        num_transactions, Receipt{.status = 1, .gas_used = 20000u});
    std::vector<std::vector<CallFrame>> const call_frames(num_transactions);
    commit_sequential(
        tdb,
        StateDeltas({}),
        {},
        header,
        receipts,
        call_frames,
        senders,
        transactions);

    bytes32_t expected{};
    for (uint64_t b = 0; b < num_blockhash_blocks; ++b) {
        tdb.set_block_and_prefix(b);
        bytes32_t const h = to_bytes(
            keccak256(rlp::encode_block_header(tdb.read_eth_header())));
        for (size_t j = 0; j < sizeof(bytes32_t); ++j) {
            expected.bytes[j] ^= h.bytes[j];
        }
    }

    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);
    auto const rlp_parent_id = to_vec(rlp::encode_bytes32(bytes32_t{255}));
    auto const rlp_grandparent_id = to_vec(rlp::encode_bytes32(bytes32_t{254}));

    // Several trace threads, so that transaction fibers run in parallel.
    monad_executor_pool_config const conf = {
        1, 2, max_timeout, max_timeout, 1000};
    monad_executor_pool_config const block_conf = {
        4, 2, max_timeout, max_timeout, 1000};
    auto *executor = monad_executor_create(
        conf,
        conf,
        block_conf,
        /*tx_exec_num_fibers=*/16,
        node_lru_max_mem,
        dbname.c_str());

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_run_transactions(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_header),
        header.number,
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_parent_id),
        to_byte_view(rlp_grandparent_id),
        -1,
        complete_callback,
        (void *)&ctx,
        PRESTATE_TRACER,
        {.diff_mode = true});
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));

    std::vector<uint8_t> const encoded_trace(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);
    auto const trace_json = nlohmann::json::from_cbor(encoded_trace);

    ASSERT_EQ(trace_json.size(), num_transactions);
    for (size_t i = 0; i < num_transactions; ++i) {
        auto const &storage =
            trace_json[i]["result"]["post"]
                      ["0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"]["storage"];
        ASSERT_EQ(storage.size(), 1);
        bytes32_t expected_key{};
        std::memcpy(
            expected_key.bytes + sizeof(bytes32_t) - sizeof(Address),
            senders[i].bytes,
            sizeof(Address));
        EXPECT_EQ(from_hex<bytes32_t>(storage.begin().key()), expected_key);
        EXPECT_EQ(
            from_hex<bytes32_t>(storage.begin().value().get<std::string>()),
            expected);
    }

    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, trace_transaction_with_prestate)
{
    static constexpr Address ADDR_A =
        0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_address;
    {
        // Initial state.
        StateDeltas deltas{
            {ADDR_A,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = uint256_t{uint64_t{0x01}}, .nonce = 1}}}},
        };

        commit_sequential(
            tdb, StateDeltas(std::move(deltas)), {}, BlockHeader{.number = 0});
    }

    // Advance to block 256
    for (uint64_t i = 1; i < 255; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    // Setup block 256 transactions. Before committing them, we setup the
    // transaction senders and put them in block 255.
    auto const next_sig = [&]() -> SignatureAndChain {
        static uint64_t r = 1;
        MonadDevnet const devnet;
        return SignatureAndChain{{r++, 1, 1}, devnet.get_chain_id()};
    };

    auto const make_tx = [&]() -> Transaction {
        static uint64_t next_tx_nonce = 1;

        Transaction tx;
        tx.gas_limit = 200000u;
        tx.nonce = next_tx_nonce++;
        tx.to = ADDR_A;
        tx.sc = next_sig();
        tx.value = uint256_t{uint64_t{0xABBA}};
        return tx;
    };
    std::vector<Transaction> const transactions = {make_tx(), make_tx()};

    std::vector<Address> senders{};
    StateDeltas senders_state{};
    for (auto const &transaction : transactions) {
        auto const sender = recover_sender(transaction);
        ASSERT_TRUE(sender.has_value());
        senders.push_back(*sender);
        senders_state.emplace(
            *sender,
            StateDelta{
                .account = {
                    std::nullopt,
                    Account{
                        .balance = std::numeric_limits<uint256_t>::max(),
                        .nonce = transaction.nonce}}});
    }
    commit_sequential(
        tdb,
        StateDeltas(std::move(senders_state)),
        {},
        BlockHeader{.number = 255});

    // Now commit block 256.
    BlockHeader const header{.number = 256};
    std::vector<Receipt> const receipts = {
        Receipt{.status = 1, .gas_used = 20000u},
        Receipt{.status = 1, .gas_used = 20000u}};

    std::vector<std::vector<CallFrame>> const call_frames = {{}, {}};

    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);
    auto const rlp_parent_id = to_vec(rlp::encode_bytes32(bytes32_t{255}));
    auto const rlp_grandparent_id = to_vec(rlp::encode_bytes32(bytes32_t{254}));

    commit_sequential(
        tdb,
        StateDeltas({}),
        {},
        BlockHeader{.number = 256},
        receipts,
        call_frames,
        senders,
        transactions);

    auto *executor = create_executor(dbname.string());

    struct callback_context prestate_ctx_1;
    struct callback_context prestate_ctx_2;
    struct callback_context statediff_ctx_1;
    struct callback_context statediff_ctx_2;

    // PreState trace
    {
        boost::fibers::future<void> f_1 = prestate_ctx_1.promise.get_future();
        monad_executor_run_transactions(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_header),
            256,
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_parent_id),
            to_byte_view(rlp_grandparent_id),
            0,
            complete_callback,
            (void *)&prestate_ctx_1,
            PRESTATE_TRACER,
            prestate_tracer_config);
        f_1.get();

        ASSERT_TRUE(
            prestate_ctx_1.result->status_code ==
            std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_pre_state_trace_1(
            prestate_ctx_1.result->encoded_trace,
            prestate_ctx_1.result->encoded_trace +
                prestate_ctx_1.result->encoded_trace_len);

        auto const *const expected_1 = R"({
            "0x4bbec6f9d3d530b49a622955e402a87adcbe99c2": {
                "balance": "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
                "nonce": 1
            },
            "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                "balance": "0x1",
                "nonce": 1
            }
        })";

        EXPECT_EQ(
            nlohmann::json::parse(expected_1),
            nlohmann::json::from_cbor(encoded_pre_state_trace_1));

        boost::fibers::future<void> f_2 = prestate_ctx_2.promise.get_future();
        monad_executor_run_transactions(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_header),
            256,
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_parent_id),
            to_byte_view(rlp_grandparent_id),
            1,
            complete_callback,
            (void *)&prestate_ctx_2,
            PRESTATE_TRACER,
            prestate_tracer_config);
        f_2.get();

        ASSERT_TRUE(
            prestate_ctx_2.result->status_code ==
            std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_pre_state_trace_2(
            prestate_ctx_2.result->encoded_trace,
            prestate_ctx_2.result->encoded_trace +
                prestate_ctx_2.result->encoded_trace_len);

        auto const *const expected_2 = R"({
            "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                "balance": "0xabbb",
                "nonce": 1
            },
            "0xc48513273d60b70ee2f25d5c4256612a91573e1e": {
                "balance":
                "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
                "nonce": 2
            }
        })";
        EXPECT_EQ(
            nlohmann::json::parse(expected_2),
            nlohmann::json::from_cbor(encoded_pre_state_trace_2));
    }

    // StateDelta Trace
    {
        boost::fibers::future<void> f_1 = statediff_ctx_1.promise.get_future();
        monad_executor_run_transactions(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_header),
            256,
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_parent_id),
            to_byte_view(rlp_grandparent_id),
            0,
            complete_callback,
            (void *)&statediff_ctx_1,
            PRESTATE_TRACER,
            {.diff_mode = true});
        f_1.get();

        ASSERT_TRUE(
            statediff_ctx_1.result->status_code ==
            std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_state_diff_trace_1(
            statediff_ctx_1.result->encoded_trace,
            statediff_ctx_1.result->encoded_trace +
                statediff_ctx_1.result->encoded_trace_len);

        auto const *const expected_1 = R"({
            "post": {
                "0x4bbec6f9d3d530b49a622955e402a87adcbe99c2": {
                    "balance":
                    "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5445",
                    "nonce": 2
                },
                "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                    "balance": "0xabbb"
                }
            },
            "pre": {
                "0x4bbec6f9d3d530b49a622955e402a87adcbe99c2": {
                    "balance":
                    "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
                    "nonce": 1
                },
                "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                    "balance": "0x1",
                    "nonce": 1
                }
            }
        })";

        EXPECT_EQ(
            nlohmann::json::parse(expected_1),
            nlohmann::json::from_cbor(encoded_state_diff_trace_1));

        boost::fibers::future<void> f_2 = statediff_ctx_2.promise.get_future();
        monad_executor_run_transactions(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_header),
            256,
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_parent_id),
            to_byte_view(rlp_grandparent_id),
            1,
            complete_callback,
            (void *)&statediff_ctx_2,
            PRESTATE_TRACER,
            {.diff_mode = true});
        f_2.get();

        ASSERT_TRUE(
            statediff_ctx_2.result->status_code ==
            std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_state_diff_trace_2(
            statediff_ctx_2.result->encoded_trace,
            statediff_ctx_2.result->encoded_trace +
                statediff_ctx_2.result->encoded_trace_len);

        auto const *const expected_2 = R"({
            "post": {
                "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                    "balance": "0x15775"
                },
                "0xc48513273d60b70ee2f25d5c4256612a91573e1e": {
                    "balance":
                    "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5445",
                    "nonce": 3
                }
            },
            "pre": {
                "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                    "balance": "0xabbb",
                    "nonce": 1
                },
                "0xc48513273d60b70ee2f25d5c4256612a91573e1e": {
                    "balance":
                    "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
                    "nonce": 2
                }
            }
        })";

        EXPECT_EQ(
            nlohmann::json::parse(expected_2),
            nlohmann::json::from_cbor(encoded_state_diff_trace_2));
    }

    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, prestate_disable_code)
{
    // sstore(0, 1), so the statediff tracer reports the contract too.
    static constexpr Address contract =
        0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_address;
    byte_string const code = 0x6001600055_bytes;
    auto const code_hash = to_bytes(keccak256(code));

    Transaction const tx{
        .sc = SignatureAndChain{{1, 1, 1}, devnet_chain_id},
        .nonce = 1,
        .gas_limit = 200'000,
        .to = contract,
    };
    auto const sender = recover_sender(tx);
    ASSERT_TRUE(sender.has_value());

    commit_sequential(
        tdb,
        StateDeltas{
            {contract,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.code_hash = code_hash, .nonce = 1}}}},
            {*sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = std::numeric_limits<uint256_t>::max(),
                          .nonce = tx.nonce}}}}},
        Code{{code_hash, vm::make_shared_intercode(code)}},
        BlockHeader{.number = 0});

    BlockHeader const header{.number = 1};
    std::vector<Transaction> const transactions{tx};
    std::vector<Address> const senders{*sender};
    std::vector<Receipt> const receipts{
        Receipt{.status = 1, .gas_used = 50'000}};
    std::vector<std::vector<CallFrame>> const call_frames(transactions.size());
    commit_sequential(
        tdb,
        StateDeltas{},
        {},
        header,
        receipts,
        call_frames,
        senders,
        transactions);

    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);
    auto const rlp_parent_id = to_vec(rlp::encode_bytes32(bytes32_t{}));
    auto const rlp_grandparent_id = to_vec(rlp::encode_bytes32(bytes32_t{}));
    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(*sender)));

    auto *executor = create_executor(dbname.string());

    auto const decode = [](callback_context const &ctx) {
        EXPECT_EQ(
            ctx.result->status_code, std::to_underlying(CallStatus::Success));
        return nlohmann::json::from_cbor(
            ctx.result->encoded_trace,
            ctx.result->encoded_trace + ctx.result->encoded_trace_len);
    };

    // The executor's thread can still be inside promise.set_value() when
    // f.get() returns, so keep every context until monad_executor_destroy.
    std::deque<callback_context> contexts;

    auto const run_transactions =
        [&](int64_t const transaction_index,
            monad_prestate_tracer_config const config) {
            auto &ctx = contexts.emplace_back();
            auto f = ctx.promise.get_future();
            monad_executor_run_transactions(
                executor,
                CHAIN_CONFIG_MONAD_DEVNET,
                to_byte_view(rlp_header),
                header.number,
                to_byte_view(rlp_block_id),
                to_byte_view(rlp_parent_id),
                to_byte_view(rlp_grandparent_id),
                transaction_index,
                complete_callback,
                &ctx,
                PRESTATE_TRACER,
                config);
            f.get();
            return decode(ctx);
        };

    auto const eth_call = [&](monad_prestate_tracer_config const config) {
        auto *state_override = monad_state_override_create();
        auto &ctx = contexts.emplace_back();
        auto f = ctx.promise.get_future();
        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_header),
            to_byte_view(rlp_sender),
            header.number,
            to_byte_view(rlp_block_id),
            state_override,
            complete_callback,
            &ctx,
            PRESTATE_TRACER,
            call_tracer_max_size,
            config);
        f.get();
        monad_state_override_destroy(state_override);
        return decode(ctx);
    };

    auto const contract_key = std::format("0x{}", to_hex(contract));
    auto const expected_code_hash = std::format("0x{}", to_hex(code_hash));
    for (bool const diff_mode : {false, true}) {
        monad_prestate_tracer_config const defaults{.diff_mode = diff_mode};
        monad_prestate_tracer_config const no_code{
            .diff_mode = diff_mode, .disable_code = true};

        auto const strip_tx = [&](nlohmann::json &trace) {
            auto &account =
                (diff_mode ? trace.at("pre") : trace).at(contract_key);
            EXPECT_EQ(account.erase("code"), 1);
            EXPECT_EQ(account.at("codeHash"), expected_code_hash);
        };
        auto const expect_tx = [&](nlohmann::json with_code,
                                   nlohmann::json const &without_code) {
            strip_tx(with_code);
            EXPECT_EQ(without_code, with_code);
        };

        auto block = run_transactions(-1, defaults);
        ASSERT_TRUE(block.is_array());
        ASSERT_EQ(block.size(), 1);
        strip_tx(block[0].at("result"));
        EXPECT_EQ(run_transactions(-1, no_code), block);

        expect_tx(run_transactions(0, defaults), run_transactions(0, no_code));
        expect_tx(eth_call(defaults), eth_call(no_code));
    }

    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, monad_executor_run_reserve_balance)
{
    // This test is ported from `test_monad_chain.cpp` (reserve balance). It
    // triggers the case where the sender is both in the parent block and the
    // current block, with an emptying transaction.
    static constexpr uint256_t BASE_FEE_PER_GAS = 10;

    // Parameters
    uint64_t const initial_balance_mon = 10;
    uint64_t const gas_fee_mon = 2;
    uint64_t const value_mon = 1;
    uint256_t const value = uint256_t{value_mon} * ETHER;
    uint256_t const gas_fee = uint256_t{gas_fee_mon} * ETHER;
    uint256_t const gas_limit_ = gas_fee / BASE_FEE_PER_GAS;
    ASSERT_TRUE((gas_fee % BASE_FEE_PER_GAS) == 0);
    ASSERT_TRUE(gas_limit_ <= std::numeric_limits<uint64_t>::max());
    uint64_t const gas_limit = static_cast<uint64_t>(gas_limit_);

    // We need transactions to validate, hence we need an address and a
    // signature. We can retrieve the former from the latter by first
    // constructing the transaction, sign it, and then run `recover_sender` on
    // it.
    auto const sig = [&]() -> SignatureAndChain {
        MonadDevnet const devnet;
        return SignatureAndChain{{1, 1, 1}, devnet.get_chain_id()};
    }();

    Transaction const tx{
        .sc = sig,
        .nonce = 1,
        .max_fee_per_gas = BASE_FEE_PER_GAS,
        .gas_limit = gas_limit,
        .value = value,
        .type = TransactionType::legacy,
        .max_priority_fee_per_gas = 0,
    };

    Address const sender = recover_sender(tx).value();
    Account const sender_acc{
        .balance = uint256_t{initial_balance_mon} * ETHER, .nonce = 1};
    {
        // Initial state.
        StateDeltas deltas{
            {
                sender,
                StateDelta{.account = {std::nullopt, sender_acc}},
            },
        };

        commit_sequential(
            tdb, StateDeltas(std::move(deltas)), {}, BlockHeader{.number = 0});
    }

    // Advance to block 255
    for (uint64_t i = 1; i < 254; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    // Setup parent block transactions.
    Account sender_acc2 = sender_acc;
    sender_acc2.nonce = 1;
    {
        Transaction const tx0{
            .sc = sig,
            .nonce = 1,
            .max_fee_per_gas = BASE_FEE_PER_GAS,
            .gas_limit = gas_limit,
            .value = value,
            .type = TransactionType::legacy,
            .max_priority_fee_per_gas = 0,
        };

        ASSERT_EQ(sender, recover_sender(tx0).value());

        std::vector<Transaction> const transactions = {tx0};
        std::vector<Address> const senders = {sender};
        std::vector<std::vector<std::optional<Address>>> const authorities = {
            {}};
        std::vector<Receipt> const receipts = {{}};
        std::vector<std::vector<CallFrame>> const call_frames = {{}};

        BlockHeader const header{
            .number = 254,
            .timestamp = MONAD_NEXT,
            .base_fee_per_gas = BASE_FEE_PER_GAS};

        commit_sequential(
            tdb,
            StateDeltas({
                {
                    sender,
                    StateDelta{.account = {sender_acc, sender_acc2}},
                },
            }),
            {},
            header,
            receipts,
            call_frames,
            senders,
            transactions);
    }
    // Setup target block transactions.
    std::vector<Transaction> const transactions = {tx};
    std::vector<Address> const senders = {sender};
    std::vector<std::vector<std::optional<Address>>> const authorities = {{}};
    std::vector<Receipt> const receipts = {{}};
    std::vector<std::vector<CallFrame>> const call_frames = {{}};

    BlockHeader const header{
        .number = 255,
        .timestamp = MONAD_NEXT,
        .base_fee_per_gas = BASE_FEE_PER_GAS};

    Account sender_acc3 = sender_acc2;
    sender_acc3.nonce += 1;

    commit_sequential(
        tdb,
        StateDeltas({
            {
                sender,
                StateDelta{.account = {sender_acc2, sender_acc3}},
            },
        }),
        {},
        header,
        receipts,
        call_frames,
        senders,
        transactions);

    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);
    auto const rlp_parent_id = to_vec(rlp::encode_bytes32(bytes32_t{}));
    auto const rlp_grandparent_id = to_vec(rlp::encode_bytes32(bytes32_t{}));

    {
        // Simulate the transaction to verify that it indeed should revert.
        ankerl::unordered_dense::segmented_set<Address> const
            grandparent_senders_and_authorities;
        ankerl::unordered_dense::segmented_set<Address> const
            parent_senders_and_authorities = {sender};
        ankerl::unordered_dense::segmented_set<Address> const
            senders_and_authorities = {sender};
        ChainContext<monad::MonadTraits<MONAD_NEXT>> const chain_context{
            .grandparent_senders_and_authorities =
                grandparent_senders_and_authorities,
            .parent_senders_and_authorities = parent_senders_and_authorities,
            .senders_and_authorities = senders_and_authorities,
            .senders = senders,
            .authorities = authorities};

        BlockState block_state{tdb, vm};
        State state{
            block_state, Incarnation{header.number - 1, Incarnation::LAST_TX}};
        trace::StateTracer noop_state_tracer = std::monostate{};
        init_reserve_balance_context<monad::MonadTraits<MONAD_NEXT>>(
            state,
            sender,
            tx,
            header.base_fee_per_gas,
            0,
            noop_state_tracer,
            chain_context);
        state.subtract_from_balance(sender, gas_fee);
        state.subtract_from_balance(sender, value);
        EXPECT_TRUE(block_state.can_merge(state));
        bool const should_revert =
            revert_transaction<monad::MonadTraits<MONAD_NEXT>>(
                sender,
                tx,
                BASE_FEE_PER_GAS,
                0, // transaction index
                state,
                noop_state_tracer,
                chain_context);
        EXPECT_TRUE(should_revert);
    }

    auto *executor = create_executor(dbname.string());

    struct callback_context statediff_ctx_1;

    // StateDiff trace
    {
        boost::fibers::future<void> f_1 = statediff_ctx_1.promise.get_future();
        monad_executor_run_transactions(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_header),
            header.number,
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_parent_id),
            to_byte_view(rlp_grandparent_id),
            0,
            complete_callback,
            (void *)&statediff_ctx_1,
            PRESTATE_TRACER,
            {.diff_mode = true});
        f_1.get();

        // TODO(dhil): this should really be EMVC_REVERT, but currently
        // `monad_executor` returns `CallStatus::Success` if the
        // `Result`-object returned by `execute_transaction` is constructed
        // using the success constructor.
        EXPECT_EQ(
            statediff_ctx_1.result->status_code,
            std::to_underlying(CallStatus::Success))
            << statediff_ctx_1.result->message;

        std::vector<uint8_t> const encoded_state_diff_trace_1(
            statediff_ctx_1.result->encoded_trace,
            statediff_ctx_1.result->encoded_trace +
                statediff_ctx_1.result->encoded_trace_len);

        auto const *const expected_1 = R"({
            "post": {
                "0x4ae670ab7f6f092aae0411169e47c482a1fd262b": {
                    "balance": "0x6f05b59d3b200000",
                    "nonce": 2
                }
            },
            "pre": {
                "0x4ae670ab7f6f092aae0411169e47c482a1fd262b": {
                    "balance": "0x8ac7230489e80000",
                    "nonce": 1
                }
            }
        })";

        EXPECT_EQ(
            nlohmann::json::parse(expected_1),
            nlohmann::json::from_cbor(encoded_state_diff_trace_1));
    }

    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, prestate_trace_near_genesis)
{
    static constexpr Address ADDR_A =
        0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_address;

    auto const next_sig = [&]() -> SignatureAndChain {
        static uint64_t r = 1;
        MonadDevnet const devnet;
        return SignatureAndChain{{r++, 1, 1}, devnet.get_chain_id()};
    };

    Transaction const block1_tx{
        .sc = next_sig(),
        .nonce = 1,
        .gas_limit = 21000,
        .value = uint256_t{uint64_t{0x01}},
        .to = ADDR_A,
    };

    Transaction const block2_tx{
        .sc = next_sig(),
        .nonce = 1,
        .gas_limit = 42000,
        .value = uint256_t{uint64_t{0xAA}},
        .to = ADDR_A,
    };

    auto const block1_tx_sender = recover_sender(block1_tx).value();
    auto const block2_tx_sender = recover_sender(block2_tx).value();

    {
        // Initial state.
        StateDeltas deltas{
            {ADDR_A,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = uint256_t{uint64_t{0x01}}, .nonce = 1}}}},
            {block1_tx_sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = std::numeric_limits<uint256_t>::max(),
                          .nonce = block1_tx.nonce}}}},
            {block2_tx_sender,
             StateDelta{
                 .account = {
                     std::nullopt,
                     Account{
                         .balance =
                             uint256_t{std::numeric_limits<uint64_t>::max()},
                         .nonce = block2_tx.nonce}}}}};

        commit_sequential(
            tdb, StateDeltas(std::move(deltas)), {}, BlockHeader{.number = 0});
    }

    // Genesis block
    BlockHeader const header{.number = 0};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);
    auto const rlp_parent_id = to_vec(rlp::encode_bytes32(bytes32_t{}));
    auto const rlp_grandparent_id = to_vec(rlp::encode_bytes32(bytes32_t{}));

    auto *executor = create_executor(dbname.string());

    struct callback_context genesis_prestate_ctx;
    {
        boost::fibers::future<void> f =
            genesis_prestate_ctx.promise.get_future();
        monad_executor_run_transactions(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_header),
            0,
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_parent_id),
            to_byte_view(rlp_grandparent_id),
            -1,
            complete_callback,
            (void *)&genesis_prestate_ctx,
            PRESTATE_TRACER,
            prestate_tracer_config);
        f.get();

        ASSERT_TRUE(
            genesis_prestate_ctx.result->status_code ==
            std::to_underlying(CallStatus::Rejected));

        char const *const expected_message = "cannot trace genesis block";

        EXPECT_TRUE(
            std::strcmp(
                genesis_prestate_ctx.result->message, expected_message) == 0);
    }

    // Block 1
    struct callback_context block1_prestate_ctx;
    {
        std::vector<Transaction> const transactions = {block1_tx};
        std::vector<Address> const senders = {block1_tx_sender};
        std::vector<Receipt> const receipts = {{}};
        std::vector<std::vector<CallFrame>> const call_frames = {{}};

        BlockHeader const header{.number = 1};
        auto const rlp_header = to_vec(rlp::encode_block_header(header));

        commit_sequential(
            tdb,
            StateDeltas({}),
            {},
            header,
            receipts,
            call_frames,
            senders,
            transactions);

        boost::fibers::future<void> f =
            block1_prestate_ctx.promise.get_future();
        monad_executor_run_transactions(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_header),
            header.number,
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_parent_id),
            to_byte_view(rlp_grandparent_id),
            0,
            complete_callback,
            (void *)&block1_prestate_ctx,
            PRESTATE_TRACER,
            prestate_tracer_config);
        f.get();

        ASSERT_TRUE(
            block1_prestate_ctx.result->status_code ==
            std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_pre_state_trace(
            block1_prestate_ctx.result->encoded_trace,
            block1_prestate_ctx.result->encoded_trace +
                block1_prestate_ctx.result->encoded_trace_len);

        auto const *const expected = R"({
            "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                "balance": "0x1",
                "nonce": 1
            },
            "0xbedcab535cc48a9bd659ac448f092d02ba23a05a": {
                "balance": "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
                "nonce":1
            }
        })";
        EXPECT_EQ(
            nlohmann::json::parse(expected),
            nlohmann::json::from_cbor(encoded_pre_state_trace));
    }

    // Block 2
    struct callback_context block2_prestate_ctx;
    {
        std::vector<Transaction> const transactions = {block2_tx};
        std::vector<Address> const senders = {block2_tx_sender};
        std::vector<Receipt> const receipts = {{}};
        std::vector<std::vector<CallFrame>> const call_frames = {{}};

        BlockHeader const header{.number = 2};
        auto const rlp_header = to_vec(rlp::encode_block_header(header));

        commit_sequential(
            tdb,
            StateDeltas({}),
            {},
            header,
            receipts,
            call_frames,
            senders,
            transactions);

        boost::fibers::future<void> f =
            block2_prestate_ctx.promise.get_future();
        monad_executor_run_transactions(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_header),
            header.number,
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_parent_id),
            to_byte_view(rlp_grandparent_id),
            0,
            complete_callback,
            (void *)&block2_prestate_ctx,
            PRESTATE_TRACER,
            prestate_tracer_config);
        f.get();

        ASSERT_TRUE(
            block2_prestate_ctx.result->status_code ==
            std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_pre_state_trace(
            block2_prestate_ctx.result->encoded_trace,
            block2_prestate_ctx.result->encoded_trace +
                block2_prestate_ctx.result->encoded_trace_len);

        auto const *const expected = R"({
            "0xa6b8a0d6cbd7623be3a45d2164c436e6d3462d99": {
                "balance": "0xffffffffffffffff",
                "nonce": 1
            },
            "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                "balance": "0x1",
                "nonce":1
            }
        })";

        EXPECT_EQ(
            nlohmann::json::parse(expected),
            nlohmann::json::from_cbor(encoded_pre_state_trace));
    }

    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, access_list_trace)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    static constexpr auto sender =
        0x00000000000000000000000000000000deadbeef_address;

    // SSTORE(1, 1)
    static constexpr auto contract_address =
        0x00000000000000000000000000000000aaaaaaaa_address;
    auto const contract_code = 0x6001600155_bytes;
    auto const contract_code_hash = to_bytes(keccak256(contract_code));
    auto const contract_icode = monad::vm::make_shared_intercode(contract_code);

    auto const header = BlockHeader{.number = 256};

    commit_sequential(
        tdb,
        StateDeltas(
            {{sender,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = std::numeric_limits<uint256_t>::max(),
                           .code_hash = NULL_HASH}}}},
             {contract_address,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0, .code_hash = contract_code_hash}}}}}),
        Code{
            {contract_code_hash, contract_icode},
        },
        header);

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 1'000'000,
        .value = 0,
        .to = contract_address,
    };

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(sender)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;

    {
        boost::fibers::future<void> f = ctx.promise.get_future();
        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_header),
            to_byte_view(rlp_sender),
            header.number,
            to_byte_view(rlp_block_id),
            state_override,
            complete_callback,
            (void *)&ctx,
            ACCESS_LIST_TRACER,
            call_tracer_max_size,
            prestate_tracer_config);
        f.get();

        ASSERT_TRUE(
            ctx.result->status_code == std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_trace(
            ctx.result->encoded_trace,
            ctx.result->encoded_trace + ctx.result->encoded_trace_len);

        auto const *const expected = R"([
            {
                "address" : "0x00000000000000000000000000000000aaaaaaaa",
                "storageKeys" : [
                    "0x0000000000000000000000000000000000000000000000000000000000000001"
                ]
            }
        ])";

        EXPECT_EQ(
            nlohmann::json::parse(expected),
            nlohmann::json::from_cbor(encoded_trace));
    }

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, access_list_trace_reverted_call)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    static constexpr auto sender =
        0x00000000000000000000000000000000deadbeef_address;

    static constexpr auto contract_address =
        0x00000000000000000000000000000000aaaaaaaa_address;
    // CALLDATALOAD(0); SLOAD; REVERT(0, 0)
    auto const contract_code = 0x6000355460006000fd_bytes;
    auto const contract_code_hash = to_bytes(keccak256(contract_code));
    auto const contract_icode = monad::vm::make_shared_intercode(contract_code);

    auto const header = BlockHeader{.number = 256};

    commit_sequential(
        tdb,
        StateDeltas(
            {{sender,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = std::numeric_limits<uint256_t>::max(),
                           .code_hash = NULL_HASH}}}},
             {contract_address,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0, .code_hash = contract_code_hash}}}}}),
        Code{
            {contract_code_hash, contract_icode},
        },
        header);

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 1'000'000,
        .value = 0,
        .to = contract_address,
        .data =
            0x7300000000000000000000000000000000000000000000000000000000000000_bytes,
    };

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(sender)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;

    {
        boost::fibers::future<void> f = ctx.promise.get_future();
        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_header),
            to_byte_view(rlp_sender),
            header.number,
            to_byte_view(rlp_block_id),
            state_override,
            complete_callback,
            (void *)&ctx,
            ACCESS_LIST_TRACER,
            call_tracer_max_size,
            prestate_tracer_config);
        f.get();

        ASSERT_TRUE(
            ctx.result->status_code == std::to_underlying(CallStatus::Revert));
        ASSERT_NE(ctx.result->encoded_trace, nullptr);
        ASSERT_GT(ctx.result->encoded_trace_len, 0);

        std::vector<uint8_t> const encoded_trace(
            ctx.result->encoded_trace,
            ctx.result->encoded_trace + ctx.result->encoded_trace_len);

        auto const *const expected = R"([
            {
                "address" : "0x00000000000000000000000000000000aaaaaaaa",
                "storageKeys" : [
                    "0x7300000000000000000000000000000000000000000000000000000000000000"
                ]
            }
        ])";

        EXPECT_EQ(
            nlohmann::json::parse(expected),
            nlohmann::json::from_cbor(encoded_trace));
    }

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

// Requires CHAIN_CONFIG_MONAD_DEVNET (MONAD_NEXT), which activates
// mip_8_active().
TEST_F(EthCallFixture, access_list_trace_page_dedup)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    static constexpr auto sender =
        0x00000000000000000000000000000000deadbeef_address;

    // SSTORE(0, 1); SSTORE(1, 1) — both slots on page 0 (page_shift=7, 128-slot
    // pages)
    static constexpr auto contract_address =
        0x00000000000000000000000000000000aaaaaaaa_address;
    auto const contract_code = 0x60016000556001600155_bytes;
    auto const contract_code_hash = to_bytes(keccak256(contract_code));
    auto const contract_icode = vm::make_shared_intercode(contract_code);

    auto const header = BlockHeader{.number = 256};

    commit_sequential(
        tdb,
        StateDeltas(
            {{sender,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = std::numeric_limits<uint256_t>::max(),
                           .code_hash = NULL_HASH}}}},
             {contract_address,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0, .code_hash = contract_code_hash}}}}}),
        Code{
            {contract_code_hash, contract_icode},
        },
        header);

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 1'000'000,
        .value = 0,
        .to = contract_address,
    };

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(sender)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;

    {
        boost::fibers::future<void> f = ctx.promise.get_future();
        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_header),
            to_byte_view(rlp_sender),
            header.number,
            to_byte_view(rlp_block_id),
            state_override,
            complete_callback,
            (void *)&ctx,
            ACCESS_LIST_TRACER,
            call_tracer_max_size,
            prestate_tracer_config);
        f.get();

        ASSERT_TRUE(
            ctx.result->status_code == std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_trace(
            ctx.result->encoded_trace,
            ctx.result->encoded_trace + ctx.result->encoded_trace_len);

        // Under page_gas, only the minimum slot per page is returned.
        // Slots 0x00 and 0x01 share page 0; only 0x00 survives dedup.
        auto const *const expected = R"([
            {
                "address" : "0x00000000000000000000000000000000aaaaaaaa",
                "storageKeys" : [
                    "0x0000000000000000000000000000000000000000000000000000000000000000"
                ]
            }
        ])";

        EXPECT_EQ(
            nlohmann::json::parse(expected),
            nlohmann::json::from_cbor(encoded_trace));
    }

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, access_list_trace_empty)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    static constexpr auto sender =
        0x00000000000000000000000000000000deadbeef_address;

    // STOP
    static constexpr auto contract_address =
        0x00000000000000000000000000000000aaaaaaaa_address;
    auto const contract_code = 0x00_bytes;
    auto const contract_code_hash = to_bytes(keccak256(contract_code));
    auto const contract_icode = monad::vm::make_shared_intercode(contract_code);

    auto const header = BlockHeader{.number = 256};

    commit_sequential(
        tdb,
        StateDeltas(
            {{sender,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = std::numeric_limits<uint256_t>::max(),
                           .code_hash = NULL_HASH}}}},
             {contract_address,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0, .code_hash = contract_code_hash}}}}}),
        Code{
            {contract_code_hash, contract_icode},
        },
        header);

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 1'000'000,
        .value = 0,
        .to = contract_address,
    };

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(sender)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;

    {
        boost::fibers::future<void> f = ctx.promise.get_future();
        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_header),
            to_byte_view(rlp_sender),
            header.number,
            to_byte_view(rlp_block_id),
            state_override,
            complete_callback,
            (void *)&ctx,
            ACCESS_LIST_TRACER,
            call_tracer_max_size,
            prestate_tracer_config);
        f.get();

        ASSERT_TRUE(
            ctx.result->status_code == std::to_underlying(CallStatus::Success));
        EXPECT_EQ(ctx.result->encoded_trace, nullptr);
        EXPECT_EQ(ctx.result->encoded_trace_len, 0);
    }

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, access_list_trace_nested)
{
    static constexpr auto sender =
        0x00000000000000000000000000000000deadbeef_address;

    static constexpr auto a_address =
        0x00000000000000000000000000000000aaaaaaaa_address;
    // SSTORE(0, 2); CALL(b)
    auto const a_code =
        0x60025f555f5f5f5f5f7300000000000000000000000000000000bbbbbbbb5af1_bytes;
    auto const a_code_hash = to_bytes(keccak256(a_code));
    auto const a_icode = monad::vm::make_shared_intercode(a_code);

    static constexpr auto b_address =
        0x00000000000000000000000000000000bbbbbbbb_address;
    // SSTORE(1, 1)
    auto const b_code = 0x6001600155_bytes;
    auto const b_code_hash = to_bytes(keccak256(b_code));
    auto const b_icode = monad::vm::make_shared_intercode(b_code);

    commit_sequential(
        tdb,
        StateDeltas(
            {{sender,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = std::numeric_limits<uint256_t>::max(),
                           .code_hash = NULL_HASH}}}},
             {a_address,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 0, .code_hash = a_code_hash}}}},
             {b_address,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 0, .code_hash = b_code_hash}}}}}),
        Code{
            {a_code_hash, a_icode},
            {b_code_hash, b_icode},
        },
        BlockHeader{.number = 0});
    BlockHeader const header{.number = 0};

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 1'000'000,
        .value = 0,
        .to = a_address,
        .data = byte_string{},
    };

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(sender)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        ACCESS_LIST_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    EXPECT_TRUE(
        ctx.result->status_code == std::to_underlying(CallStatus::Success));

    std::vector<uint8_t> const encoded_trace(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    auto const *const expected = R"([
        {
            "address" : "0x00000000000000000000000000000000aaaaaaaa",
            "storageKeys" : [
                "0x0000000000000000000000000000000000000000000000000000000000000000"
            ]
        },
        {
            "address" : "0x00000000000000000000000000000000bbbbbbbb",
            "storageKeys" : [
                "0x0000000000000000000000000000000000000000000000000000000000000001"
            ]
        }
    ])";

    EXPECT_EQ(
        nlohmann::json::parse(expected),
        nlohmann::json::from_cbor(encoded_trace));

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, access_list_trace_nested_reverted_call)
{
    static constexpr auto sender =
        0x00000000000000000000000000000000deadbeef_address;

    static constexpr auto a_address =
        0x00000000000000000000000000000000aaaaaaaa_address;
    // SSTORE(0, 2); CALL(b)
    auto const a_code =
        0x60025f555f5f5f5f5f7300000000000000000000000000000000bbbbbbbb5af1_bytes;
    auto const a_code_hash = to_bytes(keccak256(a_code));
    auto const a_icode = monad::vm::make_shared_intercode(a_code);

    static constexpr auto b_address =
        0x00000000000000000000000000000000bbbbbbbb_address;
    // SLOAD(2); REVERT(0, 0)
    auto const b_code = 0x60025460006000fd_bytes;
    auto const b_code_hash = to_bytes(keccak256(b_code));
    auto const b_icode = monad::vm::make_shared_intercode(b_code);

    commit_sequential(
        tdb,
        StateDeltas(
            {{sender,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = std::numeric_limits<uint256_t>::max(),
                           .code_hash = NULL_HASH}}}},
             {a_address,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 0, .code_hash = a_code_hash}}}},
             {b_address,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 0, .code_hash = b_code_hash}}}}}),
        Code{
            {a_code_hash, a_icode},
            {b_code_hash, b_icode},
        },
        BlockHeader{.number = 0});
    BlockHeader const header{.number = 0};

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 1'000'000,
        .value = 0,
        .to = a_address,
        .data = byte_string{},
    };

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(sender)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        ACCESS_LIST_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    EXPECT_TRUE(
        ctx.result->status_code == std::to_underlying(CallStatus::Success));
    ASSERT_NE(ctx.result->encoded_trace, nullptr);
    ASSERT_GT(ctx.result->encoded_trace_len, 0);

    std::vector<uint8_t> const encoded_trace(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    auto const *const expected = R"([
        {
            "address" : "0x00000000000000000000000000000000aaaaaaaa",
            "storageKeys" : [
                "0x0000000000000000000000000000000000000000000000000000000000000000"
            ]
        },
        {
            "address" : "0x00000000000000000000000000000000bbbbbbbb",
            "storageKeys" : [
                "0x0000000000000000000000000000000000000000000000000000000000000002"
            ]
        }
    ])";

    EXPECT_EQ(
        nlohmann::json::parse(expected),
        nlohmann::json::from_cbor(encoded_trace));

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

// EIP-7702 warms a transaction's authorities, so the access list omits them
// unless their storage is accessed. eth_call recovers the authorities after
// static validation and only then hands them to the state tracer, so this
// checks that the tracer receives them. The call reads the balances of the
// authority and of an unrelated account; only the latter is listed.
TEST_F(EthCallFixture, access_list_trace_omits_authority)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    static constexpr auto sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr auto contract_address =
        0x00000000000000000000000000000000aaaaaaaa_address;
    static constexpr auto unrelated =
        0x00000000000000000000000000000000bbbbbbbb_address;
    static constexpr auto delegate =
        0x00000000000000000000000000000000cccccccc_address;

    auto const auth = sign_authorization(
        AuthorizationEntry{
            .sc = {.chain_id = uint256_t{20143}},
            .address = delegate,
            .nonce = 0,
        },
        0x4c0883a69102937d6231471b5dbb6204fe5129617082792ae468d01a3f362318_bytes32);
    auto const authority = recover_authority(auth);
    ASSERT_TRUE(authority.has_value());

    auto const header = BlockHeader{.number = 256};
    for (Address const &address :
         {sender, contract_address, unrelated, header.beneficiary}) {
        ASSERT_NE(*authority, address);
    }

    // BALANCE(authority) POP BALANCE(unrelated) POP STOP
    byte_string contract_code{0x73};
    contract_code.append(authority->bytes, sizeof(authority->bytes));
    contract_code += byte_string{0x31, 0x50, 0x73};
    contract_code.append(unrelated.bytes, sizeof(unrelated.bytes));
    contract_code += byte_string{0x31, 0x50, 0x00};
    auto const contract_code_hash = to_bytes(keccak256(contract_code));
    auto const contract_icode = monad::vm::make_shared_intercode(contract_code);

    commit_sequential(
        tdb,
        StateDeltas(
            {{sender,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = std::numeric_limits<uint256_t>::max(),
                           .code_hash = NULL_HASH}}}},
             {contract_address,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0, .code_hash = contract_code_hash}}}}}),
        Code{
            {contract_code_hash, contract_icode},
        },
        header);

    Transaction const tx{
        .sc = {.chain_id = devnet_chain_id},
        .max_fee_per_gas = 1,
        .gas_limit = 1'000'000,
        .value = 0,
        .to = contract_address,
        .type = TransactionType::eip7702,
        .authorization_list = {auth},
    };

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(sender)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *const executor = create_executor(dbname.string());
    auto *const state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        ACCESS_LIST_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));

    std::vector<uint8_t> const encoded_trace(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    auto const *const expected = R"([
        {
            "address" : "0x00000000000000000000000000000000bbbbbbbb",
            "storageKeys" : []
        }
    ])";

    EXPECT_EQ(
        nlohmann::json::parse(expected),
        nlohmann::json::from_cbor(encoded_trace));

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, prestate_state_overrides)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    static constexpr auto from = Address{};

    std::string const tx_data =
        "0x604580600e600039806000f350fe7fffffffffffffffffffffffffffffffffffffff"
        "ffffffffffffffffffffffffe03601600081602082378035828234f580151560395781"
        "82fd5b8082525050506014600cf3";

    Transaction const tx{
        .gas_limit = 200000u, .data = from_hex(tx_data).value()};
    BlockHeader const header{.number = 256};

    commit_sequential(tdb, StateDeltas({}), {}, header);

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(from)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();
    add_override_address(state_override, from.bytes, sizeof(Address));
    set_override_balance(
        state_override,
        from.bytes,
        sizeof(Address),
        (0xFFFF_bytes32).bytes,
        sizeof(bytes32_t));
    set_override_nonce(state_override, from.bytes, sizeof(Address), 1024);
    uint8_t code[] = {0x00, 0x01, 0x02, 0x03, 0x04};
    set_override_code(
        state_override, from.bytes, sizeof(Address), code, sizeof(code));

    struct callback_context prestate_ctx;
    struct callback_context statediff_ctx;

    // PreState trace
    {
        boost::fibers::future<void> f = prestate_ctx.promise.get_future();
        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_header),
            to_byte_view(rlp_sender),
            header.number,
            to_byte_view(rlp_block_id),
            state_override,
            complete_callback,
            (void *)&prestate_ctx,
            PRESTATE_TRACER,
            call_tracer_max_size,
            prestate_tracer_config);
        f.get();

        ASSERT_TRUE(
            prestate_ctx.result->status_code ==
            std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_pre_state_trace(
            prestate_ctx.result->encoded_trace,
            prestate_ctx.result->encoded_trace +
                prestate_ctx.result->encoded_trace_len);

        auto const *const expected = R"({
            "0x0000000000000000000000000000000000000000": {
                "balance": "0xffff",
                "code": "0x0001020304",
                "codeHash": "0xb76772ee47306482c3e219e9034bcf3f79a9bc88d6317735cd5a0e21d661acf6",
                "nonce": 1024
            },
            "0x8f40531f4fd16955712e2a83bdc817515853b9ea": {
                "balance": "0x0"
            }
        })";
        EXPECT_EQ(
            nlohmann::json::parse(expected),
            nlohmann::json::from_cbor(encoded_pre_state_trace));
    }

    // StateDelta Trace
    {
        boost::fibers::future<void> f = statediff_ctx.promise.get_future();
        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_header),
            to_byte_view(rlp_sender),
            header.number,
            to_byte_view(rlp_block_id),
            state_override,
            complete_callback,
            (void *)&statediff_ctx,
            PRESTATE_TRACER,
            call_tracer_max_size,
            {.diff_mode = true});
        f.get();

        ASSERT_TRUE(
            statediff_ctx.result->status_code ==
            std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_state_deltas_trace(
            statediff_ctx.result->encoded_trace,
            statediff_ctx.result->encoded_trace +
                statediff_ctx.result->encoded_trace_len);

        auto const *const expected = R"({
            "post":{
                "0x0000000000000000000000000000000000000000":{
                    "nonce": 1025
                },
                "0x8f40531f4fd16955712e2a83bdc817515853b9ea":{
                    "balance": "0x0",
                    "code": "0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe03601600081602082378035828234f58015156039578182fd5b8082525050506014600cf3",
                    "codeHash": "0x2fa86add0aed31f33a762c9d88e807c475bd51d0f52bd0955754b2608f7e4989",
                    "nonce": 1
                }
            },
            "pre":{
                "0x0000000000000000000000000000000000000000":{
                    "balance": "0xffff",
                    "code": "0x0001020304",
                    "codeHash": "0xb76772ee47306482c3e219e9034bcf3f79a9bc88d6317735cd5a0e21d661acf6",
                    "nonce": 1024
                }
            }
        })";

        EXPECT_EQ(
            nlohmann::json::parse(expected),
            nlohmann::json::from_cbor(encoded_state_deltas_trace));
    }

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TYPED_TEST(EthCallEncodingFixture, prestate_override_state)
{
    static constexpr Address CONTRACT_ADDR =
        0xcccccccccccccccccccccccccccccccccccccccc_address;

    using namespace monad::vm::utils;
    auto const eb = evm_as::latest()
                        .push(1)
                        .sload()
                        .push0()
                        .sload()
                        .add()
                        .push0()
                        .mstore()
                        .push(32)
                        .push0()
                        .return_();
    std::vector<uint8_t> bytecode_container{};
    ASSERT_TRUE(evm_as::validate(eb));
    evm_as::compile(eb, bytecode_container);
    byte_string_view const bytecode_view{
        bytecode_container.data(), bytecode_container.size()};
    auto const code_hash = to_bytes(keccak256(bytecode_view));
    auto const compiled_code = vm::make_shared_intercode(bytecode_view);

    bytes32_t const storage_key = store_be_as<bytes32_t>(uint256_t{0});
    bytes32_t const storage_value = store_be_as<bytes32_t>(uint256_t{64});

    bytes32_t const other_storage_key = store_be_as<bytes32_t>(uint256_t{1});
    bytes32_t const other_storage_value =
        store_be_as<bytes32_t>(uint256_t{128});

    bytes32_t const untouched_storage_key =
        store_be_as<bytes32_t>(uint256_t{2});
    bytes32_t const untouched_storage_value =
        store_be_as<bytes32_t>(uint256_t{256});

    StateDeltas deltas{
        {CONTRACT_ADDR,
         StateDelta{
             .account =
                 AccountDelta{
                     std::nullopt,
                     Account{
                         .balance = 0x0,
                         .code_hash = code_hash,
                         .nonce = 1,
                     }},
             .storage =
                 StorageDeltas{{storage_key, {bytes32_t{}, storage_value}}}}}};

    commit_sequential(
        this->tdb,
        StateDeltas(std::move(deltas)),
        {{code_hash, compiled_code}},
        BlockHeader{.number = 0});

    auto const storage = this->tdb.read_storage(
        CONTRACT_ADDR, Incarnation{0, 0}, store_be_as<bytes32_t>(uint256_t{0}));
    ASSERT_EQ(storage, store_be_as<bytes32_t>(uint256_t{uint64_t{64}}));

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(
            this->tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    static constexpr auto from = Address{};

    Transaction const tx{.gas_limit = 200000u, .to = CONTRACT_ADDR};
    BlockHeader const header{.number = 256};

    commit_sequential(this->tdb, StateDeltas({}), {}, header);

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(from)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(this->dbname.string());

    // Test 'state' override option. It should wipe the existing and update the
    // given slots.
    struct callback_context ctx_state;
    {
        auto *state_override = monad_state_override_create();
        add_override_address(
            state_override, CONTRACT_ADDR.bytes, sizeof(Address));
        set_override_state(
            state_override,
            CONTRACT_ADDR.bytes,
            sizeof(Address),
            other_storage_key.bytes,
            sizeof(bytes32_t),
            other_storage_value.bytes,
            sizeof(bytes32_t));
        set_override_state(
            state_override,
            CONTRACT_ADDR.bytes,
            sizeof(Address),
            untouched_storage_key.bytes,
            sizeof(bytes32_t),
            untouched_storage_value.bytes,
            sizeof(bytes32_t));

        boost::fibers::future<void> f = ctx_state.promise.get_future();
        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_header),
            to_byte_view(rlp_sender),
            header.number,
            to_byte_view(rlp_block_id),
            state_override,
            complete_callback,
            (void *)&ctx_state,
            PRESTATE_TRACER,
            call_tracer_max_size,
            prestate_tracer_config);
        f.get();

        ASSERT_TRUE(
            ctx_state.result->status_code ==
            std::to_underlying(CallStatus::Success));
        ASSERT_EQ(ctx_state.result->output_data_len, sizeof(bytes32_t));

        bytes32_t result;
        std::memcpy(
            result.bytes, ctx_state.result->output_data, sizeof(bytes32_t));

        bytes32_t const expected =
            store_be_as<bytes32_t>(uint256_t{uint64_t{128}});

        EXPECT_EQ(result, expected);

        std::vector<uint8_t> const encoded_prestate_trace(
            ctx_state.result->encoded_trace,
            ctx_state.result->encoded_trace +
                ctx_state.result->encoded_trace_len);

        auto const *const expected_json = R"({
            "0x0000000000000000000000000000000000000000": {
                "balance": "0x0"
            },
            "0xcccccccccccccccccccccccccccccccccccccccc": {
                "balance": "0x0",
                "code": "0x6001545f54015f5260205ff3",
                "codeHash": "0x28acad9e84321ae94ea0647169731a734e648c18e2ea0588508c1a0cd56fcd41",
                "nonce": 1,
                "storage": {
                    "0x0000000000000000000000000000000000000000000000000000000000000000": "0x0000000000000000000000000000000000000000000000000000000000000000",
                    "0x0000000000000000000000000000000000000000000000000000000000000001": "0x0000000000000000000000000000000000000000000000000000000000000080"
                }
            }
        })";

        EXPECT_EQ(
            nlohmann::json::parse(expected_json),
            nlohmann::json::from_cbor(encoded_prestate_trace));

        monad_state_override_destroy(state_override);
    }

    // Similar to above, but test state diff override. It should keep existing
    // and update the given slots.
    struct callback_context ctx_statediff;
    {
        auto *state_override = monad_state_override_create();
        add_override_address(
            state_override, CONTRACT_ADDR.bytes, sizeof(Address));
        set_override_state_diff(
            state_override,
            CONTRACT_ADDR.bytes,
            sizeof(Address),
            other_storage_key.bytes,
            sizeof(bytes32_t),
            other_storage_value.bytes,
            sizeof(bytes32_t));
        set_override_state_diff(
            state_override,
            CONTRACT_ADDR.bytes,
            sizeof(Address),
            untouched_storage_key.bytes,
            sizeof(bytes32_t),
            untouched_storage_value.bytes,
            sizeof(bytes32_t));

        boost::fibers::future<void> f = ctx_statediff.promise.get_future();
        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_header),
            to_byte_view(rlp_sender),
            header.number,
            to_byte_view(rlp_block_id),
            state_override,
            complete_callback,
            (void *)&ctx_statediff,
            PRESTATE_TRACER,
            call_tracer_max_size,
            prestate_tracer_config);
        f.get();

        ASSERT_TRUE(
            ctx_statediff.result->status_code ==
            std::to_underlying(CallStatus::Success));
        ASSERT_EQ(ctx_statediff.result->output_data_len, sizeof(bytes32_t));

        bytes32_t result;
        std::memcpy(
            result.bytes, ctx_statediff.result->output_data, sizeof(bytes32_t));

        bytes32_t const expected =
            store_be_as<bytes32_t>(uint256_t{uint64_t{192}});

        EXPECT_EQ(result, expected);

        std::vector<uint8_t> const encoded_prestate_trace(
            ctx_statediff.result->encoded_trace,
            ctx_statediff.result->encoded_trace +
                ctx_statediff.result->encoded_trace_len);

        auto const *const expected_json = R"({
            "0x0000000000000000000000000000000000000000": {
                "balance": "0x0"
            },
            "0xcccccccccccccccccccccccccccccccccccccccc": {
                "balance": "0x0",
                "code": "0x6001545f54015f5260205ff3",
                "codeHash": "0x28acad9e84321ae94ea0647169731a734e648c18e2ea0588508c1a0cd56fcd41",
                "nonce": 1,
                "storage": {
                    "0x0000000000000000000000000000000000000000000000000000000000000000": "0x0000000000000000000000000000000000000000000000000000000000000040",
                    "0x0000000000000000000000000000000000000000000000000000000000000001": "0x0000000000000000000000000000000000000000000000000000000000000080"
                }
            }
        })";

        EXPECT_EQ(
            nlohmann::json::parse(expected_json),
            nlohmann::json::from_cbor(encoded_prestate_trace));

        monad_state_override_destroy(state_override);
    }

    monad_executor_destroy(executor);
}

// Check that simulating a transaction that causes an EIP-7702-delegated account
// to dip into its reserve balance would revert as it would during live block
// execution.
TEST_F(EthCallFixture, eth_call_reserve_balance)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    // Scenario:
    // - sender is an EOA with 100 MON balance
    // - delegated_eoa is an EOA delegated to the code at contract, with 7 MON
    //   balance
    // - the contract code is hard-coded to send 5 MON to recipient on any call
    //
    // Therefore, sender calling delegated_eoa with 3 MON call value should
    // revert because delegated_eoa will finish the transaction with less than
    // 10 MON and less than its original balance, failing the reserve balance
    // checks.

    static constexpr auto sender =
        0x0000000000000000000000000000000011111111_address;

    static constexpr auto delegated_eoa =
        0x0000000000000000000000000000000022222222_address;

    static constexpr auto contract =
        0x0000000000000000000000000000000033333333_address;

    static constexpr auto recipient =
        0x0000000000000000000000000000000044444444_address;

    // Delegate to contract
    auto const delegated_eoa_code =
        0xef01000000000000000000000000000000000033333333_bytes;
    auto const delegated_eoa_code_hash =
        to_bytes(keccak256(delegated_eoa_code));
    auto const delegated_eoa_icode =
        monad::vm::make_shared_intercode(delegated_eoa_code);

    EXPECT_TRUE(vm::evm::is_delegated(delegated_eoa_code));

    // Transfer 5 MON to receipient
    auto const contract_code =
        from_hex("0x5f5f5f5f674563918244f40000730000000000000000000000000"
                 "0000000444444445af1")
            .value();
    auto const contract_code_hash = to_bytes(keccak256(contract_code));
    auto const contract_icode = monad::vm::make_shared_intercode(contract_code);

    BlockHeader const header{.number = 256};

    commit_sequential(
        tdb,
        StateDeltas({
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 100_ether,
                          .code_hash = NULL_HASH,
                          .nonce = 0}}}},
            {delegated_eoa,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 7_ether,
                          .code_hash = delegated_eoa_code_hash,
                          .nonce = 0}}}},
            {contract,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = contract_code_hash,
                          .nonce = 0}}}},
            {recipient,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0, .code_hash = NULL_HASH, .nonce = 0}}}},
        }),
        Code{
            {contract_code_hash, contract_icode},
            {delegated_eoa_code_hash, delegated_eoa_icode},
        },
        header);

    Transaction const tx{
        .gas_limit = 200000u,
        .value = 3_ether,
        .to = delegated_eoa,
    };

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(sender)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        NOOP_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    EXPECT_EQ(
        ctx.result->status_code,
        std::to_underlying(CallStatus::ReserveBalanceViolation));

    monad_executor_destroy(executor);
    monad_state_override_destroy(state_override);
}

// Check that simulated transactions are permitted to be emptying (the sender of
// the simulated transaction is allowed to decrease its balance below the
// reserve threshold).
TEST_F(EthCallFixture, eth_call_reserve_balance_emptying)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    static constexpr auto sender =
        0x0000000000000000000000000000000011111111_address;

    static constexpr auto recipient =
        0x0000000000000000000000000000000044444444_address;

    BlockHeader const header{.number = 256};

    commit_sequential(
        tdb,
        StateDeltas({
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 12_ether,
                          .code_hash = NULL_HASH,
                          .nonce = 0}}}},
            {recipient,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0, .code_hash = NULL_HASH, .nonce = 0}}}},
        }),
        Code{},
        header);

    Transaction const tx{
        .gas_limit = 200000u,
        .value = 5_ether,
        .to = recipient,
    };

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(sender)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        NOOP_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    EXPECT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));

    monad_executor_destroy(executor);
    monad_state_override_destroy(state_override);
}

// Check reserve-balance failure in eth_call returns explicit violation status.
TEST_F(EthCallFixture, eth_call_reserve_balance_assertion)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    static constexpr auto sender =
        0x0000000000000000000000000000000011111111_address;

    static constexpr auto contract =
        0x0000000000000000000000000000000022222222_address;

    static constexpr auto recipient =
        0x0000000000000000000000000000000044444444_address;

    // No-op delegation target
    auto const contract_code = 0x00_bytes;
    auto const contract_code_hash = to_bytes(keccak256(contract_code));
    auto const contract_icode = monad::vm::make_shared_intercode(contract_code);

    // Delegate to contract
    auto const delegated_eoa_code =
        0xef01000000000000000000000000000000000022222222_bytes;
    auto const delegated_eoa_code_hash =
        to_bytes(keccak256(delegated_eoa_code));
    auto const delegated_eoa_icode =
        monad::vm::make_shared_intercode(delegated_eoa_code);

    EXPECT_TRUE(vm::evm::is_delegated(delegated_eoa_code));

    BlockHeader const header{
        .number = 256,
        .base_fee_per_gas = 100'000'000'000,
    };

    commit_sequential(
        tdb,
        StateDeltas({
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 12_ether,
                          .code_hash = delegated_eoa_code_hash,
                          .nonce = 0}}}},
            {contract,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = contract_code_hash,
                          .nonce = 0}}}},
            {recipient,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0, .code_hash = NULL_HASH, .nonce = 0}}}},
        }),
        Code{
            {delegated_eoa_code_hash, delegated_eoa_icode},
            {contract_code_hash, contract_icode},
        },
        header);

    Transaction const tx{
        .max_fee_per_gas = 100'000'000'000'001,
        .gas_limit = 100'000u,
        .to = recipient,
    };

    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(sender)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        (void *)&ctx,
        NOOP_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    f.get();

    EXPECT_EQ(
        ctx.result->status_code,
        std::to_underlying(CallStatus::ReserveBalanceViolation));
    EXPECT_EQ(ctx.result->message, nullptr);

    monad_executor_destroy(executor);
    monad_state_override_destroy(state_override);
}

// Similar to `trace_transaction_with_prestate`, but with base fee per gas set,
// which means the beneficiary is given the tx rewards.
TEST_F(EthCallFixture, trace_transaction_with_rewards_prestate)
{
    static constexpr Address ADDR_A =
        0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_address;

    static constexpr Address BENEFICIARY =
        0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb_address;

    {
        // Initial state.
        StateDeltas deltas{
            {ADDR_A,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = uint256_t{uint64_t{0x01}}, .nonce = 1}}}},
            {BENEFICIARY,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = uint256_t{uint64_t{0x0}}, .nonce = 1}}}},
        };

        commit_sequential(
            tdb, StateDeltas(std::move(deltas)), {}, BlockHeader{.number = 0});
    }

    // Advance to block 256
    for (uint64_t i = 1; i < 255; ++i) {
        commit_sequential(tdb, StateDeltas({}), {}, BlockHeader{.number = i});
    }

    // Setup block 256 transactions. Before committing them, we setup the
    // transaction senders and put them in block 255.
    auto const next_sig = [&]() -> SignatureAndChain {
        static uint64_t r = 1;
        MonadDevnet const devnet;
        return SignatureAndChain{{r++, 1, 1}, devnet.get_chain_id()};
    };

    auto const make_tx = [&]() -> Transaction {
        static uint64_t next_tx_nonce = 1;

        Transaction tx;
        tx.gas_limit = 200000u;
        tx.nonce = next_tx_nonce++;
        tx.to = ADDR_A;
        tx.sc = next_sig();
        tx.value = uint256_t{uint64_t{0xABBA}};
        tx.max_fee_per_gas = 10;
        return tx;
    };
    std::vector<Transaction> const transactions = {make_tx(), make_tx()};

    std::vector<Address> senders{};
    StateDeltas senders_state{};
    for (auto const &transaction : transactions) {
        auto const sender = recover_sender(transaction);
        ASSERT_TRUE(sender.has_value());
        senders.push_back(*sender);
        senders_state.emplace(
            *sender,
            StateDelta{
                .account = {
                    std::nullopt,
                    Account{
                        .balance = std::numeric_limits<uint256_t>::max(),
                        .nonce = transaction.nonce}}});
    }
    commit_sequential(
        tdb,
        StateDeltas(std::move(senders_state)),
        {},
        BlockHeader{.number = 255});

    // Now commit block 256.
    BlockHeader const header{
        .number = 256, .beneficiary = BENEFICIARY, .base_fee_per_gas = 1};
    std::vector<Receipt> const receipts = {
        Receipt{.status = 1, .gas_used = 20000u},
        Receipt{.status = 1, .gas_used = 20000u}};

    std::vector<std::vector<CallFrame>> const call_frames = {{}, {}};

    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);
    auto const rlp_parent_id = to_vec(rlp::encode_bytes32(bytes32_t{255}));
    auto const rlp_grandparent_id = to_vec(rlp::encode_bytes32(bytes32_t{254}));

    commit_sequential(
        tdb,
        StateDeltas({}),
        {},
        header,
        receipts,
        call_frames,
        senders,
        transactions);

    auto *executor = create_executor(dbname.string());

    struct callback_context prestate_ctx_1;
    struct callback_context prestate_ctx_2;
    struct callback_context statediff_ctx_1;
    struct callback_context statediff_ctx_2;

    // PreState trace
    {
        boost::fibers::future<void> f_1 = prestate_ctx_1.promise.get_future();
        monad_executor_run_transactions(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_header),
            256,
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_parent_id),
            to_byte_view(rlp_grandparent_id),
            0,
            complete_callback,
            (void *)&prestate_ctx_1,
            PRESTATE_TRACER,
            prestate_tracer_config);
        f_1.get();

        ASSERT_TRUE(
            prestate_ctx_1.result->status_code ==
            std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_pre_state_trace_1(
            prestate_ctx_1.result->encoded_trace,
            prestate_ctx_1.result->encoded_trace +
                prestate_ctx_1.result->encoded_trace_len);

        auto const *const expected_1 = R"({
            "0x927ca6d0574809a7e9de2fbbb1a94ecb299a135c": {
                "balance": "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
                "nonce": 1
            },
            "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                "balance": "0x1",
                "nonce": 1
            },
            "0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb": {
                "balance": "0x0",
                "nonce": 1
            }
        })";

        EXPECT_EQ(
            nlohmann::json::parse(expected_1),
            nlohmann::json::from_cbor(encoded_pre_state_trace_1));

        boost::fibers::future<void> f_2 = prestate_ctx_2.promise.get_future();
        monad_executor_run_transactions(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_header),
            256,
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_parent_id),
            to_byte_view(rlp_grandparent_id),
            1,
            complete_callback,
            (void *)&prestate_ctx_2,
            PRESTATE_TRACER,
            prestate_tracer_config);
        f_2.get();

        ASSERT_TRUE(
            prestate_ctx_2.result->status_code ==
            std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_pre_state_trace_2(
            prestate_ctx_2.result->encoded_trace,
            prestate_ctx_2.result->encoded_trace +
                prestate_ctx_2.result->encoded_trace_len);

        auto const *const expected_2 = R"({
            "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                "balance": "0xabbb",
                "nonce": 1
            },
            "0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb": {
                "balance": "0x1b7740",
                "nonce": 1
            },
            "0xea4f2322426da1c68b6b7b8cc244c4fa0f14b7d3": {
                "balance":
                "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
                "nonce": 2
            }
        })";
        EXPECT_EQ(
            nlohmann::json::parse(expected_2),
            nlohmann::json::from_cbor(encoded_pre_state_trace_2));
    }

    // StateDelta Trace
    {
        boost::fibers::future<void> f_1 = statediff_ctx_1.promise.get_future();
        monad_executor_run_transactions(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_header),
            256,
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_parent_id),
            to_byte_view(rlp_grandparent_id),
            0,
            complete_callback,
            (void *)&statediff_ctx_1,
            PRESTATE_TRACER,
            {.diff_mode = true});
        f_1.get();

        ASSERT_TRUE(
            statediff_ctx_1.result->status_code ==
            std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_state_diff_trace_1(
            statediff_ctx_1.result->encoded_trace,
            statediff_ctx_1.result->encoded_trace +
                statediff_ctx_1.result->encoded_trace_len);

        auto const *const expected_1 = R"({
            "post": {
                "0x927ca6d0574809a7e9de2fbbb1a94ecb299a135c": {
                    "balance":
                    "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0cfc5",
                    "nonce": 2
                },
                "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                    "balance": "0xabbb"
                },
                "0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb": {
                    "balance": "0x1b7740"
                }
            },
            "pre": {
                "0x927ca6d0574809a7e9de2fbbb1a94ecb299a135c": {
                    "balance":
                    "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
                    "nonce": 1
                },
                "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                    "balance": "0x1",
                    "nonce": 1
                },
                "0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb": {
                    "balance": "0x0",
                    "nonce": 1
                }
            }
        })";

        EXPECT_EQ(
            nlohmann::json::parse(expected_1),
            nlohmann::json::from_cbor(encoded_state_diff_trace_1));

        boost::fibers::future<void> f_2 = statediff_ctx_2.promise.get_future();
        monad_executor_run_transactions(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_header),
            256,
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_parent_id),
            to_byte_view(rlp_grandparent_id),
            1,
            complete_callback,
            (void *)&statediff_ctx_2,
            PRESTATE_TRACER,
            {.diff_mode = true});
        f_2.get();

        ASSERT_TRUE(
            statediff_ctx_2.result->status_code ==
            std::to_underlying(CallStatus::Success));

        std::vector<uint8_t> const encoded_state_diff_trace_2(
            statediff_ctx_2.result->encoded_trace,
            statediff_ctx_2.result->encoded_trace +
                statediff_ctx_2.result->encoded_trace_len);

        auto const *const expected_2 = R"({
            "post": {
                "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                    "balance": "0x15775"
                },
                "0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb": {
                    "balance": "0x36ee80"
                },
                "0xea4f2322426da1c68b6b7b8cc244c4fa0f14b7d3": {
                    "balance":
                    "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0cfc5",
                    "nonce": 3
                }
            },
            "pre": {
                "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa": {
                    "balance": "0xabbb",
                    "nonce": 1
                },
                "0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb": {
                    "balance": "0x1b7740",
                    "nonce": 1
                },
                "0xea4f2322426da1c68b6b7b8cc244c4fa0f14b7d3": {
                    "balance":
                    "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
                    "nonce": 2
                }
            }
        })";

        EXPECT_EQ(
            nlohmann::json::parse(expected_2),
            nlohmann::json::from_cbor(encoded_state_diff_trace_2));
    }

    monad_executor_destroy(executor);
}

TEST(BlockOverride, create_destroy)
{
    auto *bo = monad_block_override_create();
    ASSERT_NE(bo, nullptr);
    monad_block_override_destroy(bo);
}

TEST(BlockOverride, set_all_fields)
{
    auto *bo = monad_block_override_create();

    set_block_override_number(bo, 42);
    set_block_override_time(bo, 1700000000);
    set_block_override_gas_limit(bo, 30'000'000);

    uint8_t addr_bytes[20] = {};
    addr_bytes[19] = 0xAB;
    set_block_override_fee_recipient(bo, addr_bytes, sizeof(addr_bytes));

    uint8_t randao_bytes[32] = {};
    randao_bytes[0] = 0xFF;
    randao_bytes[31] = 0x01;
    set_block_override_prev_randao(bo, randao_bytes, sizeof(randao_bytes));

    uint8_t fee_bytes[32] = {};
    fee_bytes[31] = 9;
    set_block_override_base_fee_per_gas(bo, fee_bytes, sizeof(fee_bytes));

    add_block_override_withdrawal(bo, 1, 2, 3, addr_bytes, sizeof(addr_bytes));
    addr_bytes[19] = 0xCD;
    add_block_override_withdrawal(bo, 4, 5, 6, addr_bytes, sizeof(addr_bytes));

    EXPECT_EQ(bo->number, 42u);
    EXPECT_EQ(bo->time, 1700000000u);
    EXPECT_EQ(bo->gas_limit, 30'000'000u);

    ASSERT_TRUE(bo->fee_recipient.has_value());
    EXPECT_EQ(
        *bo->fee_recipient, 0x00000000000000000000000000000000000000ab_address);

    ASSERT_TRUE(bo->prev_randao.has_value());
    EXPECT_EQ(
        *bo->prev_randao,
        0xff00000000000000000000000000000000000000000000000000000000000001_bytes32);

    ASSERT_TRUE(bo->base_fee_per_gas.has_value());
    EXPECT_EQ(*bo->base_fee_per_gas, uint256_t{9});

    ASSERT_TRUE(bo->withdrawals.has_value());
    EXPECT_EQ(bo->withdrawals->size(), 2u);
    EXPECT_EQ(bo->withdrawals->at(0).index, 1u);
    EXPECT_EQ(bo->withdrawals->at(0).validator_index, 2u);
    EXPECT_EQ(bo->withdrawals->at(0).amount, 3u);
    EXPECT_EQ(
        bo->withdrawals->at(0).recipient,
        0x00000000000000000000000000000000000000ab_address);
    EXPECT_EQ(bo->withdrawals->at(1).index, 4u);
    EXPECT_EQ(bo->withdrawals->at(1).validator_index, 5u);
    EXPECT_EQ(bo->withdrawals->at(1).amount, 6u);
    EXPECT_EQ(
        bo->withdrawals->at(1).recipient,
        0x00000000000000000000000000000000000000cd_address);

    monad_block_override_destroy(bo);
}

TEST(BlockOverride, partial_fields)
{
    auto *bo = monad_block_override_create();

    set_block_override_number(bo, 100);

    uint8_t fee_bytes[32] = {};
    fee_bytes[31] = 7;
    set_block_override_base_fee_per_gas(bo, fee_bytes, sizeof(fee_bytes));

    EXPECT_EQ(bo->number, 100u);
    EXPECT_EQ(bo->base_fee_per_gas, uint256_t{7});

    EXPECT_EQ(bo->time, std::nullopt);
    EXPECT_EQ(bo->gas_limit, std::nullopt);
    EXPECT_EQ(bo->fee_recipient, std::nullopt);
    EXPECT_EQ(bo->prev_randao, std::nullopt);
    EXPECT_EQ(bo->withdrawals, std::nullopt);

    monad_block_override_destroy(bo);
}

TEST(BlockOverride, uint256_big_endian)
{
    auto *bo = monad_block_override_create();

    // base_fee = 0x09 in big-endian 32-byte representation
    uint8_t base_fee[32] = {};
    base_fee[31] = 0x09;
    set_block_override_base_fee_per_gas(bo, base_fee, sizeof(base_fee));
    ASSERT_TRUE(bo->base_fee_per_gas.has_value());
    EXPECT_EQ(*bo->base_fee_per_gas, uint256_t{9});

    monad_block_override_destroy(bo);
}

TEST(BlockOverride, address_20_bytes)
{
    auto *bo = monad_block_override_create();

    uint8_t addr[20];
    for (int i = 0; i < 20; ++i) {
        addr[i] = static_cast<uint8_t>(i + 1);
    }
    set_block_override_fee_recipient(bo, addr, sizeof(addr));

    ASSERT_TRUE(bo->fee_recipient.has_value());
    EXPECT_EQ(
        *bo->fee_recipient, 0x0102030405060708090a0b0c0d0e0f1011121314_address);

    monad_block_override_destroy(bo);
}

TEST(BlockOverride, prev_randao_32_bytes)
{
    auto *bo = monad_block_override_create();

    uint8_t randao[32];
    for (int i = 0; i < 32; ++i) {
        randao[i] = static_cast<uint8_t>(0xFF - i);
    }
    set_block_override_prev_randao(bo, randao, sizeof(randao));

    ASSERT_TRUE(bo->prev_randao.has_value());
    EXPECT_EQ(
        *bo->prev_randao,
        0xfffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0_bytes32);

    monad_block_override_destroy(bo);
}

TEST(StateOverrideVec, create_destroy)
{
    auto *vec = monad_state_override_vec_create(2);
    ASSERT_NE(vec, nullptr);
    EXPECT_EQ(vec->size, 2u);
    ASSERT_NE(vec->overrides, nullptr);
    monad_state_override_vec_destroy(vec);
}

TEST(StateOverrideVec, set_fields_at_index)
{
    auto *vec = monad_state_override_vec_create(2);

    Address addr{};
    addr.bytes[19] = 0xAB;

    uint8_t balance_bytes[32] = {};
    balance_bytes[31] = 7;

    uint8_t const code_bytes[] = {0x60, 0x00, 0x55};

    bytes32_t state_key{};
    state_key.bytes[31] = 0x01;
    bytes32_t state_value{};
    state_value.bytes[31] = 0x02;

    bytes32_t state_diff_key{};
    state_diff_key.bytes[31] = 0x03;
    bytes32_t state_diff_value{};
    state_diff_value.bytes[31] = 0x04;

    add_override_address_at(vec, 1, addr.bytes, sizeof(addr.bytes));
    set_override_balance_at(
        vec,
        1,
        addr.bytes,
        sizeof(addr.bytes),
        balance_bytes,
        sizeof(balance_bytes));
    set_override_nonce_at(vec, 1, addr.bytes, sizeof(addr.bytes), 42);
    set_override_code_at(
        vec, 1, addr.bytes, sizeof(addr.bytes), code_bytes, sizeof(code_bytes));
    set_override_state_at(
        vec,
        1,
        addr.bytes,
        sizeof(addr.bytes),
        state_key.bytes,
        sizeof(state_key.bytes),
        state_value.bytes,
        sizeof(state_value.bytes));
    set_override_state_diff_at(
        vec,
        1,
        addr.bytes,
        sizeof(addr.bytes),
        state_diff_key.bytes,
        sizeof(state_diff_key.bytes),
        state_diff_value.bytes,
        sizeof(state_diff_value.bytes));

    EXPECT_TRUE(vec->overrides[0].override_sets.empty());

    auto const set_it = vec->overrides[1].override_sets.find(addr);
    ASSERT_NE(set_it, vec->overrides[1].override_sets.end());
    auto const &obj = set_it->second;

    ASSERT_TRUE(obj.balance.has_value());
    EXPECT_EQ(*obj.balance, uint256_t{7});

    ASSERT_TRUE(obj.nonce.has_value());
    EXPECT_EQ(*obj.nonce, 42u);

    ASSERT_TRUE(obj.code.has_value());
    byte_string const expected_code{
        code_bytes, code_bytes + sizeof(code_bytes)};
    EXPECT_EQ(*obj.code, expected_code);

    auto const state_it = obj.state.value().find(state_key);
    ASSERT_NE(state_it, obj.state.value().end());
    EXPECT_EQ(state_it->second, state_value);

    auto const state_diff_it = obj.state_diff.find(state_diff_key);
    ASSERT_NE(state_diff_it, obj.state_diff.end());
    EXPECT_EQ(state_diff_it->second, state_diff_value);

    monad_state_override_vec_destroy(vec);
}

TEST(BlockOverrideVec, create_destroy)
{
    auto *vec = monad_block_override_vec_create(2);
    ASSERT_NE(vec, nullptr);
    EXPECT_EQ(vec->size, 2u);
    ASSERT_NE(vec->overrides, nullptr);
    monad_block_override_vec_destroy(vec);
}

TEST(BlockOverrideVec, set_fields_at_index)
{
    auto *vec = monad_block_override_vec_create(2);

    uint8_t addr_bytes[20] = {};
    addr_bytes[19] = 0xAB;

    uint8_t randao_bytes[32] = {};
    randao_bytes[0] = 0xFF;
    randao_bytes[31] = 0x01;

    uint8_t fee_bytes[32] = {};
    fee_bytes[31] = 9;

    set_block_override_number_at(vec, 1, 42);
    set_block_override_time_at(vec, 1, 1700000000);
    set_block_override_gas_limit_at(vec, 1, 30'000'000);
    set_block_override_fee_recipient_at(vec, 1, addr_bytes, sizeof(addr_bytes));
    set_block_override_prev_randao_at(
        vec, 1, randao_bytes, sizeof(randao_bytes));
    set_block_override_base_fee_per_gas_at(
        vec, 1, fee_bytes, sizeof(fee_bytes));
    add_block_override_withdrawal_at(
        vec, 1, 1, 2, 3, addr_bytes, sizeof(addr_bytes));
    addr_bytes[19] = 0xCD;
    add_block_override_withdrawal_at(
        vec, 1, 4, 5, 6, addr_bytes, sizeof(addr_bytes));

    auto const &empty = vec->overrides[0];
    EXPECT_EQ(empty.number, std::nullopt);
    EXPECT_EQ(empty.time, std::nullopt);
    EXPECT_EQ(empty.gas_limit, std::nullopt);
    EXPECT_EQ(empty.fee_recipient, std::nullopt);
    EXPECT_EQ(empty.prev_randao, std::nullopt);
    EXPECT_EQ(empty.base_fee_per_gas, std::nullopt);
    EXPECT_EQ(empty.withdrawals, std::nullopt);

    auto const &bo = vec->overrides[1];
    EXPECT_EQ(bo.number, 42u);
    EXPECT_EQ(bo.time, 1700000000u);
    EXPECT_EQ(bo.gas_limit, 30'000'000u);

    ASSERT_TRUE(bo.fee_recipient.has_value());
    EXPECT_EQ(
        *bo.fee_recipient, 0x00000000000000000000000000000000000000ab_address);

    ASSERT_TRUE(bo.prev_randao.has_value());
    EXPECT_EQ(
        *bo.prev_randao,
        0xff00000000000000000000000000000000000000000000000000000000000001_bytes32);

    ASSERT_TRUE(bo.base_fee_per_gas.has_value());
    EXPECT_EQ(*bo.base_fee_per_gas, uint256_t{9});

    ASSERT_TRUE(bo.withdrawals.has_value());
    ASSERT_EQ(bo.withdrawals->size(), 2u);
    EXPECT_EQ(bo.withdrawals->at(0).index, 1u);
    EXPECT_EQ(bo.withdrawals->at(0).validator_index, 2u);
    EXPECT_EQ(bo.withdrawals->at(0).amount, 3u);
    EXPECT_EQ(
        bo.withdrawals->at(0).recipient,
        0x00000000000000000000000000000000000000ab_address);
    EXPECT_EQ(bo.withdrawals->at(1).index, 4u);
    EXPECT_EQ(bo.withdrawals->at(1).validator_index, 5u);
    EXPECT_EQ(bo.withdrawals->at(1).amount, 6u);
    EXPECT_EQ(
        bo.withdrawals->at(1).recipient,
        0x00000000000000000000000000000000000000cd_address);

    monad_block_override_vec_destroy(vec);
}

TEST_F(EthCallFixture, eth_simulate_v1_simple_transfer)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;

    commit_sequential(
        tdb,
        StateDeltas{
            {{sender,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = uint256_t{1'000'000}, .nonce = 0}}}},
             {recipient,
              StateDelta{
                  .account =
                      {std::nullopt, Account{.balance = 0, .nonce = 0}}}}}},
        {},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    auto *const state_override = monad_state_override_vec_create(1);
    auto *const block_override = monad_block_override_vec_create(1);

    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));

    // A simple transfer
    Transaction const tx{
        .gas_limit = 200'000'000,
        .value = uint256_t{1'000},
        .to = recipient,
    };
    auto const encoded_tx = rlp::encode_transaction(tx);
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_string2(byte_string_view(encoded_tx)))));

    // Header for the base block (block 1).
    BlockHeader const header{
        .number = 1,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        1, // block_number
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        state_override,
        block_override,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 1);
    ASSERT_EQ(output[0]["calls"].size(), 1);
    EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");
    EXPECT_EQ(
        output[0]["calls"][0]["gasUsed"], std::format("0x{:x}", 200'000'000));
    EXPECT_EQ(output[0]["gasUsed"], std::format("0x{:x}", 200'000'000));

    // Simulation should not affect the actual state, so the sender's balance
    // should remain unchanged.
    auto sender_account = tdb.read_account(sender);
    ASSERT_TRUE(sender_account.has_value());
    EXPECT_EQ(sender_account->balance, uint256_t{1'000'000});

    monad_block_override_vec_destroy(block_override);
    monad_state_override_vec_destroy(state_override);
    monad_executor_destroy(executor);
}

// The same setup as `eth_simulate_v1_simple_transfer`, but this records
// execution events to an ephemeral event ring. traceTransfers is on, and
// its 0xeeee log stays out of the ring.
TEST_F(EthCallFixture, eth_simulate_v1_simple_transfer_exec_events)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;
    static constexpr uint64_t gas_limit = 200'000'000;
    static constexpr uint256_t transfer_value = 1000;
    static constexpr uint256_t initial_balance = 1'000'000;

    commit_sequential(
        tdb,
        StateDeltas{
            {{sender,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = initial_balance, .nonce = 0}}}},
             {recipient,
              StateDelta{
                  .account =
                      {std::nullopt, Account{.balance = 0, .nonce = 0}}}}}},
        {},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    auto *const state_override = monad_state_override_vec_create(1);
    auto *const block_override = monad_block_override_vec_create(1);

    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));

    // A simple transfer
    Transaction const tx{
        .gas_limit = gas_limit,
        .value = transfer_value,
        .to = recipient,
    };
    auto const encoded_tx = rlp::encode_transaction(tx);
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_string2(byte_string_view(encoded_tx)))));

    // Header for the base block (block 1).
    BlockHeader const header{
        .number = 1,
        .gas_limit = gas_limit,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    int event_ring_fd;
    monad_event_ring event_ring;
    monad_event_ring_simple_config const event_ring_cfg = {
        .descriptors_shift = 20,
        .payload_buf_shift = 28,
        .context_large_pages = 0,
        .content_type = MONAD_EVENT_CONTENT_TYPE_EXEC,
        .schema_hash = g_monad_exec_event_schema_hash,
    };

    int rc = monad_event_ring_create_ephemeral(
        &event_ring_cfg,
        "eth_simulate_v1_test_ring",
        0,
        MAP_NORESERVE,
        &event_ring_fd,
        &event_ring);
    ASSERT_EQ(rc, 0);

    auto config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    config.emit_native_transfer_logs = true;
    config.event_record_opts = {
        .exec_event_ring = &event_ring,
        .emit_mock_consensus_events = true,
    };
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        1, // block_number
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        state_override,
        block_override,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    // Check that the events are as expected
    monad_event_descriptor event{};
    monad_event_iterator event_iter;
    monad_event_iter_result iter_result;
    unsigned event_count = 0;
    unsigned txn_count = 0;
    unsigned call_frame_count = 0;
    rc = monad_event_ring_init_iterator(&event_ring, &event_iter);
    ASSERT_EQ(rc, 0);
    monad_event_iterator_set_seqno(&event_iter, 1);

ReadNextEvent:
    iter_result = monad_event_iterator_try_next(&event_iter, &event);
    ASSERT_EQ(iter_result, MONAD_EVENT_SUCCESS);
    void const *const event_payload =
        monad_event_ring_payload_peek(&event_ring, &event);
    ASSERT_NE(event_payload, nullptr);
    ++event_count;

    // To avoid making the test too brittle, we don't want to assume too much
    // about the exact execution event schema. Consequently, we don't specify
    // exactly how many events the simulation should generate. However, we
    // specify an upper limit so we can die in case the iteration isn't
    // terminating in the way we expect.
    ASSERT_LT(event_count, 128);

    // We don't want to check every field here, because we're _not_ trying
    // to check the correctness of the execution events recording in general,
    // only that simulation infrastructure records the events related to the
    // simulation.
    switch (event.event_type) {
    case MONAD_EXEC_BLOCK_START: {
        monad_exec_block_start const *const block_start =
            static_cast<monad_exec_block_start const *>(event_payload);
        ASSERT_EQ(block_start->eth_block_input.txn_count, 1);
        ASSERT_EQ(block_start->eth_block_input.gas_limit, gas_limit);
    }
        goto ReadNextEvent;

    case MONAD_EXEC_TXN_HEADER_START: {
        monad_exec_txn_header_start const *const txn_header =
            static_cast<monad_exec_txn_header_start const *>(event_payload);

        // There should be only one transaction; in the future if blocks
        // contain injected system transactions this check would need to
        // be more sophisticated.
        ASSERT_EQ(++txn_count, 1);

        ASSERT_EQ(Address{txn_header->sender}, sender);
        ASSERT_EQ(Address{txn_header->txn_header.to}, recipient);
        ASSERT_EQ(txn_header->txn_header.value, transfer_value);
    }
        goto ReadNextEvent;

    case MONAD_EXEC_TXN_EVM_OUTPUT: {
        monad_exec_txn_evm_output const *const txn_output =
            static_cast<monad_exec_txn_evm_output const *>(event_payload);
        ASSERT_TRUE(txn_output->receipt.status);
        ASSERT_EQ(txn_output->receipt.gas_used, gas_limit);
        // EIP-7708 emits a native transfer log, but it is not enabled yet; when
        // the assertion below fails, replace it with the commented one
        // ASSERT_EQ(txn_output->receipt.log_count, 1);
        ASSERT_EQ(txn_output->receipt.log_count, 0);
    }
        goto ReadNextEvent;

    case MONAD_EXEC_TXN_LOG: {
        // Checks the contents of the EIP-7708 native transfer log, which is an
        // ERC-20 `Transfer` event; the hash below is the keccak digest of
        // `Transfer(address,address,uint256)`
        static bytes32_t const erc20_transfer_hash =
            0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef_bytes32;
        monad_exec_txn_log const *const txn_log =
            static_cast<monad_exec_txn_log const *>(event_payload);
        ASSERT_EQ(txn_log->index, 0);
        ASSERT_EQ(Address{txn_log->address}, ETH_SYSTEM_ADDRESS);
        ASSERT_EQ(txn_log->topic_count, 3);
        ASSERT_EQ(txn_log->data_length, sizeof(bytes32_t));
        std::span const log_topics{
            reinterpret_cast<bytes32_t const *>(txn_log + 1),
            txn_log->topic_count};
        ASSERT_EQ(log_topics[0], erc20_transfer_hash);
        ASSERT_EQ(log_topics[1], abi_encode_address(sender));
        ASSERT_EQ(log_topics[2], abi_encode_address(recipient));
        bytes32_t const log_data = *(log_topics.data() + log_topics.size());
        ASSERT_EQ(log_data, abi_encode_uint(u256_be{transfer_value}));
    }
        goto ReadNextEvent;

    case MONAD_EXEC_TXN_CALL_FRAME: {
        monad_exec_txn_call_frame const *const call_frame =
            static_cast<monad_exec_txn_call_frame const *>(event_payload);

        // There should be only one call frame
        ASSERT_EQ(++call_frame_count, 1);

        ASSERT_EQ(Address{call_frame->caller}, sender);
        ASSERT_EQ(Address{call_frame->call_target}, recipient);
        ASSERT_EQ(call_frame->value, transfer_value);
        ASSERT_EQ(call_frame->gas, gas_limit);
        ASSERT_EQ(call_frame->gas_used, gas_limit);
        ASSERT_EQ(call_frame->evmc_status, 0);
        ASSERT_EQ(call_frame->depth, 0);
    }
        goto ReadNextEvent;

    case MONAD_EXEC_ACCOUNT_ACCESS: {
        monad_exec_account_access const *const acct_access =
            static_cast<monad_exec_account_access const *>(event_payload);
        if (Address{acct_access->address} == sender) {
            ASSERT_TRUE(acct_access->is_balance_modified);
            ASSERT_TRUE(acct_access->is_nonce_modified);
            ASSERT_EQ(acct_access->prestate.nonce, 0);
            ASSERT_EQ(acct_access->prestate.balance, initial_balance);
            ASSERT_EQ(acct_access->modified_nonce, 1);
            ASSERT_EQ(
                acct_access->modified_balance,
                initial_balance - transfer_value);
        }
        if (Address{acct_access->address} == recipient) {
            ASSERT_TRUE(acct_access->is_balance_modified);
            ASSERT_FALSE(acct_access->is_nonce_modified);
            ASSERT_EQ(acct_access->prestate.balance, uint256_t{0});
            ASSERT_EQ(acct_access->modified_balance, transfer_value);
        }
    }
        goto ReadNextEvent;

    case MONAD_EXEC_BLOCK_FINALIZED:
        // Seeing the mock finalization consensus event is the only way we can
        // exit successfully; all other paths jump back to ReadNextEvent.
        break;

    default:
        goto ReadNextEvent;
    }

    close(event_ring_fd);
    monad_event_ring_unmap(&event_ring);
    monad_block_override_vec_destroy(block_override);
    monad_state_override_vec_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_slot_number)
{
    if constexpr (!DevnetTraits::eip_7843_active()) {
        GTEST_SKIP() << "devnet revision lacks EIP-7843";
    }
    using namespace monad::vm::utils;

    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address contract_address =
        0x00000000000000000000000000000000aaaaaaaa_address;

    auto eb = evm_as::amsterdam();
    eb.slotnum().push0().mstore().return_(0, 32);
    std::vector<uint8_t> compiled{};
    ASSERT_TRUE(evm_as::validate(eb));
    evm_as::compile(eb, compiled);

    byte_string const contract_code{compiled.data(), compiled.size()};
    auto const contract_code_hash = to_bytes(keccak256(contract_code));
    auto const contract_icode = vm::make_shared_intercode(contract_code);

    commit_sequential(
        tdb,
        StateDeltas{
            {{sender,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = uint256_t{1'000'000}, .nonce = 0}}}},
             {contract_address,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0, .code_hash = contract_code_hash}}}}}},
        Code{{contract_code_hash, contract_icode}},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    auto *const state_override = monad_state_override_vec_create(1);
    auto *const block_override = monad_block_override_vec_create(1);

    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));

    Transaction const tx{
        .gas_limit = 200'000'000,
        .to = contract_address,
    };
    auto const encoded_tx = rlp::encode_transaction(tx);
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_string2(byte_string_view(encoded_tx)))));

    uint64_t const round = 4321;
    BlockHeader header = slotnum_header(1, round);
    header.gas_limit = 200'000'000;

    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        1, // block_number
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        state_override,
        block_override,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 1);
    ASSERT_EQ(output[0]["calls"].size(), 1);
    EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");

    // The simulated block is the next block, so it reports the base round
    // advanced by one -- not 0, and not the base round itself, which no real
    // child block could carry: consensus assigns one round per block, so rounds
    // strictly increase.
    EXPECT_EQ(
        output[0]["calls"][0]["returnData"],
        std::format("0x{:064x}", round + 1));

    monad_block_override_vec_destroy(block_override);
    monad_state_override_vec_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_slot_number_across_amsterdam)
{
    if constexpr (!DevnetTraits::eip_7843_active()) {
        GTEST_SKIP() << "devnet revision lacks EIP-7843";
    }
    using namespace monad::vm::utils;

    static constexpr uint64_t fork_timestamp = 100;
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address contract_address =
        0x00000000000000000000000000000000aaaaaaaa_address;

    auto eb = evm_as::amsterdam();
    eb.slotnum().push0().mstore().return_(0, 32);
    std::vector<uint8_t> compiled{};
    ASSERT_TRUE(evm_as::validate(eb));
    evm_as::compile(eb, compiled);

    byte_string const contract_code{compiled.data(), compiled.size()};
    auto const contract_code_hash = to_bytes(keccak256(contract_code));
    auto const contract_icode = vm::make_shared_intercode(contract_code);

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {contract_address,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0, .code_hash = contract_code_hash}}}}},
        Code{{contract_code_hash, contract_icode}},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    Transaction const tx{
        .gas_limit = 1'000'000,
        .to = contract_address,
    };

    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_sender),
        rlp::encode_list2(enc_sender),
        rlp::encode_list2(enc_sender)));

    auto const enc_tx = rlp::encode_string2(rlp::encode_transaction(tx));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_tx),
        rlp::encode_list2(enc_tx),
        rlp::encode_list2(enc_tx)));

    // Base block is pre-Amsterdam and has no slot number.
    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
        .timestamp = fork_timestamp - 2};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto const simulate = [&]() -> int {
        if (::setenv(
                "MONAD_DEVNET_FORK_TS",
                std::to_string(fork_timestamp).c_str(),
                1) != 0) {
            return 1;
        }
        MonadDevnet const devnet;
        if (devnet.get_monad_revision(fork_timestamp - 1) !=
                MONAD_LATEST_STABLE_REVISION ||
            devnet.get_monad_revision(fork_timestamp) != MONAD_NEXT) {
            return 2;
        }

        auto *executor = create_executor(dbname.string());
        auto *const so = monad_state_override_vec_create(3);
        auto *const bo = monad_block_override_vec_create(3);
        set_block_override_number_at(bo, 1, 259);

        struct callback_context ctx;
        boost::fibers::future<void> f = ctx.promise.get_future();

        auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            255,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            so,
            bo,
            complete_callback,
            (void *)&ctx);
        f.get();

        int const code = [&] {
            if (ctx.result->status_code !=
                    std::to_underlying(CallStatus::Success) ||
                ctx.result->encoded_trace_len == 0) {
                return 3;
            }
            nlohmann::json const output = nlohmann::json::from_cbor(
                ctx.result->encoded_trace,
                ctx.result->encoded_trace + ctx.result->encoded_trace_len);

            // Blocks 256, 257 (synthetic), 258 (synthetic), 259, 260.
            if (output.size() != 5 ||
                output[1]["timestamp"] !=
                    std::format("0x{:x}", fork_timestamp)) {
                return 4;
            }
            // Pre-Amsterdam: SLOTNUM is an invalid opcode.
            if (output[0]["calls"].size() != 1 ||
                output[0]["calls"][0]["status"] != "0x0") {
                return 5;
            }
            // Synthetic blocks 257 and 258 took slot numbers 0 and 1.
            if (output[3]["calls"].size() != 1 ||
                output[3]["calls"][0]["status"] != "0x1" ||
                output[3]["calls"][0]["returnData"] !=
                    std::format("0x{:064x}", 2)) {
                return 6;
            }
            if (output[4]["calls"].size() != 1 ||
                output[4]["calls"][0]["status"] != "0x1" ||
                output[4]["calls"][0]["returnData"] !=
                    std::format("0x{:064x}", 3)) {
                return 7;
            }
            return 0;
        }();

        monad_block_override_vec_destroy(bo);
        monad_state_override_vec_destroy(so);
        monad_executor_destroy(executor);
        return code;
    };

    GTEST_FLAG_SET(death_test_style, "threadsafe");
    EXPECT_EXIT(
        ({
            int const code = simulate();
            std::filesystem::remove(dbname);
            ::_exit(code);
        }),
        ::testing::ExitedWithCode(0),
        "");
}

// Similar to `eth_simulate_v1_simple_transfer`, but we simulate more than one
// block with transfers.
TEST_F(EthCallFixture, eth_simulate_v1_simple_transfers_multiple_blocks)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {recipient,
             StateDelta{
                 .account =
                     {std::nullopt, Account{.balance = 0, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    auto *const state_overrides = monad_state_override_vec_create(2);
    auto *const block_overrides = monad_block_override_vec_create(2);

    auto const encoded_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(encoded_sender, encoded_sender),
        rlp::encode_list2(encoded_sender, encoded_sender, encoded_sender)));

    Transaction const tx0{
        .gas_limit = 200'000'000,
        .value = uint256_t{1'000},
        .to = recipient,
    };
    auto const encoded_tx0 = rlp::encode_string2(rlp::encode_transaction(tx0));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(encoded_tx0, encoded_tx0),
        rlp::encode_list2(encoded_tx0, encoded_tx0, encoded_tx0)));

    // Header for the base block (block 1).
    BlockHeader const header{
        .number = 1,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        1, // block_number
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        state_overrides,
        block_overrides,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 2);
    ASSERT_EQ(output[0]["calls"].size(), 2);
    for (size_t i = 0; i < output[0]["calls"].size(); ++i) {
        EXPECT_EQ(output[0]["calls"][i]["status"], "0x1");
        EXPECT_EQ(
            output[0]["calls"][i]["gasUsed"],
            std::format("0x{:x}", 200'000'000));
    }
    EXPECT_EQ(output[0]["gasUsed"], std::format("0x{:x}", 200'000'000 * 2));

    ASSERT_EQ(output[1]["calls"].size(), 3);
    for (size_t i = 0; i < output[1]["calls"].size(); ++i) {
        EXPECT_EQ(output[1]["calls"][i]["status"], "0x1");
        EXPECT_EQ(
            output[1]["calls"][i]["gasUsed"],
            std::format("0x{:x}", 200'000'000));
    }
    EXPECT_EQ(output[1]["gasUsed"], std::format("0x{:x}", 200'000'000 * 3));

    // Simulation should not affect the actual state, so the sender's balance
    // should remain unchanged.
    auto sender_account = tdb.read_account(sender);
    ASSERT_TRUE(sender_account.has_value());
    EXPECT_EQ(sender_account->balance, 100_ether);

    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_single_call_block_255)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    // One sender for one simulated block.
    Address const sender = 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266_address;
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));

    // One simple EIP-1559 transfer: send 1 ETH to 0xdeadbeef...
    Transaction const tx{
        .sc = {.chain_id = devnet_chain_id},
        .gas_limit = 200'000'000,
        .value = 1_ether,
        .to = 0xdeadbeef00000000000000000000000000000000_address,
        .type = TransactionType::eip1559,
    };
    auto const encoded_tx = rlp::encode_transaction(tx);
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_string2(byte_string_view(encoded_tx)))));

    // Header for the base block (block 255).
    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    // No state overrides, no block overrides (one empty entry per block).
    auto *const so_overrides = monad_state_override_vec_create(1);
    auto *const bo_overrides = monad_block_override_vec_create(1);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        255, // simulate on top of block 255
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so_overrides,
        bo_overrides,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));

    monad_block_override_vec_destroy(bo_overrides);
    monad_state_override_vec_destroy(so_overrides);

    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_empty_input)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    // Empty nested lists for senders and calls.
    auto const rlp_senders = to_vec(rlp::encode_list2(byte_string{}));
    auto const rlp_calls = to_vec(rlp::encode_list2(byte_string{}));

    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    // Empty overrides vectors.
    auto *const so_overrides = monad_state_override_vec_create(0);
    auto *const bo_overrides = monad_block_override_vec_create(0);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        255,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so_overrides,
        bo_overrides,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(
        ctx.result->status_code, std::to_underlying(CallStatus::InternalError));
    ASSERT_STREQ(ctx.result->message, "invalid input");

    monad_block_override_vec_destroy(bo_overrides);
    monad_state_override_vec_destroy(so_overrides);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_block_override_synthetic_gap)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    // One sender for one simulated block.
    Address const sender = 0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266_address;
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));

    // One simple EIP-1559 transfer: send 1 ETH to 0xdeadbeef...
    Transaction const tx{
        .sc = {.chain_id = devnet_chain_id},
        .gas_limit = 200'000'000,
        .value = 1_ether,
        .to = 0xdeadbeef00000000000000000000000000000000_address,
        .type = TransactionType::eip1559,
    };
    auto const encoded_tx = rlp::encode_transaction(tx);
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_string2(byte_string_view(encoded_tx)))));

    // Header for the base block (block 255).
    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    // One state override (empty) and one block override with number = 511,
    // causing synthetic blocks 256..510 to be inserted.
    auto *const so_overrides = monad_state_override_vec_create(1);
    auto *const bo_overrides = monad_block_override_vec_create(1);
    set_block_override_number_at(bo_overrides, 0, 511);
    set_block_override_gas_limit_at(bo_overrides, 0, 200'000'000);
    set_block_override_time_at(bo_overrides, 0, 512);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        255, // simulate on top of block 255
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so_overrides,
        bo_overrides,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 256);
    for (size_t i = 0; i < 255; i++) {
        EXPECT_EQ(output[i]["number"], std::format("0x{:x}", 256 + i));
        EXPECT_EQ(output[i]["timestamp"], std::format("0x{:x}", i + 1));
    }
    EXPECT_EQ(output[255]["number"], "0x1ff");
    EXPECT_EQ(output[255]["timestamp"], "0x200");

    monad_block_override_vec_destroy(bo_overrides);
    monad_state_override_vec_destroy(so_overrides);

    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_block_override_no_synthetic_gaps)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto const encode_rlp_list =
        [](std::vector<byte_string> const &items) -> byte_string {
        byte_string payload;
        for (auto const &item : items) {
            payload += item;
        }
        return rlp::encode_list2(payload);
    };

    auto *executor = create_executor(dbname.string());

    // One sender for one simulated block.
    Address const ping = 0xdeadbeef_address;
    Address const pong = 0xfeedface_address;

    std::vector<byte_string> encoded_senders{};
    encoded_senders.reserve(256);
    std::vector<byte_string> encoded_calls{};
    encoded_calls.reserve(256);
    auto *const bo_overrides = monad_block_override_vec_create(256);
    auto *const so_overrides = monad_state_override_vec_create(256);
    for (size_t i = 0; i < 256; i++) {
        bool const is_even = (i % 2 == 0);
        auto const encoded_tx = rlp::encode_transaction(Transaction{
            .sc = {.chain_id = devnet_chain_id},
            .gas_limit = 200'000'000,
            .value = uint256_t{1},
            .to = is_even ? ping : pong,
            .type = TransactionType::eip1559,
        });
        encoded_calls.push_back(rlp::encode_list2(
            rlp::encode_string2(byte_string_view(encoded_tx))));
        encoded_senders.push_back(rlp::encode_list2(rlp::encode_address(
            std::optional<Address>{is_even ? pong : ping})));
        set_block_override_number_at(bo_overrides, i, 256 + i);
        set_block_override_time_at(bo_overrides, i, 256 + i * 10);
    }

    auto const rlp_senders = to_vec(encode_rlp_list(encoded_senders));
    auto const rlp_calls = to_vec(encode_rlp_list(encoded_calls));

    // Header for the base block (block 255).
    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        255, // simulate on top of block 255
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so_overrides,
        bo_overrides,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success))
        << std::format(
               "trace length {}: {}",
               ctx.result->encoded_trace_len,
               ctx.result->message);
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 256);
    for (size_t i = 0; i < 256; i++) {
        EXPECT_EQ(output[i]["number"], std::format("0x{:x}", 256 + i));
        std::string const expected_timestamp =
            std::format("0x{:x}", 256 + i * 10);
        EXPECT_EQ(output[i]["timestamp"], expected_timestamp);
    }

    monad_block_override_vec_destroy(bo_overrides);
    monad_state_override_vec_destroy(so_overrides);

    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_timestamp_overflow)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    Address const sender = 0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266_address;
    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_sender), rlp::encode_list2(enc_sender)));

    Transaction const tx{
        .gas_limit = 200'000'000,
        .value = 1_ether,
        .to = 0xdeadbeef00000000000000000000000000000000_address,
        .type = TransactionType::eip1559,
    };
    auto const enc_tx = rlp::encode_string2(rlp::encode_transaction(tx));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_tx), rlp::encode_list2(enc_tx)));

    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *const so_overrides = monad_state_override_vec_create(2);
    auto *const bo_overrides = monad_block_override_vec_create(2);
    set_block_override_time_at(
        bo_overrides, 0, std::numeric_limits<uint64_t>::max());

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    config.validation = false;
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        255,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so_overrides,
        bo_overrides,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(
        ctx.result->status_code, std::to_underlying(CallStatus::InternalError));
    ASSERT_STREQ(
        ctx.result->message,
        "block timestamps must be monotonically increasing");

    monad_block_override_vec_destroy(bo_overrides);
    monad_state_override_vec_destroy(so_overrides);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_timestamp_overflow_synthetic_gap)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    Address const sender = 0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266_address;
    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_sender), rlp::encode_list2(enc_sender)));

    Transaction const tx{
        .gas_limit = 200'000'000,
        .value = 1_ether,
        .to = 0xdeadbeef00000000000000000000000000000000_address,
        .type = TransactionType::eip1559,
    };
    auto const enc_tx = rlp::encode_string2(rlp::encode_transaction(tx));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_tx), rlp::encode_list2(enc_tx)));

    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *const so_overrides = monad_state_override_vec_create(2);
    auto *const bo_overrides = monad_block_override_vec_create(2);
    set_block_override_time_at(
        bo_overrides, 0, std::numeric_limits<uint64_t>::max());
    // Blocks 257 and 258 are synthetic.
    set_block_override_number_at(bo_overrides, 1, 259);
    set_block_override_time_at(
        bo_overrides, 1, std::numeric_limits<uint64_t>::max());

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    config.validation = false;
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        255,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so_overrides,
        bo_overrides,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(
        ctx.result->status_code, std::to_underlying(CallStatus::InternalError));
    ASSERT_STREQ(
        ctx.result->message,
        "block timestamps must be monotonically increasing");

    monad_block_override_vec_destroy(bo_overrides);
    monad_state_override_vec_destroy(so_overrides);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_timestamp_max)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    Address const sender = 0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266_address;
    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_sender), rlp::encode_list2(enc_sender)));

    Transaction const tx{
        .sc = {.chain_id = devnet_chain_id},
        .gas_limit = 200'000'000,
        .value = 1_ether,
        .to = 0xdeadbeef00000000000000000000000000000000_address,
        .type = TransactionType::eip1559,
    };
    auto const enc_tx = rlp::encode_string2(rlp::encode_transaction(tx));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_tx), rlp::encode_list2(enc_tx)));

    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *const so_overrides = monad_state_override_vec_create(2);
    auto *const bo_overrides = monad_block_override_vec_create(2);
    set_block_override_time_at(
        bo_overrides, 0, std::numeric_limits<uint64_t>::max() - 1);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    config.validation = false;
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        255,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so_overrides,
        bo_overrides,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json const output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 2);
    EXPECT_EQ(output[0]["timestamp"], "0xfffffffffffffffe");
    EXPECT_EQ(output[1]["timestamp"], "0xffffffffffffffff");

    monad_block_override_vec_destroy(bo_overrides);
    monad_state_override_vec_destroy(so_overrides);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_timestamp_max_synthetic_gap)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    Address const sender = 0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266_address;
    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_sender), rlp::encode_list2(enc_sender)));

    Transaction const tx{
        .sc = {.chain_id = devnet_chain_id},
        .gas_limit = 200'000'000,
        .value = 1_ether,
        .to = 0xdeadbeef00000000000000000000000000000000_address,
        .type = TransactionType::eip1559,
    };
    auto const enc_tx = rlp::encode_string2(rlp::encode_transaction(tx));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_tx), rlp::encode_list2(enc_tx)));

    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *const so_overrides = monad_state_override_vec_create(2);
    auto *const bo_overrides = monad_block_override_vec_create(2);
    set_block_override_time_at(
        bo_overrides, 0, std::numeric_limits<uint64_t>::max() - 2);
    // Blocks 257 and 258 are synthetic.
    set_block_override_number_at(bo_overrides, 1, 259);
    set_block_override_time_at(
        bo_overrides, 1, std::numeric_limits<uint64_t>::max());

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    config.validation = false;
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        255,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so_overrides,
        bo_overrides,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json const output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 4);
    EXPECT_EQ(output[0]["timestamp"], "0xfffffffffffffffd");
    EXPECT_EQ(output[1]["timestamp"], "0xfffffffffffffffe");
    EXPECT_EQ(output[2]["timestamp"], "0xffffffffffffffff");
    EXPECT_EQ(output[3]["timestamp"], "0xffffffffffffffff");

    monad_block_override_vec_destroy(bo_overrides);
    monad_state_override_vec_destroy(so_overrides);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_block_number_too_far_ahead)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    Address const sender = 0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266_address;
    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_sender), rlp::encode_list2(enc_sender)));

    Transaction const tx{
        .gas_limit = 200'000'000,
        .value = 1_ether,
        .to = 0xdeadbeef00000000000000000000000000000000_address,
        .type = TransactionType::eip1559,
    };
    auto const enc_tx = rlp::encode_string2(rlp::encode_transaction(tx));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_tx), rlp::encode_list2(enc_tx)));

    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *const so_overrides = monad_state_override_vec_create(2);
    auto *const bo_overrides = monad_block_override_vec_create(2);
    // Makes block 1's timestamp overflow too, so the error order matters.
    set_block_override_time_at(bo_overrides, 0, 1000);
    set_block_override_number_at(
        bo_overrides, 1, std::numeric_limits<uint64_t>::max());

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    config.validation = false;
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        255,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so_overrides,
        bo_overrides,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(
        ctx.result->status_code, std::to_underlying(CallStatus::InternalError));
    ASSERT_STREQ(ctx.result->message, "invalid input");

    monad_block_override_vec_destroy(bo_overrides);
    monad_state_override_vec_destroy(so_overrides);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_stress_queue_rejection)
{
    for (uint64_t i = 0; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    // Create executor with a tiny queue limit (2) for the block pool
    // so that excess submissions get rejected.
    monad_executor_pool_config const block_conf = {
        1, 2, max_timeout, max_timeout, 2};
    monad_executor_pool_config const default_conf = {
        1, 2, max_timeout, max_timeout, 1000};
    unsigned const tx_exec_num_fibers = 10;
    auto *executor = monad_executor_create(
        default_conf,
        default_conf,
        block_conf,
        tx_exec_num_fibers,
        node_lru_max_mem,
        dbname.string().c_str());

    // Build a minimal valid simulation payload (one call, no overrides).
    Address const sender = ADDR_A;
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));

    Transaction const tx{
        .sc = {.chain_id = devnet_chain_id},
        .gas_limit = 200'000'000,
        .value = 1_ether,
        .to = 0xdeadbeef00000000000000000000000000000000_address,
        .type = TransactionType::eip1559,
    };
    auto const encoded_tx = rlp::encode_transaction(tx);
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_string2(byte_string_view(encoded_tx)))));

    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    constexpr size_t N = 20;

    // Each submission needs its own overrides (they are consumed).
    struct submission
    {
        callback_context ctx;
        boost::fibers::future<void> future;
        monad_state_override_vec *so;
        monad_block_override_vec *bo;
    };

    std::vector<std::unique_ptr<submission>> subs;
    subs.reserve(N);

    // Fire off N submissions.
    for (size_t i = 0; i < N; ++i) {
        subs.emplace_back(std::make_unique<submission>());
        subs[i]->future = subs[i]->ctx.promise.get_future();
        subs[i]->so = monad_state_override_vec_create(1);
        subs[i]->bo = monad_block_override_vec_create(1);

        auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            255,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            subs[i]->so,
            subs[i]->bo,
            complete_callback,
            (void *)&subs[i]->ctx);
    }

    // Wait for all to complete and tally results.
    size_t accepted = 0;
    size_t rejected = 0;
    for (auto &s : subs) {
        s->future.get();

        if (s->ctx.result->status_code ==
            std::to_underlying(CallStatus::Rejected)) {
            EXPECT_STREQ(
                s->ctx.result->message,
                "failure to submit eth_simulateV1 to thread pool: queue size "
                "exceeded");
            ++rejected;
        }
        else {
            EXPECT_EQ(
                s->ctx.result->status_code,
                std::to_underlying(CallStatus::Success));
            ASSERT_TRUE(s->ctx.result->encoded_trace_len > 0);
            nlohmann::json output = nlohmann::json::from_cbor(
                s->ctx.result->encoded_trace,
                s->ctx.result->encoded_trace +
                    s->ctx.result->encoded_trace_len);
            ASSERT_EQ(output.size(), 1);
            EXPECT_EQ(output[0]["number"], "0x100");
            EXPECT_EQ(output[0]["calls"].size(), 1);
            ++accepted;
        }

        monad_block_override_vec_destroy(s->bo);
        monad_state_override_vec_destroy(s->so);
    }

    EXPECT_GT(accepted, 0u);
    EXPECT_GT(rejected, 0u);
    EXPECT_EQ(accepted + rejected, N);

    monad_executor_destroy(executor);
}

// Test reserve balance behavior in eth_simulate.
//
// Monad has a reserve balance of 10 MON (10e18 wei). EOAs are allowed to dip
// into their reserve on the first transaction in a block, but subsequent
// transactions from the same sender in the same block are disallowed from
// dipping.
//
// Setup:
//   sender_a: 11 MON  (just above reserve)
//   sender_b: 100 MON (well above reserve)
//
// Block layout (single block with 3 transactions):
//   - tx0: sender_a sends 2 MON to recipient -> succeeds (first tx, allowed to
//          dip: 11-2=9 < 10)
//   - tx1: sender_b sends 2 MON to recipient -> succeeds (100-2=98 > 10, no
//          dipping needed)
//   - tx2: sender_a sends 1 wei to recipient -> reverts (second tx from
//          sender_a, cannot dip)
TEST_F(EthCallFixture, eth_simulate_v1_reserve_balance)
{
    static constexpr Address sender_a =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address sender_b =
        0x00000000000000000000000000000000cafebabe_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;

    commit_sequential(
        tdb,
        StateDeltas{
            {sender_a,
             StateDelta{
                 .account =
                     {std::nullopt, Account{.balance = 11_ether, .nonce = 0}}}},
            {sender_b,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {recipient,
             StateDelta{
                 .account =
                     {std::nullopt, Account{.balance = 0, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    // 3 senders for 1 block: [sender_a, sender_b, sender_a]
    auto const encoded_sender_a =
        rlp::encode_address(std::make_optional(sender_a));
    auto const encoded_sender_b =
        rlp::encode_address(std::make_optional(sender_b));
    auto const rlp_senders = to_vec(rlp::encode_list2(rlp::encode_list2(
        encoded_sender_a, encoded_sender_b, encoded_sender_a)));

    // tx0: sender_a sends 2 MON (dips into reserve, allowed as first tx)
    Transaction const tx_dip{
        .gas_limit = 200'000'000,
        .value = 2_ether,
        .to = recipient,
    };
    // tx1: sender_b sends 1 wei (plenty of balance, no dipping)
    Transaction const tx_safe{
        .gas_limit = 200'000'000,
        .value = uint256_t{2},
        .to = recipient,
    };
    // tx2: sender_a sends 2 MON (second tx from sender_a, cannot dip ->
    // reverts)
    Transaction const tx_repeat{
        .gas_limit = 200'000'000,
        .value = 1_ether,
        .to = recipient,
    };

    auto const encoded_tx_dip =
        rlp::encode_string2(rlp::encode_transaction(tx_dip));
    auto const encoded_tx_safe =
        rlp::encode_string2(rlp::encode_transaction(tx_safe));
    auto const encoded_tx_repeat =
        rlp::encode_string2(rlp::encode_transaction(tx_repeat));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(encoded_tx_dip, encoded_tx_safe, encoded_tx_repeat)));

    BlockHeader const header{
        .number = 1,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *const so = monad_state_override_vec_create(1);
    auto *const bo = monad_block_override_vec_create(1);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        1,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so,
        bo,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 1);
    ASSERT_EQ(output[0]["calls"].size(), 3);

    // tx0: sender_a dips into reserve (first tx in block) -> success
    EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");

    // tx1: sender_b has plenty of balance -> success
    EXPECT_EQ(output[0]["calls"][1]["status"], "0x1");

    // tx2: sender_a tries again (second tx in block) -> reverts
    EXPECT_EQ(output[0]["calls"][2]["status"], "0x0");
    EXPECT_TRUE(output[0]["calls"][2].contains("error"));

    monad_block_override_vec_destroy(bo);
    monad_state_override_vec_destroy(so);
    monad_executor_destroy(executor);
}

// Test that the ChainContextBuffer sliding window correctly prevents reserve
// balance dipping across simulated blocks.
//
// Case 1: Sender history
//   4 blocks, each with one tx from sender_x (11 MON, dips below 10 MON
//   reserve on transfer).
//     Block 0: succeeds (grandparent/parent empty, first occurrence)
//     Block 1: reverts  (sender_x in parent context)
//     Block 2: reverts  (sender_x in both parent and grandparent)
//     Block 6: succeeds (sender_x aged out of parent/grandparent contexts due
//     to synthetic gap blocks 3..5)
//
// Case 2: Authority history
//   4 blocks. In block 0, a different sender (other) sends an EIP-7702 tx
//   whose authorization_list recovers to sender_x. This puts sender_x into
//   the combined senders_and_authorities set.
//     Block 0: other sends tx with auth for sender_x -> succeeds
//     Block 1: sender_x sends transfer -> reverts (sender_x in parent via
//              authority)
//     Block 2: sender_x sends transfer -> reverts (sender_x in grandparent
//              via authority)
//     Block 6: sender_x sends transfer -> succeeds (sender_x aged out of
//              parent/grandparent contexts)
TEST_F(EthCallFixture, eth_simulate_v1_reserve_balance_chain_context_buffer)
{
    // sender_x is the address recovered from the known test AuthorizationEntry
    // (see test_transaction.cpp). Using this address lets us also test the
    // authority path without needing to generate new ECDSA signatures.
    static constexpr Address sender_x =
        0xc7f24cef4eed1f110196d7d939b388ac1caeb21d_address;
    static constexpr Address other =
        0x00000000000000000000000000000000cafebabe_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;

    commit_sequential(
        tdb,
        StateDeltas{
            {sender_x,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 11_ether,
                          // Nonce starts at 1 so the EIP-7702 auth entry
                          // (nonce=0) won't match during execution, preventing
                          // the delegation designation from being set on
                          // sender_x. The authority is still recovered from the
                          // signature and enters the combined
                          // senders_and_authorities set.
                          .nonce = 1}}}},
            {other,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {recipient,
             StateDelta{
                 .account =
                     {std::nullopt, Account{.balance = 0, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    // Case 1: Sender in parent / grandparent
    {
        auto *executor = create_executor(dbname.string());

        // 4 blocks, each with 1 tx from sender_x transferring 2 MON.
        // Block 3 has a block override setting number=7, creating synthetic
        // gap blocks 5 and 6 (empty senders) that push sender_x out of the
        // K=3 sliding window.
        auto const encoded_sender_x =
            rlp::encode_address(std::make_optional(sender_x));
        auto const rlp_senders = to_vec(rlp::encode_list2(
            rlp::encode_list2(encoded_sender_x),
            rlp::encode_list2(encoded_sender_x),
            rlp::encode_list2(encoded_sender_x),
            rlp::encode_list2(encoded_sender_x)));

        Transaction const tx_dip{
            .gas_limit = 200'000'000,
            .value = 2_ether,
            .to = recipient,
        };
        auto const encoded_tx_dip =
            rlp::encode_string2(rlp::encode_transaction(tx_dip));
        auto const rlp_calls = to_vec(rlp::encode_list2(
            rlp::encode_list2(encoded_tx_dip),
            rlp::encode_list2(encoded_tx_dip),
            rlp::encode_list2(encoded_tx_dip),
            rlp::encode_list2(encoded_tx_dip)));

        BlockHeader const header{.number = 1, .gas_limit = 200'000'000};
        auto const rlp_header = to_vec(rlp::encode_block_header(header));
        auto const rlp_block_id = to_vec(rlp_finalized_id);

        auto *const so = monad_state_override_vec_create(4);
        auto *const bo = monad_block_override_vec_create(4);
        set_block_override_number_at(bo, 3, 7);
        set_block_override_gas_limit_at(bo, 3, 200'000'000);

        struct callback_context ctx;
        boost::fibers::future<void> f = ctx.promise.get_future();

        auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            1,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            so,
            bo,
            complete_callback,
            (void *)&ctx);
        f.get();

        ASSERT_EQ(
            ctx.result->status_code, std::to_underlying(CallStatus::Success));
        ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

        nlohmann::json output = nlohmann::json::from_cbor(
            ctx.result->encoded_trace,
            ctx.result->encoded_trace + ctx.result->encoded_trace_len);

        // 3 user blocks + 2 synthetic gap blocks + 1 user block = 6.
        ASSERT_EQ(output.size(), 6);

        // Block 0 (number 2): sender_x first time -> succeeds (allowed to dip)
        ASSERT_EQ(output[0]["calls"].size(), 1);
        EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");

        // Block 1 (number 3): sender_x in parent -> reverts
        ASSERT_EQ(output[1]["calls"].size(), 1);
        EXPECT_EQ(output[1]["calls"][0]["status"], "0x0");

        // Block 2 (number 4): sender_x in parent and grandparent -> reverts
        ASSERT_EQ(output[2]["calls"].size(), 1);
        EXPECT_EQ(output[2]["calls"][0]["status"], "0x0");

        // Blocks 3-4 (numbers 5, 6): synthetic gap blocks (no txs)
        EXPECT_EQ(output[3]["number"], "0x5");
        EXPECT_EQ(output[4]["number"], "0x6");

        // Block 5 (number 7): sender_x again, but 2 empty synthetic blocks
        // pushed it out of the K=3 window -> succeeds
        ASSERT_EQ(output[5]["calls"].size(), 1);
        EXPECT_EQ(output[5]["calls"][0]["status"], "0x1");
        EXPECT_EQ(output[5]["number"], "0x7");

        monad_block_override_vec_destroy(bo);
        monad_state_override_vec_destroy(so);
        monad_executor_destroy(executor);
    }

    // Case 2: Authority in parent / grandparent
    // Use a known AuthorizationEntry whose recovered authority is sender_x.
    {
        auto *executor = create_executor(dbname.string());

        // Build an EIP-7702 tx from `other` that has an authorization whose
        // recovered signer is sender_x.
        AuthorizationEntry const auth_for_sender_x{
            .sc =
                {
                    .signature =
                        {
                            .r = from_string<uint256_t>(
                                "2002434227389541927378955773055377051755858991"
                                "64895777"
                                "58020700015851504969560"),
                            .s = from_string<uint256_t>(
                                "5305843267593861388999554556227466823031419345"
                                "49216843"
                                "63060655866328293077815"),
                            .y_parity = 0,
                        },
                    .chain_id = uint256_t{20143},
                },
            .address = 0xdeadbeef00000000000000000000000000000000_address,
            .nonce = 0,
        };

        // Block 0: `other` sends an EIP-7702 tx (puts sender_x into
        //          senders_and_authorities via authority recovery).
        // Block 1: `sender_x` sends a transfer that dips -> should revert
        //          (sender_x in parent via authority).
        // Block 2: `sender_x` sends a transfer that dips -> should revert
        //          (sender_x in grandparent via authority).
        // Block 3: (number 7, gap from 4 -> 7) sender_x dips -> succeeds
        //          (2 empty synthetic blocks pushed authority out of window).
        Transaction const tx_with_auth{
            .sc = {.chain_id = devnet_chain_id},
            .gas_limit = 200'000'000,
            .value = uint256_t{1},
            .to = recipient,
            .type = TransactionType::eip7702,
            .authorization_list = {auth_for_sender_x},
        };
        Transaction const tx_dip{
            .gas_limit = 200'000'000,
            .value = 2_ether,
            .to = recipient,
        };

        auto const encoded_other =
            rlp::encode_address(std::make_optional(other));
        auto const encoded_sender_x =
            rlp::encode_address(std::make_optional(sender_x));
        auto const rlp_senders = to_vec(rlp::encode_list2(
            rlp::encode_list2(encoded_other),
            rlp::encode_list2(encoded_sender_x),
            rlp::encode_list2(encoded_sender_x),
            rlp::encode_list2(encoded_sender_x)));

        auto const encoded_tx_auth =
            rlp::encode_string2(rlp::encode_transaction(tx_with_auth));
        auto const encoded_tx_dip =
            rlp::encode_string2(rlp::encode_transaction(tx_dip));
        auto const rlp_calls = to_vec(rlp::encode_list2(
            rlp::encode_list2(encoded_tx_auth),
            rlp::encode_list2(encoded_tx_dip),
            rlp::encode_list2(encoded_tx_dip),
            rlp::encode_list2(encoded_tx_dip)));

        BlockHeader const header{.number = 1, .gas_limit = 200'000'000};
        auto const rlp_header = to_vec(rlp::encode_block_header(header));
        auto const rlp_block_id = to_vec(rlp_finalized_id);

        auto *const so = monad_state_override_vec_create(4);
        auto *const bo = monad_block_override_vec_create(4);
        set_block_override_number_at(bo, 3, 7);
        set_block_override_gas_limit_at(bo, 3, 200'000'000);

        struct callback_context ctx;
        boost::fibers::future<void> f = ctx.promise.get_future();

        auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            1,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            so,
            bo,
            complete_callback,
            (void *)&ctx);
        f.get();

        ASSERT_EQ(
            ctx.result->status_code, std::to_underlying(CallStatus::Success));
        ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

        nlohmann::json output = nlohmann::json::from_cbor(
            ctx.result->encoded_trace,
            ctx.result->encoded_trace + ctx.result->encoded_trace_len);

        // 3 user blocks + 2 synthetic gap blocks + 1 user block = 6.
        ASSERT_EQ(output.size(), 6);

        // First block: `other` sends EIP-7702 tx -> succeeds.
        ASSERT_EQ(output[0]["calls"].size(), 1);
        EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");
        EXPECT_EQ(output[0]["number"], "0x2");

        // Second block: sender_x dips -> reverts due to parent via
        // authority.
        ASSERT_EQ(output[1]["calls"].size(), 1);
        EXPECT_EQ(output[1]["calls"][0]["status"], "0x0");
        EXPECT_EQ(output[1]["number"], "0x3");

        // Third block: sender_x dips -> reverts due to grandparent via
        // authority.
        ASSERT_EQ(output[2]["calls"].size(), 1);
        EXPECT_EQ(output[2]["calls"][0]["status"], "0x0");
        EXPECT_EQ(output[2]["number"], "0x4");

        // Fourth and fifth blocks: synthetic gap blocks (no txs).
        EXPECT_EQ(output[3]["number"], "0x5");
        EXPECT_EQ(output[4]["number"], "0x6");

        // Sixth block: sender_x dips -> succeeds as the authority has been
        // pushed out of the K = 3 window by 2 empty synthetic blocks.
        // sender_x is NOT delegated because its nonce (1) didn't match the
        // auth entry's nonce (0), so the delegation was skipped.
        ASSERT_EQ(output[5]["calls"].size(), 1);
        EXPECT_EQ(output[5]["calls"][0]["status"], "0x1");
        EXPECT_EQ(output[5]["number"], "0x7");

        monad_block_override_vec_destroy(bo);
        monad_state_override_vec_destroy(so);
        monad_executor_destroy(executor);
    }
}

// Test that eth_simulate correctly logs contract calls using each of the
// four EVM call types: CALL, STATICCALL, DELEGATECALL, and CALLCODE.
//
// Each call type is exercised by a dedicated wrapper contract that invokes a
// target contract (which simply STOPs), stores the subcall success flag, and
// returns it as 32-byte output. We submit 4 transactions in a single simulated
// block and verify each one succeeds with the expected return data.
TEST_F(EthCallFixture, eth_simulate_v1_call_types)
{
    using namespace monad::vm::utils;
    using namespace evm_as::sugar;

    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address target =
        0x00000000000000000000000000000000eeeeeeee_address;
    static constexpr Address call_wrapper =
        0x00000000000000000000000000000000ca110001_address;
    static constexpr Address staticcall_wrapper =
        0x00000000000000000000000000000000ca110002_address;
    static constexpr Address delegatecall_wrapper =
        0x00000000000000000000000000000000ca110003_address;
    static constexpr Address callcode_wrapper =
        0x00000000000000000000000000000000ca110004_address;

    struct CompiledCode
    {
        std::vector<uint8_t> bytecode;
        bytes32_t hash;
        std::shared_ptr<monad::vm::Intercode const> icode;
    };

    auto const compile = [](auto const &eb) -> CompiledCode {
        MONAD_ASSERT(evm_as::validate(eb));
        std::vector<uint8_t> bytecode{};
        evm_as::compile(eb, bytecode);
        byte_string_view const view{bytecode.data(), bytecode.size()};
        return {
            std::move(bytecode),
            to_bytes(keccak256(view)),
            vm::make_shared_intercode(view),
        };
    };

    // Target contract
    CompiledCode const target_cc = compile(evm_as::latest().stop());

    // CALL wrapper: CALL(target); MSTORE result; RETURN 32 bytes
    CompiledCode const call_cc = compile(evm_as::latest()
                                             .call({.address = target})
                                             .push0()
                                             .mstore()
                                             .return_(0, 32));

    // STATICCALL wrapper
    CompiledCode const staticcall_cc =
        compile(evm_as::latest()
                    .staticcall({.address = target})
                    .push0()
                    .mstore()
                    .return_(0, 32));

    // DELEGATECALL wrapper
    CompiledCode const delegatecall_cc =
        compile(evm_as::latest()
                    .delegatecall({.address = target})
                    .push0()
                    .mstore()
                    .return_(0, 32));

    // CALLCODE wrapper
    CompiledCode const callcode_cc = compile(evm_as::latest()
                                                 .callcode({.address = target})
                                                 .push0()
                                                 .mstore()
                                                 .return_(0, 32));

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = std::numeric_limits<uint256_t>::max(),
                          .nonce = 0}}}},
            {target,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = target_cc.hash}}}},
            {call_wrapper,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = call_cc.hash}}}},
            {staticcall_wrapper,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = staticcall_cc.hash}}}},
            {delegatecall_wrapper,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0, .code_hash = delegatecall_cc.hash}}}},
            {callcode_wrapper,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = callcode_cc.hash}}}}},
        Code{
            {target_cc.hash, target_cc.icode},
            {call_cc.hash, call_cc.icode},
            {staticcall_cc.hash, staticcall_cc.icode},
            {delegatecall_cc.hash, delegatecall_cc.icode},
            {callcode_cc.hash, callcode_cc.icode},
        },
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    // 4 transactions from sender, each calling a different wrapper.
    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_sender, enc_sender, enc_sender, enc_sender)));

    Transaction const tx_call{
        .gas_limit = 200'000'000, .value = 0, .to = call_wrapper};
    Transaction const tx_staticcall{
        .gas_limit = 200'000'000, .value = 0, .to = staticcall_wrapper};
    Transaction const tx_delegatecall{
        .gas_limit = 200'000'000, .value = 0, .to = delegatecall_wrapper};
    Transaction const tx_callcode{
        .gas_limit = 200'000'000, .value = 0, .to = callcode_wrapper};

    auto const enc_call = rlp::encode_string2(rlp::encode_transaction(tx_call));
    auto const enc_staticcall =
        rlp::encode_string2(rlp::encode_transaction(tx_staticcall));
    auto const enc_delegatecall =
        rlp::encode_string2(rlp::encode_transaction(tx_delegatecall));
    auto const enc_callcode =
        rlp::encode_string2(rlp::encode_transaction(tx_callcode));
    auto const rlp_calls = to_vec(rlp::encode_list2(rlp::encode_list2(
        enc_call, enc_staticcall, enc_delegatecall, enc_callcode)));

    BlockHeader const header{.number = 1, .gas_limit = 800'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *const so = monad_state_override_vec_create(1);
    auto *const bo = monad_block_override_vec_create(1);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        1,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so,
        bo,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 1);
    ASSERT_EQ(output[0]["calls"].size(), 4);

    // Expected return data: 32-byte big-endian encoding of 1 (subcall success).
    std::string const expected_return_data =
        "0x0000000000000000000000000000000000000000000000000000000000000001";

    // CALL
    EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");
    EXPECT_EQ(output[0]["calls"][0]["returnData"], expected_return_data);

    // STATICCALL
    EXPECT_EQ(output[0]["calls"][1]["status"], "0x1");
    EXPECT_EQ(output[0]["calls"][1]["returnData"], expected_return_data);

    // DELEGATECALL
    EXPECT_EQ(output[0]["calls"][2]["status"], "0x1");
    EXPECT_EQ(output[0]["calls"][2]["returnData"], expected_return_data);

    // CALLCODE
    EXPECT_EQ(output[0]["calls"][3]["status"], "0x1");
    EXPECT_EQ(output[0]["calls"][3]["returnData"], expected_return_data);

    monad_block_override_vec_destroy(bo);
    monad_state_override_vec_destroy(so);
    monad_executor_destroy(executor);
}

// Test that simulated state changes persist across blocks within the same
// eth_simulate call. Specifically:
//
//   Block 1: account_a sends 60 MON to recipient -> success (has 100 MON)
//   Block 2: account_a sends 60 MON to recipient -> failure (only ~40 MON left)
//   Block 3: account_b sends 50 MON to account_a (refund)
//   Block 4: account_a sends 60 MON to recipient -> success (~90 MON after
//            refund)
TEST_F(EthCallFixture, eth_simulate_v1_state_changes_across_blocks)
{
    static constexpr Address account_a =
        0x00000000000000000000000000000000aaaaaa01_address;
    static constexpr Address account_b =
        0x00000000000000000000000000000000bbbbbb01_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;

    commit_sequential(
        tdb,
        StateDeltas{
            {account_a,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {account_b,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {recipient,
             StateDelta{
                 .account =
                     {std::nullopt, Account{.balance = 0, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    // Transactions.
    Transaction const tx_a_sends_60{
        .gas_limit = 200'000'000,
        .value = 60_ether,
        .to = recipient,
    };
    Transaction const tx_b_refunds_a{
        .gas_limit = 200'000'000,
        .value = 50_ether,
        .to = account_a,
    };

    auto const encoded_a = rlp::encode_address(std::make_optional(account_a));
    auto const encoded_b = rlp::encode_address(std::make_optional(account_b));

    // Block 1: A sends 60 MON
    // Block 2: A sends 60 MON (will fail)
    // Block 3: B sends 50 MON to A
    // Block 4: A sends 60 MON (will succeed after refund)
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(encoded_a),
        rlp::encode_list2(encoded_a),
        rlp::encode_list2(encoded_b),
        rlp::encode_list2(encoded_a)));

    auto const encoded_tx_a =
        rlp::encode_string2(rlp::encode_transaction(tx_a_sends_60));
    auto const encoded_tx_b =
        rlp::encode_string2(rlp::encode_transaction(tx_b_refunds_a));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(encoded_tx_a),
        rlp::encode_list2(encoded_tx_a),
        rlp::encode_list2(encoded_tx_b),
        rlp::encode_list2(encoded_tx_a)));

    BlockHeader const header{.number = 1, .gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *const so = monad_state_override_vec_create(4);
    auto *const bo = monad_block_override_vec_create(4);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        1,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so,
        bo,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 4);

    // First simulated block: A sends 60 MON -> succeeds (A has 100 MON).
    ASSERT_EQ(output[0]["calls"].size(), 1);
    EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");

    // Second simulated block: A sends 60 MON -> reverts (A has ~40 MON after
    // block 1).
    ASSERT_EQ(output[1]["calls"].size(), 1);
    EXPECT_EQ(output[1]["calls"][0]["status"], "0x0");

    // Third simulated block: B sends 50 MON to A -> succeeds (B has 100 MON).
    ASSERT_EQ(output[2]["calls"].size(), 1);
    EXPECT_EQ(output[2]["calls"][0]["status"], "0x1");

    // Fourth simulated block: A sends 60 MON -> succeeds (A has ~90 MON after
    // refund).
    ASSERT_EQ(output[3]["calls"].size(), 1);
    EXPECT_EQ(output[3]["calls"][0]["status"], "0x1");

    monad_block_override_vec_destroy(bo);
    monad_state_override_vec_destroy(so);
    monad_executor_destroy(executor);
}

// Test contract deployment in one block followed by a call to the deployed
// contract in a subsequent block. The deployed contract sends half its received
// value to a beneficiary and returns the amount sent.
//
//   Block 1: deploy the contract (CREATE tx)
//   Block 2: call the deployed contract with 10 MON
//   Block 3: call a balance-checker contract that returns the beneficiary's
//            balance.
//
// We verify the call succeeds and the return data contains 5 MON (half the
// Deploy a contract in block 1 and call it in block 2. The deployed contract
// sends half its received value to a beneficiary (proving the code executes)
// and returns the amount sent.
TEST_F(EthCallFixture, eth_simulate_v1_deploy_and_call)
{
    using namespace monad::vm::utils;

    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address beneficiary =
        0x00000000000000000000000000000000cafef00d_address;

    // The deployed contract code computes msg.value / 2, logs it, sends it to
    // the beneficiary, and returns it. Morally equivalent to the following
    // pseudocode:
    // let half = CALLVALUE / 2;
    // LOG0(half);
    // CALL(beneficiary, half, gas());
    // RETURN(half)
    auto const eb_contract = evm_as::latest()
                                 .push(2)
                                 .callvalue()
                                 .div()
                                 .push0()
                                 .mstore()
                                 .log0(0, 32)
                                 .push0()
                                 .push0()
                                 .push0()
                                 .push0()
                                 .mload(0)
                                 .push(beneficiary)
                                 .gas()
                                 .call()
                                 .pop()
                                 .return_(0, 32);

    std::vector<uint8_t> contract_bytecode{};
    ASSERT_TRUE(evm_as::validate(eb_contract));
    evm_as::compile(eb_contract, contract_bytecode);

    // Init code: copy runtime to memory, return it to deploy.
    // Layout: [init_code (10 bytes)] [runtime_code]
    static constexpr size_t INIT_CODE_SIZE = 10;
    auto const init_eb = evm_as::latest()
                             .push(contract_bytecode.size())
                             .push(INIT_CODE_SIZE)
                             .push0()
                             .codecopy()
                             .return_(0, contract_bytecode.size());

    std::vector<uint8_t> init_bytecode{};
    ASSERT_TRUE(evm_as::validate(init_eb));
    evm_as::compile(init_eb, init_bytecode);
    ASSERT_EQ(init_bytecode.size(), INIT_CODE_SIZE);

    // Full deploy payload: init_code ++ runtime_code.
    byte_string deploy_data(init_bytecode.begin(), init_bytecode.end());
    deploy_data.insert(
        deploy_data.end(), contract_bytecode.begin(), contract_bytecode.end());

    // Compute the address of the deployed contract.
    Address const deployed = create_contract_address(sender, 0);

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {beneficiary,
             StateDelta{
                 .account =
                     {std::nullopt, Account{.balance = 0, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    // Block 1: deploy (to = nullopt).
    Transaction const deploy_tx{
        .gas_limit = 200'000'000,
        .value = 0,
        .to = std::nullopt,
        .data = deploy_data,
    };
    // Block 2: call deployed contract with 10 MON.
    Transaction const call_tx{
        .gas_limit = 200'000'000,
        .value = 10_ether,
        .to = deployed,
    };

    // Block 3: call a balance-checker contract (planted via state override)
    // that returns BALANCE(beneficiary).
    static constexpr Address checker =
        0x0000000000000000000000000000000000C0FFEE_address;
    auto const checker_eb = evm_as::latest()
                                .push(beneficiary)
                                .balance()
                                .push0()
                                .mstore()
                                .return_(0, 32);
    std::vector<uint8_t> checker_bytecode{};
    ASSERT_TRUE(evm_as::validate(checker_eb));
    evm_as::compile(checker_eb, checker_bytecode);

    Transaction const check_tx{
        .gas_limit = 200'000'000,
        .value = 0,
        .to = checker,
    };

    auto const encoded_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(encoded_sender),
        rlp::encode_list2(encoded_sender),
        rlp::encode_list2(encoded_sender)));

    auto const encoded_deploy =
        rlp::encode_string2(rlp::encode_transaction(deploy_tx));
    auto const encoded_call =
        rlp::encode_string2(rlp::encode_transaction(call_tx));
    auto const encoded_check =
        rlp::encode_string2(rlp::encode_transaction(check_tx));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(encoded_deploy),
        rlp::encode_list2(encoded_call),
        rlp::encode_list2(encoded_check)));

    BlockHeader const header{.number = 1, .gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *const so = monad_state_override_vec_create(3);
    auto *const bo = monad_block_override_vec_create(3);

    // Plant the balance-checker bytecode at the checker address for block 3.
    add_override_address_at(so, 2, checker.bytes, sizeof(checker.bytes));
    set_override_code_at(
        so,
        2,
        checker.bytes,
        sizeof(checker.bytes),
        checker_bytecode.data(),
        checker_bytecode.size());

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        1,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so,
        bo,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 3);

    // First simulated block: deployment succeeds.
    ASSERT_EQ(output[0]["calls"].size(), 1);
    EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");

    // Second simulated block: calling the deployed contract succeeds and
    // returns value/2.
    ASSERT_EQ(output[1]["calls"].size(), 1);
    EXPECT_EQ(output[1]["calls"][0]["status"], "0x1");

    auto const expected_half = 5_ether;
    auto const expected_bytes = store_be_as<bytes32_t>(expected_half);
    auto const expected_return_data =
        std::format("0x{}", to_hex(expected_bytes));
    EXPECT_EQ(output[1]["calls"][0]["returnData"], expected_return_data);

    if constexpr (DevnetTraits::eip_7708_active()) {
        // EIP-7708 Transfer logs bracket the contract's LOG0: sender ->
        // deployed (10 MON), then deployed -> beneficiary (5 MON) from the
        // internal call.
        auto const topic_hex = [](bytes32_t const &b) {
            return std::format("0x{}", to_hex(b));
        };
        auto const transfer_topic0 = topic_hex(transfer_sig);
        auto const *const system_address =
            "0xfffffffffffffffffffffffffffffffffffffffe";
        auto const expected_full =
            std::format("0x{}", to_hex(store_be_as<bytes32_t>(10_ether)));

        ASSERT_EQ(output[1]["calls"][0]["logs"].size(), 3);

        auto const &transfer_in = output[1]["calls"][0]["logs"][0];
        EXPECT_EQ(transfer_in["address"], system_address);
        EXPECT_EQ(transfer_in["data"], expected_full);
        ASSERT_EQ(transfer_in["topics"].size(), 3);
        EXPECT_EQ(transfer_in["topics"][0], transfer_topic0);
        EXPECT_EQ(
            transfer_in["topics"][1], topic_hex(abi_encode_address(sender)));
        EXPECT_EQ(
            transfer_in["topics"][2], topic_hex(abi_encode_address(deployed)));

        EXPECT_EQ(
            output[1]["calls"][0]["logs"][1]["data"], expected_return_data);
        EXPECT_EQ(output[1]["calls"][0]["logs"][1]["topics"].size(), 0);
        EXPECT_EQ(output[1]["calls"][0]["logs"][1]["blockNumber"], "0x3");

        auto const &transfer_out = output[1]["calls"][0]["logs"][2];
        EXPECT_EQ(transfer_out["address"], system_address);
        EXPECT_EQ(transfer_out["data"], expected_return_data);
        ASSERT_EQ(transfer_out["topics"].size(), 3);
        EXPECT_EQ(transfer_out["topics"][0], transfer_topic0);
        EXPECT_EQ(
            transfer_out["topics"][1], topic_hex(abi_encode_address(deployed)));
        EXPECT_EQ(
            transfer_out["topics"][2],
            topic_hex(abi_encode_address(beneficiary)));
    }
    else {
        ASSERT_EQ(output[1]["calls"][0]["logs"].size(), 1);
        EXPECT_EQ(
            output[1]["calls"][0]["logs"][0]["data"], expected_return_data);
        EXPECT_EQ(output[1]["calls"][0]["logs"][0]["topics"].size(), 0);
        EXPECT_EQ(output[1]["calls"][0]["logs"][0]["blockNumber"], "0x3");
    }

    // Third simulated block: balance checker confirms beneficiary received 5
    // MON.
    ASSERT_EQ(output[2]["calls"].size(), 1);
    EXPECT_EQ(output[2]["calls"][0]["status"], "0x1");
    EXPECT_EQ(output[2]["calls"][0]["returnData"], expected_return_data);

    monad_block_override_vec_destroy(bo);
    monad_state_override_vec_destroy(so);
    monad_executor_destroy(executor);
}

// Test that native transfer logs appear in eth_simulate output. A "forwarder"
// contract receives value from the sender and forwards half of it to a "sink"
// contract, producing two Transfer events:
//
//   1. sender    -> forwarder  (10 MON)    top-level value transfer
//   2. forwarder -> sink       (5 MON)     internal CALL value transfer
//
// EIP-7708 is active here, so traceTransfers adds nothing.
TEST_F(EthCallFixture, eth_simulate_v1_native_transfer_logs)
{
    if constexpr (!DevnetTraits::eip_7708_active()) {
        GTEST_SKIP() << "devnet revision lacks EIP-7708";
    }
    using namespace monad::vm::utils;

    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address sink =
        0x00000000000000000000000000000000000051c0_address;
    static constexpr Address forwarder_addr =
        0x000000000000000000000000000000000f0a4d01_address;

    // Sink contract: just STOPs (accepts value, does nothing).
    auto const sink_eb = evm_as::latest().stop();
    std::vector<uint8_t> sink_bytecode{};
    ASSERT_TRUE(evm_as::validate(sink_eb));
    evm_as::compile(sink_eb, sink_bytecode);
    byte_string_view const sink_code{
        sink_bytecode.data(), sink_bytecode.size()};
    auto const sink_code_hash = to_bytes(keccak256(sink_code));
    auto const sink_icode = vm::make_shared_intercode(sink_code);

    // Forwarder contract: send CALLVALUE/2 to sink, then STOP.
    //   PUSH(2)  CALLVALUE  DIV  =>  half = CALLVALUE/2
    //   PUSH0  MSTORE                mem[0] = half
    //   PUSH0 PUSH0 PUSH0 PUSH0      retSize=0 retOff=0 argsSize=0 argsOff=0
    //   MLOAD(0)                      value = half
    //   PUSH(sink)                    address
    //   GAS                           gas
    //   CALL
    //   POP
    //   STOP
    auto const fwd_eb = evm_as::latest()
                            .push(2)
                            .callvalue()
                            .div()
                            .push0()
                            .mstore()
                            .push0()
                            .push0()
                            .push0()
                            .push0()
                            .mload(0)
                            .push(sink)
                            .gas()
                            .call()
                            .pop()
                            .stop();
    std::vector<uint8_t> fwd_bytecode{};
    ASSERT_TRUE(evm_as::validate(fwd_eb));
    evm_as::compile(fwd_eb, fwd_bytecode);
    byte_string_view const fwd_code{fwd_bytecode.data(), fwd_bytecode.size()};
    auto const fwd_code_hash = to_bytes(keccak256(fwd_code));
    auto const fwd_icode = vm::make_shared_intercode(fwd_code);

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {sink,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = sink_code_hash,
                          .nonce = 0}}}},
            {forwarder_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = fwd_code_hash,
                          .nonce = 0}}}}},
        Code{
            {sink_code_hash, sink_icode},
            {fwd_code_hash, fwd_icode},
        },
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    // Single tx: sender calls forwarder with 10 MON.
    Transaction const tx{
        .gas_limit = 200'000'000,
        .value = 10_ether,
        .to = forwarder_addr,
    };

    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders =
        to_vec(rlp::encode_list2(rlp::encode_list2(enc_sender)));

    auto const enc_tx = rlp::encode_string2(rlp::encode_transaction(tx));
    auto const rlp_calls = to_vec(rlp::encode_list2(rlp::encode_list2(enc_tx)));

    BlockHeader const header{.number = 1, .gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *const so = monad_state_override_vec_create(1);
    auto *const bo = monad_block_override_vec_create(1);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    monad_eth_simulate_config const config{
        .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
        .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
        .gas_limit = simulate_gas_limit,
        .max_blocks = simulate_max_blocks,
        .max_output_size = simulate_max_output_size,
        .validation = true,
        .emit_native_transfer_logs = true};
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        1,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so,
        bo,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 1);
    ASSERT_EQ(output[0]["calls"].size(), 1);
    EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");

    auto const format_address_topic = [](Address const &addr) {
        bytes32_t padded{};
        std::memcpy(&padded.bytes[12], addr.bytes, 20);
        return std::format("0x{}", to_hex(padded));
    };

    auto const &logs = output[0]["calls"][0]["logs"];
    ASSERT_EQ(logs.size(), 2);

    // Log 0: sender -> forwarder (10 MON)
    EXPECT_EQ(logs[0]["logIndex"], "0x0");
    EXPECT_EQ(
        logs[0]["address"], std::format("0x{}", to_hex(ETH_SYSTEM_ADDRESS)));
    ASSERT_EQ(logs[0]["topics"].size(), 3);
    EXPECT_EQ(logs[0]["topics"][0], std::format("0x{}", to_hex(transfer_sig)));
    EXPECT_EQ(logs[0]["topics"][1], format_address_topic(sender));
    EXPECT_EQ(logs[0]["topics"][2], format_address_topic(forwarder_addr));
    auto const ten_mon = store_be_as<bytes32_t>(10_ether);
    EXPECT_EQ(logs[0]["data"], std::format("0x{}", to_hex(ten_mon)));

    // Log 1: forwarder -> sink (5 MON)
    EXPECT_EQ(logs[1]["logIndex"], "0x1");
    EXPECT_EQ(
        logs[1]["address"], std::format("0x{}", to_hex(ETH_SYSTEM_ADDRESS)));
    ASSERT_EQ(logs[1]["topics"].size(), 3);
    EXPECT_EQ(logs[1]["topics"][0], std::format("0x{}", to_hex(transfer_sig)));
    EXPECT_EQ(logs[1]["topics"][1], format_address_topic(forwarder_addr));
    EXPECT_EQ(logs[1]["topics"][2], format_address_topic(sink));
    auto const five_mon = store_be_as<bytes32_t>(5_ether);
    EXPECT_EQ(logs[1]["data"], std::format("0x{}", to_hex(five_mon)));

    monad_block_override_vec_destroy(bo);
    monad_state_override_vec_destroy(so);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_trace_transfers_across_amsterdam)
{
    if constexpr (!DevnetTraits::eip_7708_active()) {
        GTEST_SKIP() << "devnet revision lacks EIP-7708";
    }
    static constexpr uint64_t fork_timestamp = 100;
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    Transaction const tx{
        .gas_limit = 1'000'000,
        .value = 1_ether,
        .to = recipient,
    };

    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_sender), rlp::encode_list2(enc_sender)));

    auto const enc_tx = rlp::encode_string2(rlp::encode_transaction(tx));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_tx), rlp::encode_list2(enc_tx)));

    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
        .timestamp = fork_timestamp - 2};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto const hex = [](auto const &bytes) {
        return std::format("0x{}", to_hex(bytes));
    };
    nlohmann::json const transfer_topics = nlohmann::json::array(
        {hex(transfer_sig),
         hex(abi_encode_address(sender)),
         hex(abi_encode_address(recipient))});
    auto const one_mon = hex(store_be_as<bytes32_t>(1_ether));

    auto const simulate = [&]() -> int {
        if (::setenv(
                "MONAD_DEVNET_FORK_TS",
                std::to_string(fork_timestamp).c_str(),
                1) != 0) {
            return 1;
        }
        MonadDevnet const devnet;
        if (devnet.get_monad_revision(fork_timestamp - 1) !=
                MONAD_LATEST_STABLE_REVISION ||
            devnet.get_monad_revision(fork_timestamp) != MONAD_NEXT) {
            return 2;
        }

        auto *executor = create_executor(dbname.string());
        auto *const so = monad_state_override_vec_create(2);
        auto *const bo = monad_block_override_vec_create(2);

        struct callback_context ctx;
        boost::fibers::future<void> f = ctx.promise.get_future();

        monad_eth_simulate_config const config{
            .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
            .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            .max_output_size = simulate_max_output_size,
            .validation = true,
            .emit_native_transfer_logs = true};
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            255,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            so,
            bo,
            complete_callback,
            (void *)&ctx);
        f.get();

        int const code = [&] {
            if (ctx.result->status_code !=
                    std::to_underlying(CallStatus::Success) ||
                ctx.result->encoded_trace_len == 0) {
                return 3;
            }
            nlohmann::json const output = nlohmann::json::from_cbor(
                ctx.result->encoded_trace,
                ctx.result->encoded_trace + ctx.result->encoded_trace_len);

            if (output.size() != 2 ||
                output[0]["timestamp"] !=
                    std::format("0x{:x}", fork_timestamp - 1) ||
                output[1]["timestamp"] !=
                    std::format("0x{:x}", fork_timestamp)) {
                return 4;
            }

            // Before the fork: the ERC-7528 synthetic.
            if (output[0]["calls"].size() != 1 ||
                output[0]["calls"][0]["status"] != "0x1") {
                return 5;
            }
            auto const &pre_fork_logs = output[0]["calls"][0]["logs"];
            if (pre_fork_logs.size() != 1) {
                return 6;
            }
            if (pre_fork_logs[0]["address"] !=
                hex(SIMULATE_NATIVE_TOKEN_LOG_ADDRESS)) {
                return 7;
            }
            if (pre_fork_logs[0]["topics"] != transfer_topics) {
                return 8;
            }
            if (pre_fork_logs[0]["data"] != one_mon) {
                return 9;
            }

            // At the fork: only the consensus log.
            if (output[1]["calls"].size() != 1 ||
                output[1]["calls"][0]["status"] != "0x1") {
                return 10;
            }
            auto const &fork_logs = output[1]["calls"][0]["logs"];
            if (fork_logs.size() != 1) {
                return 11;
            }
            if (fork_logs[0]["address"] != hex(ETH_SYSTEM_ADDRESS)) {
                return 12;
            }
            if (fork_logs[0]["topics"] != transfer_topics) {
                return 13;
            }
            if (fork_logs[0]["data"] != one_mon) {
                return 14;
            }
            return 0;
        }();

        monad_block_override_vec_destroy(bo);
        monad_state_override_vec_destroy(so);
        monad_executor_destroy(executor);
        return code;
    };

    GTEST_FLAG_SET(death_test_style, "threadsafe");
    EXPECT_EXIT(
        ({
            int const code = simulate();
            std::filesystem::remove(dbname);
            ::_exit(code);
        }),
        ::testing::ExitedWithCode(0),
        "");
}

TEST_F(EthCallFixture, eth_simulate_v1_logs_bloom_across_amsterdam)
{
    if constexpr (!DevnetTraits::eip_7708_active()) {
        GTEST_SKIP() << "devnet revision lacks EIP-7708";
    }
    using namespace monad::vm::utils;

    static constexpr uint64_t fork_timestamp = 100;
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address emitter =
        0x00000000000000000000000000000000feedface_address;
    static constexpr Address logger =
        0x00000000000000000000000000000000000010a0_address;
    static constexpr uint256_t topic = 0x1234;

    auto const emitter_eb = evm_as::latest().log1(0, 0, topic).stop();
    std::vector<uint8_t> emitter_bytecode{};
    ASSERT_TRUE(evm_as::validate(emitter_eb));
    evm_as::compile(emitter_eb, emitter_bytecode);
    byte_string_view const emitter_code{
        emitter_bytecode.data(), emitter_bytecode.size()};
    auto const emitter_code_hash = to_bytes(keccak256(emitter_code));
    auto const emitter_icode = vm::make_shared_intercode(emitter_code);

    auto const logger_eb = evm_as::latest().log0(0, 0).stop();
    std::vector<uint8_t> logger_bytecode{};
    ASSERT_TRUE(evm_as::validate(logger_eb));
    evm_as::compile(logger_eb, logger_bytecode);
    byte_string_view const logger_code{
        logger_bytecode.data(), logger_bytecode.size()};
    auto const logger_code_hash = to_bytes(keccak256(logger_code));
    auto const logger_icode = vm::make_shared_intercode(logger_code);

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {emitter,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = emitter_code_hash,
                          .nonce = 0}}}},
            {logger,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = logger_code_hash,
                          .nonce = 0}}}}},
        Code{
            {emitter_code_hash, emitter_icode},
            {logger_code_hash, logger_icode},
        },
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    Transaction const call_emitter{
        .gas_limit = 1'000'000,
        .value = 1_ether,
        .to = emitter,
    };
    Transaction const call_logger{
        .gas_limit = 1'000'000,
        .to = logger,
    };

    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_sender, enc_sender, enc_sender),
        rlp::encode_list2(enc_sender, enc_sender)));

    auto const enc_emitter =
        rlp::encode_string2(rlp::encode_transaction(call_emitter));
    auto const enc_logger =
        rlp::encode_string2(rlp::encode_transaction(call_logger));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_emitter, enc_emitter, enc_logger),
        rlp::encode_list2(enc_emitter, enc_emitter)));

    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
        .timestamp = fork_timestamp - 2};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto const hex = [](auto const &bytes) {
        return std::format("0x{}", to_hex(bytes));
    };

    Receipt::Bloom pre_fork_bloom{};
    populate_bloom(
        pre_fork_bloom,
        Receipt::Log{
            .topics = {store_be_as<bytes32_t>(topic)}, .address = emitter});
    populate_bloom(pre_fork_bloom, Receipt::Log{.address = logger});

    Receipt::Bloom fork_bloom{};
    populate_bloom(
        fork_bloom,
        Receipt::Log{
            .topics =
                {transfer_sig,
                 abi_encode_address(sender),
                 abi_encode_address(emitter)},
            .address = ETH_SYSTEM_ADDRESS});
    populate_bloom(
        fork_bloom,
        Receipt::Log{
            .topics = {store_be_as<bytes32_t>(topic)}, .address = emitter});

    auto const simulate = [&]() -> int {
        if (::setenv(
                "MONAD_DEVNET_FORK_TS",
                std::to_string(fork_timestamp).c_str(),
                1) != 0) {
            return 1;
        }
        MonadDevnet const devnet;
        if (devnet.get_monad_revision(fork_timestamp - 1) !=
                MONAD_LATEST_STABLE_REVISION ||
            devnet.get_monad_revision(fork_timestamp) != MONAD_NEXT) {
            return 2;
        }

        auto *executor = create_executor(dbname.string());
        auto *const so = monad_state_override_vec_create(2);
        auto *const bo = monad_block_override_vec_create(2);

        struct callback_context ctx;
        boost::fibers::future<void> f = ctx.promise.get_future();

        monad_eth_simulate_config const config{
            .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
            .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            .max_output_size = simulate_max_output_size,
            .validation = true,
            .emit_native_transfer_logs = true};
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            255,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            so,
            bo,
            complete_callback,
            (void *)&ctx);
        f.get();

        int const code = [&] {
            if (ctx.result->status_code !=
                    std::to_underlying(CallStatus::Success) ||
                ctx.result->encoded_trace_len == 0) {
                return 3;
            }
            nlohmann::json const output = nlohmann::json::from_cbor(
                ctx.result->encoded_trace,
                ctx.result->encoded_trace + ctx.result->encoded_trace_len);

            if (output.size() != 2 ||
                output[0]["timestamp"] !=
                    std::format("0x{:x}", fork_timestamp - 1) ||
                output[1]["timestamp"] !=
                    std::format("0x{:x}", fork_timestamp)) {
                return 4;
            }

            // Before the fork: the ERC-7528 synthetics.
            auto const &pre_fork_calls = output[0]["calls"];
            if (pre_fork_calls.size() != 3 ||
                pre_fork_calls[0]["status"] != "0x1" ||
                pre_fork_calls[1]["status"] != "0x1" ||
                pre_fork_calls[2]["status"] != "0x1") {
                return 5;
            }
            auto const &pre_fork_logs_0 = pre_fork_calls[0]["logs"];
            if (pre_fork_logs_0.size() != 2) {
                return 6;
            }
            if (pre_fork_logs_0[0]["address"] !=
                    hex(SIMULATE_NATIVE_TOKEN_LOG_ADDRESS) ||
                pre_fork_logs_0[0]["logIndex"] != "0x0") {
                return 7;
            }
            if (pre_fork_logs_0[1]["address"] != hex(emitter) ||
                pre_fork_logs_0[1]["logIndex"] != "0x1") {
                return 8;
            }
            auto const &pre_fork_logs_1 = pre_fork_calls[1]["logs"];
            if (pre_fork_logs_1.size() != 2) {
                return 9;
            }
            if (pre_fork_logs_1[0]["address"] !=
                    hex(SIMULATE_NATIVE_TOKEN_LOG_ADDRESS) ||
                pre_fork_logs_1[0]["logIndex"] != "0x2") {
                return 10;
            }
            if (pre_fork_logs_1[1]["address"] != hex(emitter) ||
                pre_fork_logs_1[1]["logIndex"] != "0x3") {
                return 11;
            }
            auto const &pre_fork_logs_2 = pre_fork_calls[2]["logs"];
            if (pre_fork_logs_2.size() != 1) {
                return 12;
            }
            if (pre_fork_logs_2[0]["address"] != hex(logger) ||
                pre_fork_logs_2[0]["logIndex"] != "0x4") {
                return 13;
            }
            if (output[0]["logsBloom"] !=
                hex(byte_string_view{
                    pre_fork_bloom.data(), pre_fork_bloom.size()})) {
                return 14;
            }

            // At the fork: the consensus logs.
            auto const &fork_calls = output[1]["calls"];
            if (fork_calls.size() != 2 || fork_calls[0]["status"] != "0x1" ||
                fork_calls[1]["status"] != "0x1") {
                return 15;
            }
            auto const &fork_logs_0 = fork_calls[0]["logs"];
            if (fork_logs_0.size() != 2) {
                return 16;
            }
            if (fork_logs_0[0]["address"] != hex(ETH_SYSTEM_ADDRESS) ||
                fork_logs_0[0]["logIndex"] != "0x0") {
                return 17;
            }
            if (fork_logs_0[1]["address"] != hex(emitter) ||
                fork_logs_0[1]["logIndex"] != "0x1") {
                return 18;
            }
            auto const &fork_logs_1 = fork_calls[1]["logs"];
            if (fork_logs_1.size() != 2) {
                return 19;
            }
            if (fork_logs_1[0]["address"] != hex(ETH_SYSTEM_ADDRESS) ||
                fork_logs_1[0]["logIndex"] != "0x2") {
                return 20;
            }
            if (fork_logs_1[1]["address"] != hex(emitter) ||
                fork_logs_1[1]["logIndex"] != "0x3") {
                return 21;
            }
            if (output[1]["logsBloom"] !=
                hex(byte_string_view{fork_bloom.data(), fork_bloom.size()})) {
                return 22;
            }
            return 0;
        }();

        monad_block_override_vec_destroy(bo);
        monad_state_override_vec_destroy(so);
        monad_executor_destroy(executor);
        return code;
    };

    GTEST_FLAG_SET(death_test_style, "threadsafe");
    EXPECT_EXIT(
        ({
            int const code = simulate();
            std::filesystem::remove(dbname);
            ::_exit(code);
        }),
        ::testing::ExitedWithCode(0),
        "");
}

TEST_F(
    EthCallFixture,
    eth_simulate_v1_logs_bloom_keeps_0xeeee_with_trace_transfers)
{
    using namespace monad::vm::utils;

    static constexpr uint64_t fork_timestamp = 100;
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;

    auto const emitter_eb =
        evm_as::latest().callvalue().push0().push0().log1().stop();
    std::vector<uint8_t> emitter_bytecode{};
    ASSERT_TRUE(evm_as::validate(emitter_eb));
    evm_as::compile(emitter_eb, emitter_bytecode);
    byte_string_view const emitter_code{
        emitter_bytecode.data(), emitter_bytecode.size()};
    auto const emitter_code_hash = to_bytes(keccak256(emitter_code));
    auto const emitter_icode = vm::make_shared_intercode(emitter_code);

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {SIMULATE_NATIVE_TOKEN_LOG_ADDRESS,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = emitter_code_hash,
                          .nonce = 0}}}}},
        Code{{emitter_code_hash, emitter_icode}},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    Transaction const zero_value_call{
        .gas_limit = 1'000'000,
        .to = SIMULATE_NATIVE_TOKEN_LOG_ADDRESS,
    };
    Transaction const value_call{
        .gas_limit = 1'000'000,
        .value = 1_ether,
        .to = SIMULATE_NATIVE_TOKEN_LOG_ADDRESS,
    };

    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders =
        to_vec(rlp::encode_list2(rlp::encode_list2(enc_sender, enc_sender)));

    auto const enc_zero_value_call =
        rlp::encode_string2(rlp::encode_transaction(zero_value_call));
    auto const enc_value_call =
        rlp::encode_string2(rlp::encode_transaction(value_call));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_zero_value_call, enc_value_call)));

    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
        .timestamp = fork_timestamp - 2};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto const hex = [](auto const &bytes) {
        return std::format("0x{}", to_hex(bytes));
    };
    nlohmann::json const zero_value_topics =
        nlohmann::json::array({hex(bytes32_t{})});
    nlohmann::json const value_topics =
        nlohmann::json::array({hex(store_be_as<bytes32_t>(1_ether))});
    nlohmann::json const transfer_topics = nlohmann::json::array(
        {hex(transfer_sig),
         hex(abi_encode_address(sender)),
         hex(abi_encode_address(SIMULATE_NATIVE_TOKEN_LOG_ADDRESS))});

    Receipt::Bloom bloom{};
    populate_bloom(
        bloom,
        Receipt::Log{
            .topics = {bytes32_t{}},
            .address = SIMULATE_NATIVE_TOKEN_LOG_ADDRESS});
    populate_bloom(
        bloom,
        Receipt::Log{
            .topics = {store_be_as<bytes32_t>(1_ether)},
            .address = SIMULATE_NATIVE_TOKEN_LOG_ADDRESS});

    auto const simulate = [&]() -> int {
        if (::setenv(
                "MONAD_DEVNET_FORK_TS",
                std::to_string(fork_timestamp).c_str(),
                1) != 0) {
            return 1;
        }
        MonadDevnet const devnet;
        if (devnet.get_monad_revision(fork_timestamp - 1) !=
            MONAD_LATEST_STABLE_REVISION) {
            return 2;
        }

        auto *executor = create_executor(dbname.string());
        auto *const so = monad_state_override_vec_create(1);
        auto *const bo = monad_block_override_vec_create(1);

        struct callback_context ctx;
        boost::fibers::future<void> f = ctx.promise.get_future();

        monad_eth_simulate_config const config{
            .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
            .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            .max_output_size = simulate_max_output_size,
            .validation = true,
            .emit_native_transfer_logs = true};
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            255,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            so,
            bo,
            complete_callback,
            (void *)&ctx);
        f.get();

        int const code = [&] {
            if (ctx.result->status_code !=
                    std::to_underlying(CallStatus::Success) ||
                ctx.result->encoded_trace_len == 0) {
                return 3;
            }
            nlohmann::json const output = nlohmann::json::from_cbor(
                ctx.result->encoded_trace,
                ctx.result->encoded_trace + ctx.result->encoded_trace_len);

            if (output.size() != 1 ||
                output[0]["timestamp"] !=
                    std::format("0x{:x}", fork_timestamp - 1)) {
                return 4;
            }
            auto const &calls = output[0]["calls"];
            if (calls.size() != 2 || calls[0]["status"] != "0x1" ||
                calls[1]["status"] != "0x1") {
                return 5;
            }
            auto const &logs_0 = calls[0]["logs"];
            if (logs_0.size() != 1) {
                return 6;
            }
            if (logs_0[0]["address"] !=
                    hex(SIMULATE_NATIVE_TOKEN_LOG_ADDRESS) ||
                logs_0[0]["topics"] != zero_value_topics ||
                logs_0[0]["logIndex"] != "0x0") {
                return 7;
            }
            auto const &logs_1 = calls[1]["logs"];
            if (logs_1.size() != 2) {
                return 8;
            }
            if (logs_1[0]["address"] !=
                    hex(SIMULATE_NATIVE_TOKEN_LOG_ADDRESS) ||
                logs_1[0]["topics"] != transfer_topics ||
                logs_1[0]["logIndex"] != "0x1") {
                return 9;
            }
            if (logs_1[1]["address"] !=
                    hex(SIMULATE_NATIVE_TOKEN_LOG_ADDRESS) ||
                logs_1[1]["topics"] != value_topics ||
                logs_1[1]["logIndex"] != "0x2") {
                return 10;
            }
            if (output[0]["logsBloom"] !=
                hex(byte_string_view{bloom.data(), bloom.size()})) {
                return 11;
            }
            return 0;
        }();

        monad_block_override_vec_destroy(bo);
        monad_state_override_vec_destroy(so);
        monad_executor_destroy(executor);
        return code;
    };

    GTEST_FLAG_SET(death_test_style, "threadsafe");
    EXPECT_EXIT(
        ({
            int const code = simulate();
            std::filesystem::remove(dbname);
            ::_exit(code);
        }),
        ::testing::ExitedWithCode(0),
        "");
}

TEST_F(
    EthCallFixture,
    eth_simulate_v1_trace_transfers_with_0xeeee_override_transfer_logs)
{
    using namespace monad::vm::utils;

    static constexpr uint64_t fork_timestamp = 100;
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000cafebabe_address;

    // Transfer(CALLER, ADDRESS, CALLVALUE);
    // CALL(recipient, CALLVALUE, gas());
    // Transfer(ADDRESS, recipient, CALLVALUE)
    auto const forwarder_eb = evm_as::latest()
                                  .callvalue()
                                  .push0()
                                  .mstore()
                                  .address()
                                  .caller()
                                  .push(transfer_sig)
                                  .push(32)
                                  .push0()
                                  .log3()
                                  .push0()
                                  .push0()
                                  .push0()
                                  .push0()
                                  .callvalue()
                                  .push(recipient)
                                  .gas()
                                  .call()
                                  .pop()
                                  .push(recipient)
                                  .address()
                                  .push(transfer_sig)
                                  .push(32)
                                  .push0()
                                  .log3()
                                  .stop();
    std::vector<uint8_t> forwarder_bytecode{};
    ASSERT_TRUE(evm_as::validate(forwarder_eb));
    evm_as::compile(forwarder_eb, forwarder_bytecode);

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    Transaction const value_call{
        .gas_limit = 1'000'000,
        .value = 1_ether,
        .to = SIMULATE_NATIVE_TOKEN_LOG_ADDRESS,
    };

    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders =
        to_vec(rlp::encode_list2(rlp::encode_list2(enc_sender)));

    auto const enc_value_call =
        rlp::encode_string2(rlp::encode_transaction(value_call));
    auto const rlp_calls =
        to_vec(rlp::encode_list2(rlp::encode_list2(enc_value_call)));

    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
        .timestamp = fork_timestamp - 2};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto const hex = [](auto const &bytes) {
        return std::format("0x{}", to_hex(bytes));
    };
    auto const value_data = hex(store_be_as<bytes32_t>(1_ether));
    nlohmann::json const in_topics = nlohmann::json::array(
        {hex(transfer_sig),
         hex(abi_encode_address(sender)),
         hex(abi_encode_address(SIMULATE_NATIVE_TOKEN_LOG_ADDRESS))});
    nlohmann::json const out_topics = nlohmann::json::array(
        {hex(transfer_sig),
         hex(abi_encode_address(SIMULATE_NATIVE_TOKEN_LOG_ADDRESS)),
         hex(abi_encode_address(recipient))});

    Receipt::Bloom bloom{};
    populate_bloom(
        bloom,
        Receipt::Log{
            .topics =
                {transfer_sig,
                 abi_encode_address(sender),
                 abi_encode_address(SIMULATE_NATIVE_TOKEN_LOG_ADDRESS)},
            .address = SIMULATE_NATIVE_TOKEN_LOG_ADDRESS});
    populate_bloom(
        bloom,
        Receipt::Log{
            .topics =
                {transfer_sig,
                 abi_encode_address(SIMULATE_NATIVE_TOKEN_LOG_ADDRESS),
                 abi_encode_address(recipient)},
            .address = SIMULATE_NATIVE_TOKEN_LOG_ADDRESS});

    auto const simulate = [&]() -> int {
        if (::setenv(
                "MONAD_DEVNET_FORK_TS",
                std::to_string(fork_timestamp).c_str(),
                1) != 0) {
            return 1;
        }
        MonadDevnet const devnet;
        if (devnet.get_monad_revision(fork_timestamp - 1) !=
            MONAD_LATEST_STABLE_REVISION) {
            return 2;
        }

        auto *executor = create_executor(dbname.string());
        auto *const so = monad_state_override_vec_create(1);
        auto *const bo = monad_block_override_vec_create(1);

        add_override_address_at(
            so,
            0,
            SIMULATE_NATIVE_TOKEN_LOG_ADDRESS.bytes,
            sizeof(SIMULATE_NATIVE_TOKEN_LOG_ADDRESS.bytes));
        set_override_code_at(
            so,
            0,
            SIMULATE_NATIVE_TOKEN_LOG_ADDRESS.bytes,
            sizeof(SIMULATE_NATIVE_TOKEN_LOG_ADDRESS.bytes),
            forwarder_bytecode.data(),
            forwarder_bytecode.size());

        struct callback_context ctx;
        boost::fibers::future<void> f = ctx.promise.get_future();

        monad_eth_simulate_config const config{
            .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
            .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            .max_output_size = simulate_max_output_size,
            .validation = true,
            .emit_native_transfer_logs = true};
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            255,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            so,
            bo,
            complete_callback,
            (void *)&ctx);
        f.get();

        int const code = [&] {
            if (ctx.result->status_code !=
                    std::to_underlying(CallStatus::Success) ||
                ctx.result->encoded_trace_len == 0) {
                return 3;
            }
            nlohmann::json const output = nlohmann::json::from_cbor(
                ctx.result->encoded_trace,
                ctx.result->encoded_trace + ctx.result->encoded_trace_len);

            if (output.size() != 1 ||
                output[0]["timestamp"] !=
                    std::format("0x{:x}", fork_timestamp - 1)) {
                return 4;
            }
            auto const &calls = output[0]["calls"];
            if (calls.size() != 1 || calls[0]["status"] != "0x1") {
                return 5;
            }
            auto const &logs = calls[0]["logs"];
            if (logs.size() != 4) {
                return 6;
            }
            if (logs[0]["address"] != hex(SIMULATE_NATIVE_TOKEN_LOG_ADDRESS) ||
                logs[0]["topics"] != in_topics ||
                logs[0]["data"] != value_data || logs[0]["logIndex"] != "0x0") {
                return 7;
            }
            if (logs[1]["address"] != hex(SIMULATE_NATIVE_TOKEN_LOG_ADDRESS) ||
                logs[1]["topics"] != in_topics ||
                logs[1]["data"] != value_data || logs[1]["logIndex"] != "0x1") {
                return 8;
            }
            if (logs[2]["address"] != hex(SIMULATE_NATIVE_TOKEN_LOG_ADDRESS) ||
                logs[2]["topics"] != out_topics ||
                logs[2]["data"] != value_data || logs[2]["logIndex"] != "0x2") {
                return 9;
            }
            if (logs[3]["address"] != hex(SIMULATE_NATIVE_TOKEN_LOG_ADDRESS) ||
                logs[3]["topics"] != out_topics ||
                logs[3]["data"] != value_data || logs[3]["logIndex"] != "0x3") {
                return 10;
            }
            if (output[0]["logsBloom"] !=
                hex(byte_string_view{bloom.data(), bloom.size()})) {
                return 11;
            }
            return 0;
        }();

        monad_block_override_vec_destroy(bo);
        monad_state_override_vec_destroy(so);
        monad_executor_destroy(executor);
        return code;
    };

    GTEST_FLAG_SET(death_test_style, "threadsafe");
    EXPECT_EXIT(
        ({
            int const code = simulate();
            std::filesystem::remove(dbname);
            ::_exit(code);
        }),
        ::testing::ExitedWithCode(0),
        "");
}

TEST_F(
    EthCallFixture,
    eth_simulate_v1_trace_transfers_drops_reverted_inner_synthetic)
{
    using namespace monad::vm::utils;

    static constexpr uint64_t fork_timestamp = 100;
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address forwarder =
        0x00000000000000000000000000000000feedface_address;
    static constexpr Address reverter =
        0x00000000000000000000000000000000000010a1_address;

    auto const reverter_eb = evm_as::latest().log0(0, 0).revert(0, 1);
    std::vector<uint8_t> reverter_bytecode{};
    ASSERT_TRUE(evm_as::validate(reverter_eb));
    evm_as::compile(reverter_eb, reverter_bytecode);
    byte_string_view const reverter_code{
        reverter_bytecode.data(), reverter_bytecode.size()};
    auto const reverter_code_hash = to_bytes(keccak256(reverter_code));
    auto const reverter_icode = vm::make_shared_intercode(reverter_code);

    // A one-byte log shows the CALL reached the reverter.
    auto const forwarder_eb =
        evm_as::latest()
            .call({.gas = 100'000, .address = reverter, .value = 1_ether})
            .pop()
            .returndatasize()
            .push0()
            .log0()
            .stop();
    std::vector<uint8_t> forwarder_bytecode{};
    ASSERT_TRUE(evm_as::validate(forwarder_eb));
    evm_as::compile(forwarder_eb, forwarder_bytecode);
    byte_string_view const forwarder_code{
        forwarder_bytecode.data(), forwarder_bytecode.size()};
    auto const forwarder_code_hash = to_bytes(keccak256(forwarder_code));
    auto const forwarder_icode = vm::make_shared_intercode(forwarder_code);

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {reverter,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = reverter_code_hash,
                          .nonce = 0}}}},
            {forwarder,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = forwarder_code_hash,
                          .nonce = 0}}}}},
        Code{
            {reverter_code_hash, reverter_icode},
            {forwarder_code_hash, forwarder_icode},
        },
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    Transaction const tx{
        .gas_limit = 1'000'000,
        .value = 1_ether,
        .to = forwarder,
    };

    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders =
        to_vec(rlp::encode_list2(rlp::encode_list2(enc_sender)));

    auto const enc_tx = rlp::encode_string2(rlp::encode_transaction(tx));
    auto const rlp_calls = to_vec(rlp::encode_list2(rlp::encode_list2(enc_tx)));

    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
        .timestamp = fork_timestamp - 2};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto const hex = [](auto const &bytes) {
        return std::format("0x{}", to_hex(bytes));
    };
    nlohmann::json const transfer_topics = nlohmann::json::array(
        {hex(transfer_sig),
         hex(abi_encode_address(sender)),
         hex(abi_encode_address(forwarder))});

    Receipt::Bloom bloom{};
    populate_bloom(bloom, Receipt::Log{.address = forwarder});

    auto const simulate = [&]() -> int {
        if (::setenv(
                "MONAD_DEVNET_FORK_TS",
                std::to_string(fork_timestamp).c_str(),
                1) != 0) {
            return 1;
        }
        MonadDevnet const devnet;
        if (devnet.get_monad_revision(fork_timestamp - 1) !=
            MONAD_LATEST_STABLE_REVISION) {
            return 2;
        }

        auto *executor = create_executor(dbname.string());
        auto *const so = monad_state_override_vec_create(1);
        auto *const bo = monad_block_override_vec_create(1);

        struct callback_context ctx;
        boost::fibers::future<void> f = ctx.promise.get_future();

        monad_eth_simulate_config const config{
            .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
            .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            .max_output_size = simulate_max_output_size,
            .validation = true,
            .emit_native_transfer_logs = true};
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            255,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            so,
            bo,
            complete_callback,
            (void *)&ctx);
        f.get();

        int const code = [&] {
            if (ctx.result->status_code !=
                    std::to_underlying(CallStatus::Success) ||
                ctx.result->encoded_trace_len == 0) {
                return 3;
            }
            nlohmann::json const output = nlohmann::json::from_cbor(
                ctx.result->encoded_trace,
                ctx.result->encoded_trace + ctx.result->encoded_trace_len);

            if (output.size() != 1 ||
                output[0]["timestamp"] !=
                    std::format("0x{:x}", fork_timestamp - 1)) {
                return 4;
            }
            auto const &calls = output[0]["calls"];
            if (calls.size() != 1 || calls[0]["status"] != "0x1") {
                return 5;
            }
            auto const &logs = calls[0]["logs"];
            if (logs.size() != 2) {
                return 6;
            }
            if (logs[0]["address"] != hex(SIMULATE_NATIVE_TOKEN_LOG_ADDRESS) ||
                logs[0]["topics"] != transfer_topics ||
                logs[0]["logIndex"] != "0x0") {
                return 7;
            }
            if (logs[1]["address"] != hex(forwarder) ||
                logs[1]["data"] != "0x00" || logs[1]["logIndex"] != "0x1") {
                return 8;
            }
            if (output[0]["logsBloom"] !=
                hex(byte_string_view{bloom.data(), bloom.size()})) {
                return 9;
            }
            return 0;
        }();

        monad_block_override_vec_destroy(bo);
        monad_state_override_vec_destroy(so);
        monad_executor_destroy(executor);
        return code;
    };

    GTEST_FLAG_SET(death_test_style, "threadsafe");
    EXPECT_EXIT(
        ({
            int const code = simulate();
            std::filesystem::remove(dbname);
            ::_exit(code);
        }),
        ::testing::ExitedWithCode(0),
        "");
}

TEST_F(EthCallFixture, eth_simulate_v1_log_index_across_calls)
{
    using namespace monad::vm::utils;

    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address logger =
        0x00000000000000000000000000000000000010a0_address;
    static constexpr Address reverter =
        0x00000000000000000000000000000000000010a1_address;

    auto const logger_eb = evm_as::latest().log0(0, 0).stop();
    std::vector<uint8_t> logger_bytecode{};
    ASSERT_TRUE(evm_as::validate(logger_eb));
    evm_as::compile(logger_eb, logger_bytecode);
    byte_string_view const logger_code{
        logger_bytecode.data(), logger_bytecode.size()};
    auto const logger_code_hash = to_bytes(keccak256(logger_code));
    auto const logger_icode = vm::make_shared_intercode(logger_code);

    auto const reverter_eb = evm_as::latest().log0(0, 0).revert(0, 0);
    std::vector<uint8_t> reverter_bytecode{};
    ASSERT_TRUE(evm_as::validate(reverter_eb));
    evm_as::compile(reverter_eb, reverter_bytecode);
    byte_string_view const reverter_code{
        reverter_bytecode.data(), reverter_bytecode.size()};
    auto const reverter_code_hash = to_bytes(keccak256(reverter_code));
    auto const reverter_icode = vm::make_shared_intercode(reverter_code);

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {logger,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = logger_code_hash,
                          .nonce = 0}}}},
            {reverter,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = reverter_code_hash,
                          .nonce = 0}}}}},
        Code{
            {logger_code_hash, logger_icode},
            {reverter_code_hash, reverter_icode},
        },
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    Transaction const call_logger{
        .gas_limit = 1'000'000,
        .to = logger,
    };
    Transaction const call_reverter{
        .gas_limit = 1'000'000,
        .to = reverter,
    };

    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_sender, enc_sender, enc_sender),
        rlp::encode_list2(enc_sender)));

    auto const enc_logger =
        rlp::encode_string2(rlp::encode_transaction(call_logger));
    auto const enc_reverter =
        rlp::encode_string2(rlp::encode_transaction(call_reverter));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_logger, enc_reverter, enc_logger),
        rlp::encode_list2(enc_logger)));

    BlockHeader const header{.number = 1, .gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *const so = monad_state_override_vec_create(2);
    auto *const bo = monad_block_override_vec_create(2);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    monad_eth_simulate_config const config{
        .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
        .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
        .gas_limit = simulate_gas_limit,
        .max_blocks = simulate_max_blocks,
        .max_output_size = simulate_max_output_size,
        .validation = true,
        .emit_native_transfer_logs = false};
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        1,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so,
        bo,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 2);
    ASSERT_EQ(output[0]["calls"].size(), 3);

    EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");
    ASSERT_EQ(output[0]["calls"][0]["logs"].size(), 1);
    EXPECT_EQ(output[0]["calls"][0]["logs"][0]["logIndex"], "0x0");

    EXPECT_EQ(output[0]["calls"][1]["status"], "0x0");
    EXPECT_EQ(output[0]["calls"][1]["error"]["message"], "execution reverted");
    EXPECT_FALSE(output[0]["calls"][1].contains("logs"));

    EXPECT_EQ(output[0]["calls"][2]["status"], "0x1");
    ASSERT_EQ(output[0]["calls"][2]["logs"].size(), 1);
    EXPECT_EQ(output[0]["calls"][2]["logs"][0]["logIndex"], "0x1");

    Receipt::Bloom bloom{};
    populate_bloom(bloom, Receipt::Log{.address = logger});
    EXPECT_EQ(
        output[0]["logsBloom"],
        std::format(
            "0x{}", to_hex(byte_string_view{bloom.data(), bloom.size()})));

    ASSERT_EQ(output[1]["calls"].size(), 1);
    EXPECT_EQ(output[1]["calls"][0]["status"], "0x1");
    ASSERT_EQ(output[1]["calls"][0]["logs"].size(), 1);
    EXPECT_EQ(output[1]["calls"][0]["logs"][0]["logIndex"], "0x0");

    monad_block_override_vec_destroy(bo);
    monad_state_override_vec_destroy(so);
    monad_executor_destroy(executor);
}

// Before EIP-7708, with traceTransfers on: transfer and real logs interleave
// in execution order, logIndex counts across the block, failed calls drop
// their logs, and the bloom holds only real logs.
TEST_F(EthCallFixture, eth_simulate_v1_trace_transfers_log_order)
{
    using namespace monad::vm::utils;

    static constexpr uint64_t fork_timestamp = 100;
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address destructor =
        0x000000000000000000000000000000000000d35d_address;
    static constexpr Address beneficiary =
        0x000000000000000000000000000000000000bef1_address;
    static constexpr Address forwarder =
        0x00000000000000000000000000000000feedface_address;
    static constexpr Address reverter =
        0x00000000000000000000000000000000000010a1_address;
    static constexpr Address logger =
        0x00000000000000000000000000000000000010a0_address;

    auto const destructor_eb =
        evm_as::latest().push(beneficiary).selfdestruct();
    std::vector<uint8_t> destructor_bytecode{};
    ASSERT_TRUE(evm_as::validate(destructor_eb));
    evm_as::compile(destructor_eb, destructor_bytecode);
    byte_string_view const destructor_code{
        destructor_bytecode.data(), destructor_bytecode.size()};
    auto const destructor_code_hash = to_bytes(keccak256(destructor_code));
    auto const destructor_icode = vm::make_shared_intercode(destructor_code);

    // The second log is one byte so the checks can tell the two apart.
    auto const forwarder_eb =
        evm_as::latest()
            .log0(0, 0)
            .call({.gas = 100'000, .address = reverter, .value = 1_ether})
            .pop()
            .log0(0, 1)
            .stop();
    std::vector<uint8_t> forwarder_bytecode{};
    ASSERT_TRUE(evm_as::validate(forwarder_eb));
    evm_as::compile(forwarder_eb, forwarder_bytecode);
    byte_string_view const forwarder_code{
        forwarder_bytecode.data(), forwarder_bytecode.size()};
    auto const forwarder_code_hash = to_bytes(keccak256(forwarder_code));
    auto const forwarder_icode = vm::make_shared_intercode(forwarder_code);

    auto const reverter_eb = evm_as::latest().log0(0, 0).revert(0, 0);
    std::vector<uint8_t> reverter_bytecode{};
    ASSERT_TRUE(evm_as::validate(reverter_eb));
    evm_as::compile(reverter_eb, reverter_bytecode);
    byte_string_view const reverter_code{
        reverter_bytecode.data(), reverter_bytecode.size()};
    auto const reverter_code_hash = to_bytes(keccak256(reverter_code));
    auto const reverter_icode = vm::make_shared_intercode(reverter_code);

    auto const logger_eb = evm_as::latest().log0(0, 0).stop();
    std::vector<uint8_t> logger_bytecode{};
    ASSERT_TRUE(evm_as::validate(logger_eb));
    evm_as::compile(logger_eb, logger_bytecode);
    byte_string_view const logger_code{
        logger_bytecode.data(), logger_bytecode.size()};
    auto const logger_code_hash = to_bytes(keccak256(logger_code));
    auto const logger_icode = vm::make_shared_intercode(logger_code);

    auto const init_eb = evm_as::latest().log0(0, 0).stop();
    std::vector<uint8_t> init_bytecode{};
    ASSERT_TRUE(evm_as::validate(init_eb));
    evm_as::compile(init_eb, init_bytecode);

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {destructor,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 3_ether,
                          .code_hash = destructor_code_hash,
                          .nonce = 0}}}},
            {forwarder,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = forwarder_code_hash,
                          .nonce = 0}}}},
            {reverter,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = reverter_code_hash,
                          .nonce = 0}}}},
            {logger,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = logger_code_hash,
                          .nonce = 0}}}}},
        Code{
            {destructor_code_hash, destructor_icode},
            {forwarder_code_hash, forwarder_icode},
            {reverter_code_hash, reverter_icode},
            {logger_code_hash, logger_icode},
        },
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    Transaction const self_transfer{
        .gas_limit = 1'000'000,
        .value = 1_ether,
        .to = sender,
    };
    Transaction const call_destructor{
        .gas_limit = 1'000'000,
        .to = destructor,
    };
    Transaction const create{
        .gas_limit = 1'000'000,
        .value = 2_ether,
        .to = std::nullopt,
        .data = byte_string{init_bytecode.begin(), init_bytecode.end()},
    };
    Transaction const call_forwarder{
        .gas_limit = 1'000'000,
        .value = 1_ether,
        .to = forwarder,
    };
    Transaction const call_reverter{
        .gas_limit = 1'000'000,
        .value = 1_ether,
        .to = reverter,
    };
    Transaction const call_logger{
        .gas_limit = 1'000'000,
        .value = 1_ether,
        .to = logger,
    };

    // The CREATE is the sender's third call.
    Address const created = create_contract_address(sender, 2);

    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(rlp::encode_list2(
        enc_sender,
        enc_sender,
        enc_sender,
        enc_sender,
        enc_sender,
        enc_sender)));

    auto const enc = [](Transaction const &tx) {
        return rlp::encode_string2(rlp::encode_transaction(tx));
    };
    auto const rlp_calls = to_vec(rlp::encode_list2(rlp::encode_list2(
        enc(self_transfer),
        enc(call_destructor),
        enc(create),
        enc(call_forwarder),
        enc(call_reverter),
        enc(call_logger))));

    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
        .timestamp = fork_timestamp - 2};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto const hex = [](auto const &bytes) {
        return std::format("0x{}", to_hex(bytes));
    };
    auto const is_transfer = [&](nlohmann::json const &log,
                                 Address const &from,
                                 Address const &to,
                                 uint256_t const &value,
                                 size_t const index) {
        return log["address"] == hex(SIMULATE_NATIVE_TOKEN_LOG_ADDRESS) &&
               log["topics"] == nlohmann::json::array(
                                    {hex(transfer_sig),
                                     hex(abi_encode_address(from)),
                                     hex(abi_encode_address(to))}) &&
               log["data"] == hex(store_be_as<bytes32_t>(value)) &&
               log["logIndex"] == std::format("0x{:x}", index);
    };
    auto const is_log = [&](nlohmann::json const &log,
                            Address const &address,
                            char const *const data,
                            size_t const index) {
        return log["address"] == hex(address) &&
               log["topics"] == nlohmann::json::array() &&
               log["data"] == data &&
               log["logIndex"] == std::format("0x{:x}", index);
    };

    Receipt::Bloom bloom{};
    populate_bloom(bloom, Receipt::Log{.address = created});
    populate_bloom(bloom, Receipt::Log{.address = forwarder});
    populate_bloom(bloom, Receipt::Log{.address = logger});

    auto const simulate = [&]() -> int {
        if (::setenv(
                "MONAD_DEVNET_FORK_TS",
                std::to_string(fork_timestamp).c_str(),
                1) != 0) {
            return 1;
        }
        MonadDevnet const devnet;
        if (devnet.get_monad_revision(fork_timestamp - 1) !=
            MONAD_LATEST_STABLE_REVISION) {
            return 2;
        }

        auto *executor = create_executor(dbname.string());
        auto *const so = monad_state_override_vec_create(1);
        auto *const bo = monad_block_override_vec_create(1);

        struct callback_context ctx;
        boost::fibers::future<void> f = ctx.promise.get_future();

        monad_eth_simulate_config const config{
            .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
            .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            .max_output_size = simulate_max_output_size,
            .validation = true,
            .emit_native_transfer_logs = true};
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            255,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            so,
            bo,
            complete_callback,
            (void *)&ctx);
        f.get();

        int const code = [&] {
            if (ctx.result->status_code !=
                    std::to_underlying(CallStatus::Success) ||
                ctx.result->encoded_trace_len == 0) {
                return 3;
            }
            nlohmann::json const output = nlohmann::json::from_cbor(
                ctx.result->encoded_trace,
                ctx.result->encoded_trace + ctx.result->encoded_trace_len);

            if (output.size() != 1 ||
                output[0]["timestamp"] !=
                    std::format("0x{:x}", fork_timestamp - 1)) {
                return 4;
            }
            auto const &calls = output[0]["calls"];
            if (calls.size() != 6) {
                return 5;
            }

            // Self-transfer: no log.
            if (calls[0]["status"] != "0x1" ||
                calls[0]["logs"] != nlohmann::json::array()) {
                return 6;
            }
            // SELFDESTRUCT moves the destructor's balance.
            if (calls[1]["status"] != "0x1" || calls[1]["logs"].size() != 1 ||
                !is_transfer(
                    calls[1]["logs"][0], destructor, beneficiary, 3_ether, 0)) {
                return 7;
            }
            // CREATE: the transfer comes before the constructor's log.
            if (calls[2]["status"] != "0x1" || calls[2]["logs"].size() != 2 ||
                !is_transfer(
                    calls[2]["logs"][0], sender, created, 2_ether, 1) ||
                !is_log(calls[2]["logs"][1], created, "0x", 2)) {
                return 8;
            }
            // The reverted inner call's transfer and log are dropped; the
            // forwarder's logs on either side stay.
            if (calls[3]["status"] != "0x1" || calls[3]["logs"].size() != 3 ||
                !is_transfer(
                    calls[3]["logs"][0], sender, forwarder, 1_ether, 3) ||
                !is_log(calls[3]["logs"][1], forwarder, "0x", 4) ||
                !is_log(calls[3]["logs"][2], forwarder, "0x00", 5)) {
                return 9;
            }
            // A failed top-level call has no logs and uses no indices.
            if (calls[4]["status"] != "0x0" || calls[4].contains("logs")) {
                return 10;
            }
            if (calls[5]["status"] != "0x1" || calls[5]["logs"].size() != 2 ||
                !is_transfer(calls[5]["logs"][0], sender, logger, 1_ether, 6) ||
                !is_log(calls[5]["logs"][1], logger, "0x", 7)) {
                return 11;
            }
            if (output[0]["logsBloom"] !=
                hex(byte_string_view{bloom.data(), bloom.size()})) {
                return 12;
            }
            return 0;
        }();

        monad_block_override_vec_destroy(bo);
        monad_state_override_vec_destroy(so);
        monad_executor_destroy(executor);
        return code;
    };

    GTEST_FLAG_SET(death_test_style, "threadsafe");
    EXPECT_EXIT(
        ({
            int const code = simulate();
            std::filesystem::remove(dbname);
            ::_exit(code);
        }),
        ::testing::ExitedWithCode(0),
        "");
}

// The response size limit counts traceTransfers logs: with the block's nine
// transfer logs, the response fits its exact size and not one byte less.
TEST_F(EthCallFixture, eth_simulate_v1_trace_transfers_output_size_limit)
{
    using namespace monad::vm::utils;

    static constexpr uint64_t fork_timestamp = 100;
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address fanout =
        0x000000000000000000000000000000000000fa40_address;
    static constexpr Address sink =
        0x00000000000000000000000000000000000051c0_address;

    auto fanout_eb = evm_as::latest();
    for (int i = 0; i < 8; ++i) {
        fanout_eb.call({.gas = 10'000, .address = sink, .value = 1}).pop();
    }
    fanout_eb.stop();
    std::vector<uint8_t> fanout_bytecode{};
    ASSERT_TRUE(evm_as::validate(fanout_eb));
    evm_as::compile(fanout_eb, fanout_bytecode);
    byte_string_view const fanout_code{
        fanout_bytecode.data(), fanout_bytecode.size()};
    auto const fanout_code_hash = to_bytes(keccak256(fanout_code));
    auto const fanout_icode = vm::make_shared_intercode(fanout_code);

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {fanout,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = fanout_code_hash,
                          .nonce = 0}}}}},
        Code{{fanout_code_hash, fanout_icode}},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    Transaction const tx{
        .gas_limit = 1'000'000,
        .value = 1_ether,
        .to = fanout,
    };

    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders =
        to_vec(rlp::encode_list2(rlp::encode_list2(enc_sender)));
    auto const enc_tx = rlp::encode_string2(rlp::encode_transaction(tx));
    auto const rlp_calls = to_vec(rlp::encode_list2(rlp::encode_list2(enc_tx)));

    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
        .timestamp = fork_timestamp - 2};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto const simulate = [&]() -> int {
        if (::setenv(
                "MONAD_DEVNET_FORK_TS",
                std::to_string(fork_timestamp).c_str(),
                1) != 0) {
            return 1;
        }
        auto *executor = create_executor(dbname.string());
        // The contexts outlive the executor, whose fiber can still be inside
        // complete_callback after f.get() returns.
        callback_context fits_ctx;
        callback_context over_ctx;
        auto const run = [&](size_t const max_size, callback_context &ctx) {
            auto *const so = monad_state_override_vec_create(1);
            auto *const bo = monad_block_override_vec_create(1);
            boost::fibers::future<void> f = ctx.promise.get_future();
            monad_eth_simulate_config const config{
                .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
                .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
                .gas_limit = simulate_gas_limit,
                .max_blocks = simulate_max_blocks,
                .max_output_size = max_size,
                .validation = true,
                .emit_native_transfer_logs = true};
            monad_executor_eth_simulate_submit(
                executor,
                &config,
                to_byte_view(rlp_senders),
                to_byte_view(rlp_calls),
                255,
                to_byte_view(rlp_header),
                to_byte_view(rlp_block_id),
                to_byte_view(rlp_finalized_id),
                so,
                bo,
                complete_callback,
                (void *)&ctx);
            f.get();
            size_t logs = 0;
            if (ctx.result->status_code ==
                std::to_underlying(CallStatus::Success)) {
                nlohmann::json const output = nlohmann::json::from_cbor(
                    ctx.result->encoded_trace,
                    ctx.result->encoded_trace + ctx.result->encoded_trace_len);
                logs = output[0]["calls"][0]["logs"].size();
            }
            std::tuple result{
                ctx.result->status_code,
                std::string{ctx.result->message ? ctx.result->message : ""},
                logs};
            monad_block_override_vec_destroy(bo);
            monad_state_override_vec_destroy(so);
            return result;
        };

        int const code = [&] {
            auto const [fits_status, fits_message, fits_logs] =
                run(6230, fits_ctx);
            if (fits_status != std::to_underlying(CallStatus::Success) ||
                fits_logs != 9) {
                return 2;
            }
            auto const [over_status, over_message, over_logs] =
                run(6229, over_ctx);
            if (over_status != std::to_underlying(CallStatus::InternalError) ||
                over_message != "output size exceeds maximum allowed size") {
                return 3;
            }
            return 0;
        }();

        monad_executor_destroy(executor);
        return code;
    };

    GTEST_FLAG_SET(death_test_style, "threadsafe");
    EXPECT_EXIT(
        ({
            int const code = simulate();
            std::filesystem::remove(dbname);
            ::_exit(code);
        }),
        ::testing::ExitedWithCode(0),
        "");
}

// Test time travelling
TYPED_TEST(EthCallEncodingFixture, eth_simulate_v1_time_travel)
{
    using namespace monad::vm::utils;

    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address time_contract =
        0x00000000000000000000000000000000000051c0_address;

    auto const eb =
        evm_as::latest().sload(0).timestamp().gt().push0().mstore().return_(
            0, 32);
    std::vector<uint8_t> bytecode{};
    ASSERT_TRUE(evm_as::validate(eb));
    evm_as::compile(eb, bytecode);
    byte_string_view const code{bytecode.data(), bytecode.size()};
    auto const code_hash = to_bytes(keccak256(code));
    auto const icode = vm::make_shared_intercode(code);

    bytes32_t const unlock_time = store_be_as<bytes32_t>(uint256_t{512});

    commit_sequential(
        this->tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {time_contract,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0, .code_hash = code_hash, .nonce = 0}},
                 .storage = {{bytes32_t{}, {bytes32_t{}, unlock_time}}}}}},
        Code{
            {code_hash, icode},
        },
        BlockHeader{.number = 0, .timestamp = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(
            this->tdb, {}, {}, BlockHeader{.number = i, .timestamp = i});
    }

    auto *executor = create_executor(this->dbname.string());

    Transaction const tx{
        .gas_limit = 200'000'000,
        .to = time_contract,
    };

    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_sender), rlp::encode_list2(enc_sender)));

    auto const enc_tx = rlp::encode_string2(rlp::encode_transaction(tx));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_tx), rlp::encode_list2(enc_tx)));

    BlockHeader const header{.number = 255, .gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *const so = monad_state_override_vec_create(2);
    auto *const bo = monad_block_override_vec_create(2);
    set_block_override_time_at(bo, 1, 513); // time travel to after unlock_time

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    monad_eth_simulate_config const config{
        .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
        .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
        .gas_limit = simulate_gas_limit,
        .max_blocks = simulate_max_blocks,
        .max_output_size = simulate_max_output_size,
        .validation = true,
        .emit_native_transfer_logs = true};
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        255,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so,
        bo,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 2);
    ASSERT_EQ(output[0]["calls"].size(), 1);
    EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");
    EXPECT_EQ(
        output[0]["calls"][0]["returnData"],
        "0x0000000000000000000000000000000000000000000000000000000000000000");

    ASSERT_EQ(output[1]["calls"].size(), 1);
    EXPECT_EQ(output[1]["calls"][0]["status"], "0x1");
    EXPECT_EQ(
        output[1]["calls"][0]["returnData"],
        "0x0000000000000000000000000000000000000000000000000000000000000001");

    monad_block_override_vec_destroy(bo);
    monad_state_override_vec_destroy(so);
    monad_executor_destroy(executor);
}

// This test checks that when we read the blockhash of real and simulated blocks
// during an eth_simulateV1 call.
TEST_F(EthCallFixture, eth_simulate_v1_blockhash_reads)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address blockhash_contract =
        0x000000000000000000000000000000000000b10c_address;

    using namespace monad::vm::utils;
    auto const eb = evm_as::latest()
                        .push(1)
                        .number()
                        .sub()
                        .blockhash()
                        .push(0)
                        .mstore()
                        .push(32)
                        .push(0)
                        .return_();

    ASSERT_TRUE(evm_as::validate(eb));

    std::vector<uint8_t> code{};
    evm_as::compile(eb, code);
    byte_string_view const code_view{code.data(), code.size()};
    auto const code_hash = to_bytes(keccak256(code_view));
    auto const icode = vm::make_shared_intercode(code_view);

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {blockhash_contract,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0, .code_hash = code_hash, .nonce = 0}}}}},
        Code{{code_hash, icode}},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    Transaction const tx{
        .gas_limit = 200'000'000,
        .to = blockhash_contract,
    };

    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_sender),
        rlp::encode_list2(enc_sender),
        rlp::encode_list2(enc_sender)));

    auto const enc_tx = rlp::encode_string2(rlp::encode_transaction(tx));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_tx),
        rlp::encode_list2(enc_tx),
        rlp::encode_list2(enc_tx)));

    BlockHeader const header{.number = 255, .gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *const so = monad_state_override_vec_create(3);
    auto *const bo = monad_block_override_vec_create(3);
    set_block_override_number_at(bo, 2, 511); // forces synthetic blocks

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        255,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so,
        bo,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    // Check the first two user-defined blocks.
    ASSERT_EQ(output.size(), 256);
    ASSERT_EQ(output[0]["calls"].size(), 1);
    EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");

    BlockHeader const finalized_header = tdb.read_eth_header();
    ASSERT_EQ(finalized_header.number, 255);
    auto const expected_base_hash = std::format(
        "0x{}",
        to_hex(
            to_bytes(keccak256(rlp::encode_block_header(finalized_header)))));
    EXPECT_EQ(output[0]["parentHash"], expected_base_hash);
    EXPECT_EQ(output[0]["calls"][0]["returnData"], expected_base_hash);

    ASSERT_EQ(output[1]["calls"].size(), 1);
    EXPECT_EQ(output[1]["calls"][0]["status"], "0x1");
    EXPECT_EQ(output[1]["parentHash"], output[0]["hash"]);
    EXPECT_EQ(output[1]["calls"][0]["returnData"], output[0]["hash"]);
    EXPECT_NE(output[1]["hash"], output[0]["hash"]);

    // Check the synthetic blocks
    for (size_t i = 2; i < output.size() - 1; ++i) {
        ASSERT_EQ(output[i]["calls"].size(), 0);
        EXPECT_EQ(output[i]["parentHash"], output[i - 1]["hash"]);
        EXPECT_NE(output[i]["hash"], output[i - 1]["hash"]);
    }

    // Check the last user-defined block
    ASSERT_EQ(output[output.size() - 1]["calls"].size(), 1);
    EXPECT_EQ(output[output.size() - 1]["calls"][0]["status"], "0x1");
    EXPECT_EQ(
        output[output.size() - 1]["parentHash"],
        output[output.size() - 2]["hash"]);
    EXPECT_EQ(
        output[output.size() - 1]["calls"][0]["returnData"],
        output[output.size() - 2]["hash"]);
    EXPECT_NE(
        output[output.size() - 1]["hash"], output[output.size() - 2]["hash"]);

    monad_block_override_vec_destroy(bo);
    monad_state_override_vec_destroy(so);
    monad_executor_destroy(executor);
}

// Submits legacy transactions in an eth_simulateV1 call and checks that they
// execute successfully when encoded in mixed envelope formats.
TEST_F(EthCallFixture, eth_simulate_v1_legacy_transactions)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {recipient,
             StateDelta{
                 .account =
                     {std::nullopt, Account{.balance = 0, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    auto *const state_overrides = monad_state_override_vec_create(1);
    auto *const block_overrides = monad_block_override_vec_create(1);

    auto const encoded_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(
        rlp::encode_list2(rlp::encode_list2(encoded_sender, encoded_sender)));

    Transaction const tx0{
        .max_fee_per_gas = 1,
        .gas_limit = 200'000'000,
        .value = uint256_t{1'000},
        .to = recipient,
        .type = TransactionType::legacy,
        .max_priority_fee_per_gas = 0,
    };
    Transaction const tx1{
        .max_fee_per_gas = 1,
        .gas_limit = 200'000'000,
        .value = uint256_t{2'000},
        .to = recipient,
        .type = TransactionType::legacy,
        .max_priority_fee_per_gas = 0,
    };

    auto const encoded_tx0 = rlp::encode_transaction(tx0);
    auto const encoded_tx1 = rlp::encode_string2(rlp::encode_transaction(tx1));
    auto const rlp_calls =
        to_vec(rlp::encode_list2(rlp::encode_list2(encoded_tx0, encoded_tx1)));

    BlockHeader const header{
        .number = 1,
        .gas_limit = 400'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        1,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        state_overrides,
        block_overrides,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 1);
    ASSERT_EQ(output[0]["calls"].size(), 2);
    EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");
    EXPECT_EQ(output[0]["calls"][1]["status"], "0x1");

    auto sender_account = tdb.read_account(sender);
    ASSERT_TRUE(sender_account.has_value());
    EXPECT_EQ(sender_account->balance, 100_ether);

    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

// Submits mixed typed transactions in an eth_simulateV1 call and checks that
// type-1 (EIP-2930) and type-2 (EIP-1559) both execute successfully.
TEST_F(EthCallFixture, eth_simulate_v1_typed_transactions_2930_and_1559)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {recipient,
             StateDelta{
                 .account =
                     {std::nullopt, Account{.balance = 0, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    auto *const state_overrides = monad_state_override_vec_create(1);
    auto *const block_overrides = monad_block_override_vec_create(1);

    auto const encoded_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(
        rlp::encode_list2(rlp::encode_list2(encoded_sender, encoded_sender)));

    Transaction const tx0{
        .sc = {.chain_id = devnet_chain_id},
        .max_fee_per_gas = 1,
        .gas_limit = 200'000'000,
        .value = uint256_t{1'000},
        .to = recipient,
        .type = TransactionType::eip2930,
    };
    Transaction const tx1{
        .sc = {.chain_id = devnet_chain_id},
        .max_fee_per_gas = 1,
        .gas_limit = 200'000'000,
        .value = uint256_t{2'000},
        .to = recipient,
        .type = TransactionType::eip1559,
        .max_priority_fee_per_gas = 0,
    };

    auto const encoded_tx0 = rlp::encode_string2(rlp::encode_transaction(tx0));
    auto const encoded_tx1 = rlp::encode_string2(rlp::encode_transaction(tx1));
    auto const rlp_calls =
        to_vec(rlp::encode_list2(rlp::encode_list2(encoded_tx0, encoded_tx1)));

    BlockHeader const header{
        .number = 1,
        .gas_limit = 400'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        1,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        state_overrides,
        block_overrides,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 1);
    ASSERT_EQ(output[0]["calls"].size(), 2);
    EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");
    EXPECT_EQ(output[0]["calls"][1]["status"], "0x1");

    auto sender_account = tdb.read_account(sender);
    ASSERT_TRUE(sender_account.has_value());
    EXPECT_EQ(sender_account->balance, 100_ether);

    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

// Submits an EIP-7702 encoded transaction in an eth_simulateV1 call and
// checks that it executes successfully.
TEST_F(EthCallFixture, eth_simulate_v1_typed_transaction_7702)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {recipient,
             StateDelta{
                 .account =
                     {std::nullopt, Account{.balance = 0, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    auto *const state_overrides = monad_state_override_vec_create(1);
    auto *const block_overrides = monad_block_override_vec_create(1);

    auto const encoded_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders =
        to_vec(rlp::encode_list2(rlp::encode_list2(encoded_sender)));

    AuthorizationEntry const auth_for_sender{
        .sc =
            {
                .signature =
                    {
                        .r =
                            from_string<uint256_t>("200243422738954192737895577"
                                                   "305537705175585899164895777"
                                                   "58020700015851504969560"),
                        .s =
                            from_string<uint256_t>("530584326759386138899955455"
                                                   "622746682303141934549216843"
                                                   "63060655866328293077815"),
                        .y_parity = 0,
                    },
                .chain_id = uint256_t{20143},
            },
        .address = 0xdeadbeef00000000000000000000000000000000_address,
        .nonce = 0,
    };

    Transaction const tx{
        .sc = {.chain_id = devnet_chain_id},
        .max_fee_per_gas = 1,
        .gas_limit = 200'000'000,
        .value = uint256_t{1'000},
        .to = recipient,
        .type = TransactionType::eip7702,
        .max_priority_fee_per_gas = 0,
        .authorization_list = {auth_for_sender},
    };

    auto const encoded_tx = rlp::encode_string2(rlp::encode_transaction(tx));
    auto const rlp_calls =
        to_vec(rlp::encode_list2(rlp::encode_list2(encoded_tx)));

    BlockHeader const header{
        .number = 1,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        1,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        state_overrides,
        block_overrides,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 1);
    ASSERT_EQ(output[0]["calls"].size(), 1);
    EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");

    auto sender_account = tdb.read_account(sender);
    ASSERT_TRUE(sender_account.has_value());
    EXPECT_EQ(sender_account->balance, 100_ether);

    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

// Submits one simulated block containing one transaction in each currently
// supported format: legacy, EIP-2930, EIP-1559, and EIP-7702.
TEST_F(EthCallFixture, eth_simulate_v1_all_transaction_formats_single_block)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {recipient,
             StateDelta{
                 .account =
                     {std::nullopt, Account{.balance = 0, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    auto *const state_overrides = monad_state_override_vec_create(1);
    auto *const block_overrides = monad_block_override_vec_create(1);

    auto const encoded_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(rlp::encode_list2(
        encoded_sender, encoded_sender, encoded_sender, encoded_sender)));

    AuthorizationEntry const auth_for_sender{
        .sc =
            {
                .signature =
                    {
                        .r =
                            from_string<uint256_t>("200243422738954192737895577"
                                                   "305537705175585899164895777"
                                                   "58020700015851504969560"),
                        .s =
                            from_string<uint256_t>("530584326759386138899955455"
                                                   "622746682303141934549216843"
                                                   "63060655866328293077815"),
                        .y_parity = 0,
                    },
                .chain_id = uint256_t{20143},
            },
        .address = 0xdeadbeef00000000000000000000000000000000_address,
        .nonce = 0,
    };

    Transaction const tx_legacy{
        .max_fee_per_gas = 1,
        .gas_limit = 200'000'000,
        .value = uint256_t{1'000},
        .to = recipient,
        .type = TransactionType::legacy,
        .max_priority_fee_per_gas = 0,
    };
    Transaction const tx_2930{
        .sc = {.chain_id = devnet_chain_id},
        .max_fee_per_gas = 1,
        .gas_limit = 200'000'000,
        .value = uint256_t{2'000},
        .to = recipient,
        .type = TransactionType::eip2930,
    };
    Transaction const tx_1559{
        .sc = {.chain_id = devnet_chain_id},
        .max_fee_per_gas = 1,
        .gas_limit = 200'000'000,
        .value = uint256_t{3'000},
        .to = recipient,
        .type = TransactionType::eip1559,
        .max_priority_fee_per_gas = 0,
    };
    Transaction const tx_7702{
        .sc = {.chain_id = devnet_chain_id},
        .max_fee_per_gas = 1,
        .gas_limit = 200'000'000,
        .value = uint256_t{4'000},
        .to = recipient,
        .type = TransactionType::eip7702,
        .max_priority_fee_per_gas = 0,
        .authorization_list = {auth_for_sender},
    };

    auto const encoded_tx_legacy = rlp::encode_transaction(tx_legacy);
    auto const encoded_tx_2930 =
        rlp::encode_string2(rlp::encode_transaction(tx_2930));
    auto const encoded_tx_1559 =
        rlp::encode_string2(rlp::encode_transaction(tx_1559));
    auto const encoded_tx_7702 =
        rlp::encode_string2(rlp::encode_transaction(tx_7702));
    auto const rlp_calls = to_vec(rlp::encode_list2(rlp::encode_list2(
        encoded_tx_legacy, encoded_tx_2930, encoded_tx_1559, encoded_tx_7702)));

    BlockHeader const header{
        .number = 1,
        .gas_limit = 800'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        1,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        state_overrides,
        block_overrides,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 1);
    ASSERT_EQ(output[0]["calls"].size(), 4);
    EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");
    EXPECT_EQ(output[0]["calls"][1]["status"], "0x1");
    EXPECT_EQ(output[0]["calls"][2]["status"], "0x1");
    EXPECT_EQ(output[0]["calls"][3]["status"], "0x1");

    auto sender_account = tdb.read_account(sender);
    ASSERT_TRUE(sender_account.has_value());
    EXPECT_EQ(sender_account->balance, 100_ether);

    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

// Submits mixed typed transactions in an eth_simulateV1 call across two
// simulated blocks and checks that type-1 and type-2 both execute
// successfully.
TEST_F(
    EthCallFixture,
    eth_simulate_v1_typed_transactions_2930_and_1559_across_blocks)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {recipient,
             StateDelta{
                 .account =
                     {std::nullopt, Account{.balance = 0, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    auto *const state_overrides = monad_state_override_vec_create(2);
    auto *const block_overrides = monad_block_override_vec_create(2);

    auto const encoded_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(encoded_sender), rlp::encode_list2(encoded_sender)));

    Transaction const tx0{
        .sc = {.chain_id = devnet_chain_id},
        .max_fee_per_gas = 1,
        .gas_limit = 200'000'000,
        .value = uint256_t{1'000},
        .to = recipient,
        .type = TransactionType::eip2930,
    };
    Transaction const tx1{
        .sc = {.chain_id = devnet_chain_id},
        .max_fee_per_gas = 1,
        .gas_limit = 200'000'000,
        .value = uint256_t{2'000},
        .to = recipient,
        .type = TransactionType::eip1559,
        .max_priority_fee_per_gas = 0,
    };

    auto const encoded_tx0 = rlp::encode_string2(rlp::encode_transaction(tx0));
    auto const encoded_tx1 = rlp::encode_string2(rlp::encode_transaction(tx1));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(encoded_tx0), rlp::encode_list2(encoded_tx1)));

    BlockHeader const header{
        .number = 1,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        1,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        state_overrides,
        block_overrides,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 2);
    ASSERT_EQ(output[0]["calls"].size(), 1);
    ASSERT_EQ(output[1]["calls"].size(), 1);
    EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");
    EXPECT_EQ(output[1]["calls"][0]["status"], "0x1");

    auto sender_account = tdb.read_account(sender);
    ASSERT_TRUE(sender_account.has_value());
    EXPECT_EQ(sender_account->balance, 100_ether);

    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_gas_limit_enforcement)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address burner =
        0x00000000000000000000000000000000feedface_address;

    // INVALID opcode. Executing this contract consumes the entire tx gas
    // budget, making per-block gas usage deterministic.
    auto const burner_code = 0xfe_bytes;
    auto const burner_code_hash = to_bytes(keccak256(burner_code));
    auto const burner_icode = monad::vm::make_shared_intercode(burner_code);

    commit_sequential(
        tdb,
        StateDeltas(
            {{sender,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = std::numeric_limits<uint256_t>::max(),
                           .nonce = 0}}}},
             {burner,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0, .code_hash = burner_code_hash}}}}}),
        Code{{burner_code_hash, burner_icode}},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    auto *const state_override = monad_state_override_vec_create(3);
    auto *const block_override = monad_block_override_vec_create(3);

    // total_gas_limit = 2^64 - 1
    uint64_t const total_gas_limit = std::numeric_limits<uint64_t>::max() - 1;

    auto const encoded_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(encoded_sender),
        rlp::encode_list2(encoded_sender),
        rlp::encode_list2(encoded_sender)));

    // Keep gas within int64_t so tx context conversion remains defined.
    static constexpr uint64_t TX_GAS_LIMIT =
        static_cast<uint64_t>(std::numeric_limits<int64_t>::max());
    Transaction const tx{
        .gas_limit = TX_GAS_LIMIT,
        .value = 0,
        .to = burner,
    };

    auto const encoded_tx = rlp::encode_string2(rlp::encode_transaction(tx));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(encoded_tx),
        rlp::encode_list2(encoded_tx),
        rlp::encode_list2(encoded_tx)));

    // Header for the base block (block 1).
    BlockHeader const header{
        .number = 1,
        .gas_limit = TX_GAS_LIMIT,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    monad_eth_simulate_config const config{
        .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
        .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
        .gas_limit = total_gas_limit,
        .max_blocks = simulate_max_blocks,
        .max_output_size = simulate_max_output_size,
        .validation = true,
        .emit_native_transfer_logs = false};
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        1, // block_number
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        state_override,
        block_override,
        complete_callback,
        (void *)&ctx);
    f.get();

    // This simulation should exceed `total_gas_limit` after cumulative gas
    // accounting overflows the 64-bit boundary, and must be rejected.
    EXPECT_EQ(
        ctx.result->status_code, std::to_underlying(CallStatus::InternalError));
    ASSERT_NE(ctx.result->message, nullptr);
    EXPECT_STREQ(ctx.result->message, "gas limit exceeded");

    monad_block_override_vec_destroy(block_override);
    monad_state_override_vec_destroy(state_override);
    monad_executor_destroy(executor);
}

// Tests that withdrawals are rejected on Monad.
TEST_F(EthCallFixture, eth_simulate_v1_simple_transfer_withdrawals_monad)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;

    commit_sequential(
        tdb,
        StateDeltas(
            {{sender,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = uint256_t{1'000'000}, .nonce = 0}}}},
             {recipient,
              StateDelta{
                  .account =
                      {std::nullopt, Account{.balance = 0, .nonce = 0}}}}}),
        {},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    auto *const state_override = monad_state_override_vec_create(1);
    auto *const block_override = monad_block_override_vec_create(1);
    // Add a withdrawal.
    add_block_override_withdrawal_at(
        block_override, 0, 0, 0, 100, recipient.bytes, sizeof(recipient.bytes));

    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));

    // A simple transfer
    Transaction const tx{
        .gas_limit = 200'000'000,
        .value = uint256_t{1'000},
        .to = recipient,
    };
    auto const encoded_tx = rlp::encode_transaction(tx);
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_string2(byte_string_view(encoded_tx)))));

    // Header for the base block (block 256).
    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    // Must be configured for Monad.
    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        255, // block_number
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        state_override,
        block_override,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(
        ctx.result->status_code, std::to_underlying(CallStatus::InternalError));
    ASSERT_NE(ctx.result->message, nullptr);
    EXPECT_STREQ(ctx.result->message, "Withdrawals are not supported on Monad");

    // Simulation should not affect the actual state, so the sender's balance
    // should remain unchanged.
    auto sender_account = tdb.read_account(sender);
    ASSERT_TRUE(sender_account.has_value());
    EXPECT_EQ(sender_account->balance, uint256_t{1'000'000});

    monad_block_override_vec_destroy(block_override);
    monad_state_override_vec_destroy(state_override);
    monad_executor_destroy(executor);
}

// Tests that failure to apply state overrides fails gracefully.
TEST_F(EthCallFixture, eth_simulate_v1_state_override_graceful_failure)
{
    static constexpr Address contract =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address sender =
        0x00000000000000000000000000000000feedface_address;

    // Idea: We deploy a simple contract that does an SSTORE, then we call it
    // such that it mutates the `BlockState` object held by the eth_simulate_v1
    // context. Subsequently, we call the same contract again with a state
    // override for the mutated field, which causes `block_state.can_merge` to
    // fail because the override is incompatible with the mutated state.
    // NOTE(dhil): This simulation pattern should probably be allowed, but for
    // now we just want to check that it fails gracefully with a clear error
    // message.

    // The SSTORE contract.
    using namespace monad::vm::utils;
    auto const store_eb = evm_as::latest().sstore(0, 1).stop();
    ASSERT_TRUE(evm_as::validate(store_eb));
    std::vector<uint8_t> code{};
    evm_as::compile(store_eb, code);
    byte_string const store_contract{code.data(), code.size()};
    bytes32_t const store_contract_hash = to_bytes(keccak256(store_contract));
    vm::SharedIntercode const store_icode =
        vm::make_shared_intercode(store_contract);

    commit_sequential(
        tdb,
        StateDeltas{
            {contract,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = uint256_t{1'000'000},
                          .code_hash = store_contract_hash,
                          .nonce = 0}}}},
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 1'000'000, .nonce = 0}}}}},
        Code{{store_contract_hash, store_icode}},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());

    auto *const state_override = monad_state_override_vec_create(2);
    auto *const block_override = monad_block_override_vec_create(2);

    // The state override for the second call.
    bytes32_t const override_key = 0x00_bytes32;
    bytes32_t const override_value =
        0x00000000000000000000000000000000000000000000000000000000000000FF_bytes32;

    add_override_address_at(
        state_override, 1, contract.bytes, sizeof(contract.bytes));
    set_override_state_at(
        state_override,
        1,
        contract.bytes,
        sizeof(contract.bytes),
        override_key.bytes,
        sizeof(override_key.bytes),
        override_value.bytes,
        sizeof(override_value.bytes));

    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender))),
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));

    // The call transaction
    Transaction const call_tx{
        .gas_limit = 200'000'000,
        .to = contract,
    };
    auto const encoded_call_tx = rlp::encode_transaction(call_tx);
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(
            rlp::encode_string2(byte_string_view(encoded_call_tx))),
        rlp::encode_list2(
            rlp::encode_string2(byte_string_view(encoded_call_tx)))));

    // Header for the base block (block 256).
    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    // Must be configured for Monad.
    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        255, // block_number
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        state_override,
        block_override,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(
        ctx.result->status_code, std::to_underlying(CallStatus::InternalError));
    ASSERT_NE(ctx.result->message, nullptr);
    EXPECT_STREQ(ctx.result->message, "failed to apply state override");

    monad_block_override_vec_destroy(block_override);
    monad_state_override_vec_destroy(state_override);
    monad_executor_destroy(executor);
}

// Regression test: a transaction whose RLP string wrapper contains trailing
// bytes after the encoded transaction payload causes
// decode_eth_simulate_transaction to return `InputTooLong`.
// monad_executor_eth_simulate_submit asserts that decoding succeeds, so
// passing such input must trigger that assertion.
TEST_F(EthCallFixture, eth_simulate_v1_transaction_input_too_long_causes_death)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;

    auto *const state_override = monad_state_override_vec_create(1);
    auto *const block_override = monad_block_override_vec_create(1);

    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));

    // Encode a valid legacy transaction wrapped as an RLP string, then append
    // one trailing byte inside the string payload. When
    // decode_eth_simulate_transaction decodes the transaction, it consumes the
    // transaction bytes but finds one byte still remaining in tx_payload,
    // which causes it to return `InputTooLong`.
    Transaction const tx{
        .gas_limit = 21'000,
        .to = sender,
    };
    auto encoded_tx_with_trailing = rlp::encode_transaction(tx);
    encoded_tx_with_trailing.push_back(0x00);
    auto const rlp_calls = to_vec(rlp::encode_list2(rlp::encode_list2(
        rlp::encode_string2(byte_string_view(encoded_tx_with_trailing)))));

    BlockHeader const header{.number = 1, .gas_limit = 21'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    // NOTE(dhil): This trick is a bit naughty. We expect to trigger a
    // MONAD_ASSERT, which fires before the executor pointer is ever
    // dereferenced, therefore it suffices to pass a non-null sentinel.
    auto *const sentinel_executor =
        reinterpret_cast<struct monad_executor *>(uintptr_t{1});

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    EXPECT_DEATH(
        monad_executor_eth_simulate_submit(
            sentinel_executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            1,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            state_override,
            block_override,
            nullptr,
            nullptr),
        "maybe_txns\\.has_value\\(\\)"); // Pattern match on the expected
                                         // assertion failure message.

    monad_block_override_vec_destroy(block_override);
    monad_state_override_vec_destroy(state_override);
}

// The EIP-4788 implementation expects beacon roots to be present in headers.
TEST_F(EthCallFixture, eth_simulate_v1_beacon_roots)
{
    static constexpr Address sender =
        0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266_address;
    static constexpr Address beacon_roots =
        0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02_address;

    bytes32_t one_wei{};
    one_wei.bytes[31] = 1;

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = uint256_t{1'000'000}, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());
    auto *const state_overrides = monad_state_override_vec_create(1);
    auto *const block_overrides = monad_block_override_vec_create(1);

    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));

    Transaction const tx{
        .sc = {.chain_id = devnet_chain_id},
        .max_fee_per_gas = 1,
        .gas_limit = 21'000,
        .value = 0,
        .to = sender,
        .type = TransactionType::eip1559,
        .max_priority_fee_per_gas = 0,
    };
    auto const encoded_tx = rlp::encode_transaction(tx);
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_string2(byte_string_view(encoded_tx)))));

    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto submit_simulation = [&](callback_context &ctx) {
        boost::fibers::future<void> f = ctx.promise.get_future();

        auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            255,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            state_overrides,
            block_overrides,
            complete_callback,
            (void *)&ctx);

        f.get();
    };

    // Baseline sanity check: no override, call succeeds.
    callback_context baseline_ctx;
    submit_simulation(baseline_ctx);
    ASSERT_EQ(
        baseline_ctx.result->status_code,
        std::to_underlying(CallStatus::Success));

    // Inject an account on the beacon-roots address.
    add_override_address_at(
        state_overrides, 0, beacon_roots.bytes, sizeof(beacon_roots.bytes));
    set_override_balance_at(
        state_overrides,
        0,
        beacon_roots.bytes,
        sizeof(beacon_roots.bytes),
        one_wei.bytes,
        sizeof(one_wei.bytes));

    callback_context overridden_ctx;
    submit_simulation(overridden_ctx);

    ASSERT_EQ(
        overridden_ctx.result->status_code,
        std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(overridden_ctx.result->encoded_trace_len > 0);
    nlohmann::json output = nlohmann::json::from_cbor(
        overridden_ctx.result->encoded_trace,
        overridden_ctx.result->encoded_trace +
            overridden_ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 1);
    ASSERT_EQ(output[0]["calls"].size(), 1);
    EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");

    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_block_history_state_override)
{
    static constexpr uint64_t base_block_number = 255;
    static constexpr Address sender =
        0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266_address;

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = uint256_t{1'000'000}, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});

    for (uint64_t i = 1; i <= base_block_number; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());
    auto *const state_overrides = monad_state_override_vec_create(1);
    auto *const block_overrides = monad_block_override_vec_create(1);

    uint8_t const code = 0;
    bytes32_t const base = store_be_as<bytes32_t>(uint256_t{base_block_number});
    bytes32_t const slot_value =
        0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee_bytes32;

    add_override_address_at(
        state_overrides,
        0,
        BLOCK_HISTORY_ADDRESS.bytes,
        sizeof(BLOCK_HISTORY_ADDRESS.bytes));
    set_override_code_at(
        state_overrides,
        0,
        BLOCK_HISTORY_ADDRESS.bytes,
        sizeof(BLOCK_HISTORY_ADDRESS.bytes),
        &code,
        0);
    set_override_nonce_at(
        state_overrides,
        0,
        BLOCK_HISTORY_ADDRESS.bytes,
        sizeof(BLOCK_HISTORY_ADDRESS.bytes),
        0);
    set_override_state_diff_at(
        state_overrides,
        0,
        BLOCK_HISTORY_ADDRESS.bytes,
        sizeof(BLOCK_HISTORY_ADDRESS.bytes),
        base.bytes,
        sizeof(base.bytes),
        slot_value.bytes,
        sizeof(slot_value.bytes));

    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 200'000'000,
        .to = BLOCK_HISTORY_ADDRESS,
        .type = TransactionType::eip1559,
        .max_priority_fee_per_gas = 0,
    };
    auto const encoded_tx = rlp::encode_transaction(tx);
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_string2(byte_string_view(encoded_tx)))));

    BlockHeader const header{
        .number = base_block_number,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        base_block_number,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        state_overrides,
        block_overrides,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(
        ctx.result->status_code, std::to_underlying(CallStatus::InternalError));
    ASSERT_NE(ctx.result->message, nullptr);
    EXPECT_STREQ(ctx.result->message, "block state cannot be merged");

    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_deploy_over_storage_override)
{
    using namespace monad::vm::utils;

    static constexpr uint64_t base_block_number = 255;
    static constexpr Address sender =
        0x1111111111111111111111111111111111111111_address;
    Address const contract_address = create_contract_address(sender, 0);

    auto const init_eb = evm_as::latest().sstore(0, 2).stop();
    ASSERT_TRUE(evm_as::validate(init_eb));
    std::vector<uint8_t> init_code;
    evm_as::compile(init_eb, init_code);

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});
    for (uint64_t i = 1; i <= base_block_number; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    auto *executor = create_executor(dbname.string());
    auto *const state_overrides = monad_state_override_vec_create(1);
    auto *const block_overrides = monad_block_override_vec_create(1);

    bytes32_t const storage_key = store_be_as<bytes32_t>(uint256_t{0});
    bytes32_t const storage_value = store_be_as<bytes32_t>(uint256_t{1});
    add_override_address_at(
        state_overrides,
        0,
        contract_address.bytes,
        sizeof(contract_address.bytes));
    set_override_state_diff_at(
        state_overrides,
        0,
        contract_address.bytes,
        sizeof(contract_address.bytes),
        storage_key.bytes,
        sizeof(storage_key.bytes),
        storage_value.bytes,
        sizeof(storage_value.bytes));

    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));

    Transaction const tx{
        .sc = {.chain_id = devnet_chain_id},
        .max_fee_per_gas = 1,
        .gas_limit = 200'000'000,
        .to = std::nullopt,
        .type = TransactionType::eip1559,
        .data = byte_string{init_code.data(), init_code.size()},
        .max_priority_fee_per_gas = 0,
    };
    auto const encoded_tx = rlp::encode_transaction(tx);
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_string2(byte_string_view(encoded_tx)))));

    BlockHeader const header{
        .number = base_block_number,
        .gas_limit = 200'000'000,
    };
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        base_block_number,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        state_overrides,
        block_overrides,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(
        ctx.result->status_code, std::to_underlying(CallStatus::InternalError));
    ASSERT_NE(ctx.result->message, nullptr);
    EXPECT_STREQ(ctx.result->message, "block state cannot be merged");

    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

// This tests check that the response size limit is enforced. It does this by
// submitting a request that spins up multiple parallel calls to the same
// contract that returns a large amount of data.
TEST_F(EthCallFixture, eth_simulate_v1_output_size_enforcement)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address contract =
        0x00000000000000000000000000000000feedface_address;
    static constexpr size_t parallel_calls = 10;
    static constexpr size_t return_data_size = 8'000'000;

    std::vector<Address> senders;
    senders.reserve(parallel_calls);
    StateDeltas funded_senders;
    for (size_t index = 0; index < parallel_calls; ++index) {
        auto call_sender = sender;
        call_sender.bytes[19] = static_cast<uint8_t>(index);
        senders.push_back(call_sender);
        funded_senders.emplace(
            call_sender,
            StateDelta{
                .account = {
                    std::nullopt,
                    Account{
                        .balance = std::numeric_limits<uint256_t>::max(),
                        .nonce = 0}}});
    }
    commit_sequential(tdb, funded_senders, {}, BlockHeader{.number = 0});

    for (uint64_t i = 1; i < 256; ++i) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = i});
    }

    using namespace monad::vm::utils;
    auto const return_bytecode =
        // Returns 8 MB worth of zeroes, which becomes part of the trace
        // output.
        evm_as::latest().push(return_data_size).push0().return_();
    ASSERT_TRUE(evm_as::validate(return_bytecode));
    std::vector<uint8_t> code{};
    evm_as::compile(return_bytecode, code);

    auto *executor = create_executor(dbname.string());

    auto *const state_override = monad_state_override_vec_create(1);
    auto *const block_override = monad_block_override_vec_create(1);

    add_override_address_at(
        state_override, 0, contract.bytes, sizeof(contract.bytes));
    set_override_code_at(
        state_override,
        0,
        contract.bytes,
        sizeof(contract.bytes),
        code.data(),
        code.size());
    for (auto const &call_sender : senders) {
        add_override_address_at(
            state_override, 0, call_sender.bytes, sizeof(call_sender.bytes));
    }

    auto const encode_rlp_list =
        [](std::vector<byte_string> const &items) -> byte_string {
        byte_string payload;
        for (auto const &item : items) {
            payload += item;
        }
        return rlp::encode_list2(payload);
    };

    std::vector<byte_string> encoded_senders{};
    encoded_senders.reserve(parallel_calls);
    for (auto const &call_sender : senders) {
        encoded_senders.push_back(
            rlp::encode_address(std::make_optional(call_sender)));
    }
    auto const rlp_senders = to_vec(encode_rlp_list(
        std::vector<byte_string>{encode_rlp_list(encoded_senders)}));

    Transaction const tx{
        .gas_limit = 200'000'000,
        .to = contract,
    };
    auto const encoded_call =
        rlp::encode_string2(byte_string_view(rlp::encode_transaction(tx)));
    std::vector<byte_string> encoded_calls{};
    encoded_calls.reserve(parallel_calls);
    for (size_t i = 0; i < parallel_calls; ++i) {
        encoded_calls.push_back(encoded_call);
    }
    auto const rlp_calls = to_vec(encode_rlp_list(
        std::vector<byte_string>{encode_rlp_list(encoded_calls)}));

    BlockHeader const header{
        .number = 255,
        .gas_limit = 200'000'000ULL * parallel_calls,
    };

    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    // First submit the request with virtually unbounded resources.
    struct callback_context no_limit_ctx;
    {
        boost::fibers::future<void> f = no_limit_ctx.promise.get_future();

        monad_eth_simulate_config const config{
            .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
            .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            // Virtually unlimited.
            .max_output_size = std::numeric_limits<size_t>::max(),
            .validation = true,
            .emit_native_transfer_logs = false};
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            255,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            state_override,
            block_override,
            complete_callback,
            (void *)&no_limit_ctx);
        f.get();
    }

    ASSERT_EQ(
        no_limit_ctx.result->status_code,
        std::to_underlying(CallStatus::Success));
    size_t const actual_cbor_output_size =
        no_limit_ctx.result->encoded_trace_len;

    // Now submit the same request with the actual cbor output size. It should
    // now succeed.
    struct callback_context actual_ctx;
    {
        boost::fibers::future<void> f = actual_ctx.promise.get_future();

        monad_eth_simulate_config const config{
            .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
            .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            .max_output_size = actual_cbor_output_size,
            .validation = true,
            .emit_native_transfer_logs = false};
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            255,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            state_override,
            block_override,
            complete_callback,
            (void *)&actual_ctx);
        f.get();
    }

    ASSERT_EQ(
        actual_ctx.result->status_code,
        std::to_underlying(CallStatus::Success));
    EXPECT_EQ(actual_ctx.result->encoded_trace_len, actual_cbor_output_size);

    // Now submit the same request with a max output size smaller than the
    // actual cbor output size. It should now fail. In particular it should
    // attempt to materialize more call frames than allowed.
    struct callback_context limited_ctx;
    {
        size_t const max_output_size = 1024; // 1 KiB
        EXPECT_LT(max_output_size, actual_cbor_output_size);

        boost::fibers::future<void> f = limited_ctx.promise.get_future();

        monad_eth_simulate_config const config{
            .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
            .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            .max_output_size = max_output_size,
            .validation = true,
            .emit_native_transfer_logs = false};
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            255,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            state_override,
            block_override,
            complete_callback,
            (void *)&limited_ctx);
        f.get();
    }

    ASSERT_EQ(
        limited_ctx.result->status_code,
        std::to_underlying(CallStatus::InternalError));
    ASSERT_STREQ(
        limited_ctx.result->message,
        "call trace size exceeds maximum allowed size");
    ASSERT_EQ(limited_ctx.result->encoded_trace_len, 0);

    // Now submit the same request with an output size limit that is smaller
    // than the expected output size. It should not fail during call tracing,
    // but rather fail when attempting to materialize the output.
    size_t const output_max_size =
        sizeof(nlohmann::json::array_t) +
        parallel_calls * (sizeof(CallFrame) + return_data_size);
    ASSERT_LT(
        padded_max_size(output_max_size),
        2 * parallel_calls * return_data_size);

    struct callback_context output_limited_ctx;
    {
        boost::fibers::future<void> f = output_limited_ctx.promise.get_future();

        monad_eth_simulate_config const config{
            .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
            .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            .max_output_size = output_max_size,
            .validation = true,
            .emit_native_transfer_logs = false};
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            255,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            state_override,
            block_override,
            complete_callback,
            (void *)&output_limited_ctx);
        f.get();
    }

    ASSERT_EQ(
        output_limited_ctx.result->status_code,
        std::to_underlying(CallStatus::InternalError));
    ASSERT_STREQ(
        output_limited_ctx.result->message,
        "output size exceeds maximum allowed size");
    ASSERT_EQ(output_limited_ctx.result->encoded_trace_len, 0);

    Transaction small_tx = tx;
    small_tx.to = sender;
    auto const encoded_small_call = rlp::encode_string2(
        byte_string_view(rlp::encode_transaction(small_tx)));
    std::vector<byte_string> mixed_encoded_calls(
        parallel_calls, encoded_small_call);
    mixed_encoded_calls[parallel_calls / 2] = encoded_call;
    auto const mixed_rlp_calls = to_vec(encode_rlp_list(
        std::vector<byte_string>{encode_rlp_list(mixed_encoded_calls)}));
    auto const shared_rlp_senders = to_vec(encode_rlp_list(
        std::vector<byte_string>{encode_rlp_list(std::vector<byte_string>(
            parallel_calls, encoded_senders.front()))}));
    size_t const mixed_max_size =
        sizeof(nlohmann::json::array_t) + parallel_calls * sizeof(CallFrame);

    struct callback_context mixed_limited_ctx;
    {
        boost::fibers::future<void> f = mixed_limited_ctx.promise.get_future();

        monad_eth_simulate_config const config{
            .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
            .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            .max_output_size = mixed_max_size,
            .validation = true,
            .emit_native_transfer_logs = false};
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(shared_rlp_senders),
            to_byte_view(mixed_rlp_calls),
            255,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            state_override,
            block_override,
            complete_callback,
            (void *)&mixed_limited_ctx);
        f.get();
    }

    ASSERT_EQ(
        mixed_limited_ctx.result->status_code,
        std::to_underlying(CallStatus::InternalError));
    ASSERT_STREQ(
        mixed_limited_ctx.result->message,
        "call trace size exceeds maximum allowed size");
    ASSERT_EQ(mixed_limited_ctx.result->encoded_trace_len, 0);

    monad_block_override_vec_destroy(block_override);
    monad_state_override_vec_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_call_empty_state_override_zeros_storage)
{
    using namespace monad::vm::utils;

    static constexpr Address contract =
        0xcccccccccccccccccccccccccccccccccccccccc_address;

    auto const eb = evm_as::latest()
                        .push0()
                        .sload()
                        .push0()
                        .mstore()
                        .push(32)
                        .push0()
                        .return_();
    ASSERT_TRUE(evm_as::validate(eb));
    std::vector<uint8_t> code{};
    evm_as::compile(eb, code);
    byte_string_view const code_view{code.data(), code.size()};
    auto const code_hash = to_bytes(keccak256(code_view));
    auto const compiled_code = vm::make_shared_intercode(code_view);
    bytes32_t const storage_key{};
    bytes32_t const storage_value = store_be_as<bytes32_t>(uint256_t{1});

    commit_sequential(
        tdb,
        StateDeltas{
            {contract,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = code_hash}},
                 .storage = {{storage_key, {bytes32_t{}, storage_value}}}}}},
        Code{{code_hash, compiled_code}},
        BlockHeader{.number = 0});

    Transaction const tx{.gas_limit = 200'000, .to = contract};
    BlockHeader const header{.number = 0};
    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(Address{})));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();
    add_override_address(
        state_override, contract.bytes, sizeof(contract.bytes));
    set_override_empty_state(
        state_override, contract.bytes, sizeof(contract.bytes));

    callback_context ctx;
    boost::fibers::future<void> future = ctx.promise.get_future();
    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        &ctx,
        NOOP_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    future.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_EQ(ctx.result->output_data_len, sizeof(bytes32_t));
    EXPECT_TRUE(std::ranges::all_of(
        std::span{ctx.result->output_data, ctx.result->output_data_len},
        [](uint8_t const byte) { return byte == 0; }));

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_empty_state_override_zeros_storage)
{
    using namespace monad::vm::utils;

    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address contract =
        0xcccccccccccccccccccccccccccccccccccccccc_address;

    auto const eb = evm_as::latest()
                        .push0()
                        .sload()
                        .push0()
                        .mstore()
                        .push(32)
                        .push0()
                        .return_();
    ASSERT_TRUE(evm_as::validate(eb));
    std::vector<uint8_t> code{};
    evm_as::compile(eb, code);
    byte_string_view const code_view{code.data(), code.size()};
    auto const code_hash = to_bytes(keccak256(code_view));
    auto const compiled_code = vm::make_shared_intercode(code_view);
    bytes32_t const storage_key{};
    bytes32_t const storage_value = store_be_as<bytes32_t>(uint256_t{1});

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 1'000'000, .nonce = 0}}}},
            {contract,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = code_hash}},
                 .storage = {{storage_key, {bytes32_t{}, storage_value}}}}}},
        Code{{code_hash, compiled_code}},
        BlockHeader{.number = 0});

    auto *executor = create_executor(dbname.string());
    auto *state_overrides = monad_state_override_vec_create(1);
    auto *block_overrides = monad_block_override_vec_create(1);
    add_override_address_at(
        state_overrides, 0, contract.bytes, sizeof(contract.bytes));
    set_override_empty_state_at(
        state_overrides, 0, contract.bytes, sizeof(contract.bytes));

    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));
    Transaction const tx{.gas_limit = 200'000, .to = contract};
    auto const encoded_tx = rlp::encode_transaction(tx);
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_string2(byte_string_view(encoded_tx)))));
    BlockHeader const header{.number = 0, .gas_limit = 200'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    callback_context ctx;
    boost::fibers::future<void> future = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        header.number,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        state_overrides,
        block_overrides,
        complete_callback,
        &ctx);
    future.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_GT(ctx.result->encoded_trace_len, 0);
    auto const output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);
    ASSERT_EQ(output.size(), 1);
    ASSERT_EQ(output[0]["calls"].size(), 1);
    EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");
    EXPECT_EQ(
        output[0]["calls"][0]["returnData"],
        "0x0000000000000000000000000000000000000000000000000000000000000000");

    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

// eth_call enforces the call tracer size limit: a trace that fits is
// returned in full, one that does not fails the call with an internal error
// and no trace.
TEST_F(EthCallFixture, eth_call_call_tracer_size_limit)
{
    using namespace monad::vm::utils;

    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address contract =
        0x00000000000000000000000000000000feedface_address;
    static constexpr size_t revert_data_size = 1024 * 1024;

    // revert(0, revert_data_size)
    auto const eb = evm_as::latest().push(revert_data_size).push0().revert();
    ASSERT_TRUE(evm_as::validate(eb));
    std::vector<uint8_t> code{};
    evm_as::compile(eb, code);
    byte_string_view const code_view{code.data(), code.size()};
    auto const code_hash = to_bytes(keccak256(code_view));
    auto const compiled_code = vm::make_shared_intercode(code_view);

    BlockHeader const header{.number = 0};
    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = std::numeric_limits<uint256_t>::max()}}}},
            {contract,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = code_hash}}}}},
        Code{{code_hash, compiled_code}},
        header);

    auto *executor = create_executor(dbname.string());
    auto *state_override = monad_state_override_create();
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(sender)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto const submit = [&](size_t const trace_limit, callback_context &ctx) {
        Transaction const tx{
            .max_fee_per_gas = 1,
            .gas_limit = 9'000'000,
            .to = contract,
        };
        auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
        auto future = ctx.promise.get_future();
        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_header),
            to_byte_view(rlp_sender),
            header.number,
            to_byte_view(rlp_block_id),
            state_override,
            complete_callback,
            &ctx,
            CALL_TRACER,
            trace_limit,
            prestate_tracer_config);
        future.get();
    };

    callback_context fits_ctx;
    callback_context limited_ctx;
    submit(sizeof(CallFrame) + revert_data_size, fits_ctx);
    submit(revert_data_size, limited_ctx);

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);

    ASSERT_EQ(
        fits_ctx.result->status_code, std::to_underlying(CallStatus::Revert));
    EXPECT_EQ(fits_ctx.result->output_data_len, revert_data_size);
    byte_string_view fits_view{
        fits_ctx.result->encoded_trace, fits_ctx.result->encoded_trace_len};
    auto const fits_frames = rlp::decode_call_frames(fits_view);
    ASSERT_TRUE(fits_frames.has_value());
    ASSERT_EQ(fits_frames.value().size(), 1);
    EXPECT_EQ(fits_frames.value().front().output.size(), revert_data_size);

    EXPECT_EQ(
        limited_ctx.result->status_code,
        std::to_underlying(CallStatus::InternalError));
    EXPECT_STREQ(
        limited_ctx.result->message,
        "call trace size exceeds maximum allowed size");
    EXPECT_EQ(limited_ctx.result->encoded_trace_len, 0);
}

// An eth_call that times out in the short pool is retried in the long pool,
// and the retry must keep the prestate tracer's options.
TEST_F(EthCallFixture, eth_call_keeps_prestate_tracer_config_on_retry)
{
    static constexpr uint64_t gas_limit = 9'000'000;

    auto const header = commit_timeout_test_state(*this);

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = gas_limit,
        .to = BOUNDED_LOOP_ADDR,
    };
    auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_sender =
        to_vec(rlp::encode_address(std::make_optional(ADDR_A)));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    // Zero execution budget in the short pool: the call times out there and
    // only completes on its retry in the long pool.
    auto *executor =
        create_executor_with_timeouts(dbname.string(), 0, max_timeout);
    auto *state_override = monad_state_override_create();

    callback_context ctx;
    auto future = ctx.promise.get_future();
    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_header),
        to_byte_view(rlp_sender),
        header.number,
        to_byte_view(rlp_block_id),
        state_override,
        complete_callback,
        &ctx,
        PRESTATE_TRACER,
        call_tracer_max_size,
        {.diff_mode = true});
    future.get();

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));

    // monad charges gas_limit
    auto const sender_balance = std::numeric_limits<uint256_t>::max();
    StateDeltas const expected{
        {ADDR_A,
         StateDelta{
             .account =
                 {Account{.balance = sender_balance},
                  Account{.balance = sender_balance - gas_limit, .nonce = 1}}}},
    };

    BlockState bs{tdb, this->vm};
    State s{bs, Incarnation{0, 0}};
    EXPECT_EQ(
        state_deltas_to_json(expected, s),
        nlohmann::json::from_cbor(
            ctx.result->encoded_trace,
            ctx.result->encoded_trace + ctx.result->encoded_trace_len));
}

namespace
{
    monad_executor *create_executor_without_db()
    {
        monad_executor_pool_config const conf = {
            1, 2, max_timeout, max_timeout, 1000};
        unsigned const tx_exec_num_fibers = 10;
        return monad_executor_create(
            conf, conf, conf, tx_exec_num_fibers, node_lru_max_mem, nullptr);
    }

    // EIP-7002/7251 system contracts, which Ethereum request processing calls
    // from Prague onwards. The empty world has neither.
    constexpr Address withdrawal_request_address =
        0x00000961ef480eb55e80d19ad83579a64c007002_address;
    constexpr Address consolidation_request_address =
        0x0000bbddc7ce488642fb579f8b00f3a590007251_address;

    void set_code_override_at(
        monad_state_override_vec *const so, size_t const index,
        Address const &address, std::vector<uint8_t> const &code)
    {
        add_override_address_at(
            so, index, address.bytes, sizeof(address.bytes));
        set_override_code_at(
            so,
            index,
            address.bytes,
            sizeof(address.bytes),
            code.data(),
            code.size());
    }

    void run_eth_call(
        monad_executor *const executor, Transaction const &tx,
        BlockHeader const &header, Address const &sender,
        monad_state_override const *const state_override, callback_context &ctx)
    {
        auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
        auto const rlp_header = to_vec(rlp::encode_block_header(header));
        auto const rlp_sender =
            to_vec(rlp::encode_address(std::make_optional(sender)));
        auto const rlp_block_id = to_vec(rlp_finalized_id);

        boost::fibers::future<void> f = ctx.promise.get_future();
        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_header),
            to_byte_view(rlp_sender),
            header.number,
            to_byte_view(rlp_block_id),
            state_override,
            complete_callback,
            &ctx,
            NOOP_TRACER,
            call_tracer_max_size,
            prestate_tracer_config);
        f.get();
    }
}

TEST(EthCallFixtureNoDb, call_with_code_and_storage_overrides)
{
    using namespace monad::vm::utils;

    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address contract =
        0xcccccccccccccccccccccccccccccccccccccccc_address;

    // Returns the value of storage slot 0.
    auto const eb = evm_as::latest()
                        .push0()
                        .sload()
                        .push0()
                        .mstore()
                        .push(32)
                        .push0()
                        .return_();
    ASSERT_TRUE(evm_as::validate(eb));
    std::vector<uint8_t> code{};
    evm_as::compile(eb, code);
    bytes32_t const storage_key{};
    bytes32_t const storage_value = store_be_as<bytes32_t>(uint256_t{42});

    auto *const executor = create_executor_without_db();
    auto *const state_override = monad_state_override_create();
    add_override_address(
        state_override, contract.bytes, sizeof(contract.bytes));
    set_override_code(
        state_override,
        contract.bytes,
        sizeof(contract.bytes),
        code.data(),
        code.size());
    set_override_state_diff(
        state_override,
        contract.bytes,
        sizeof(contract.bytes),
        storage_key.bytes,
        sizeof(storage_key.bytes),
        storage_value.bytes,
        sizeof(storage_value.bytes));

    callback_context ctx;
    run_eth_call(
        executor,
        Transaction{.gas_limit = 100'000, .to = contract},
        BlockHeader{.number = 1000},
        sender,
        state_override,
        ctx);

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_EQ(ctx.result->output_data_len, sizeof(bytes32_t));
    EXPECT_EQ(
        std::memcmp(
            ctx.result->output_data,
            storage_value.bytes,
            sizeof(storage_value.bytes)),
        0);

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST(EthCallFixtureNoDb, transfer_to_absent_account)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;
    bytes32_t const balance = store_be_as<bytes32_t>(uint256_t{1_ether});

    auto *const executor = create_executor_without_db();
    auto *const state_override = monad_state_override_create();
    add_override_address(state_override, sender.bytes, sizeof(sender.bytes));
    set_override_balance(
        state_override,
        sender.bytes,
        sizeof(sender.bytes),
        balance.bytes,
        sizeof(balance.bytes));

    callback_context ctx;
    run_eth_call(
        executor,
        Transaction{
            .sc = {.chain_id = devnet_chain_id},
            .gas_limit = 100'000,
            .value = uint256_t{1'000},
            .to = recipient,
            .type = TransactionType::eip1559},
        BlockHeader{.number = 1000},
        sender,
        state_override,
        ctx);

    EXPECT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    EXPECT_EQ(ctx.result->gas_used, 21000);

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST(EthCallFixtureNoDb, unsigned_call_checks_chain_id)
{
    // The call is unsigned (zero signature), which simulation accepts, but its
    // chain id must still match the executor's chain (EIP-155).
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;

    auto *const executor = create_executor_without_db();
    auto *const state_override = monad_state_override_create();

    auto const call_with_chain_id = [&](uint256_t const &chain_id,
                                        callback_context &ctx) {
        Transaction const tx{
            .sc = {.chain_id = chain_id},
            .gas_limit = 100'000,
            .to = sender,
            .type = TransactionType::eip1559};
        ASSERT_FALSE(tx.sc.signature.is_valid());
        run_eth_call(
            executor,
            tx,
            BlockHeader{.number = 1000},
            sender,
            state_override,
            ctx);
    };

    callback_context matching;
    call_with_chain_id(devnet_chain_id, matching);
    EXPECT_EQ(
        matching.result->status_code, std::to_underlying(CallStatus::Success));

    callback_context mismatched;
    call_with_chain_id(devnet_chain_id + 1, mismatched);
    EXPECT_EQ(
        mismatched.result->status_code,
        std::to_underlying(CallStatus::Rejected));
    EXPECT_STREQ(mismatched.result->message, "wrong chain id");

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST(EthCallFixtureNoDb, blockhash_is_unavailable)
{
    using namespace monad::vm::utils;

    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address contract =
        0x000000000000000000000000000000000000b10c_address;

    // Returns the hash of the parent block.
    auto const eb = evm_as::latest()
                        .push(1)
                        .number()
                        .sub()
                        .blockhash()
                        .push0()
                        .mstore()
                        .push(32)
                        .push0()
                        .return_();
    ASSERT_TRUE(evm_as::validate(eb));
    std::vector<uint8_t> code{};
    evm_as::compile(eb, code);

    auto *const executor = create_executor_without_db();
    auto *const state_override = monad_state_override_create();
    add_override_address(
        state_override, contract.bytes, sizeof(contract.bytes));
    set_override_code(
        state_override,
        contract.bytes,
        sizeof(contract.bytes),
        code.data(),
        code.size());

    callback_context ctx;
    run_eth_call(
        executor,
        Transaction{.gas_limit = 100'000, .to = contract},
        BlockHeader{.number = 1000},
        sender,
        state_override,
        ctx);

    EXPECT_EQ(
        ctx.result->status_code, std::to_underlying(CallStatus::InternalError));
    EXPECT_STREQ(
        ctx.result->message, "blockhash: unavailable without a database");

    monad_state_override_destroy(state_override);
    monad_executor_destroy(executor);
}

TEST(EthCallFixtureNoDb, eth_simulate_v1_with_state_overrides)
{
    using namespace monad::vm::utils;

    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;
    static constexpr Address blockhash_contract =
        0x000000000000000000000000000000000000b10c_address;

    // Returns the hash of the parent block.
    auto const eb = evm_as::latest()
                        .push(1)
                        .number()
                        .sub()
                        .blockhash()
                        .push0()
                        .mstore()
                        .push(32)
                        .push0()
                        .return_();
    ASSERT_TRUE(evm_as::validate(eb));
    std::vector<uint8_t> code{};
    evm_as::compile(eb, code);
    bytes32_t const balance = store_be_as<bytes32_t>(uint256_t{100_ether});

    auto *const executor = create_executor_without_db();

    Transaction const blockhash_tx{
        .gas_limit = 200'000'000,
        .to = blockhash_contract,
    };
    Transaction const transfer_tx{
        .gas_limit = 200'000'000,
        .value = uint256_t{1'000},
        .to = recipient,
    };
    Transaction const create_tx{.gas_limit = 200'000'000};

    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_sender, enc_sender, enc_sender),
        rlp::encode_list2(enc_sender),
        rlp::encode_list2(enc_sender)));

    auto const enc_blockhash_tx =
        rlp::encode_string2(rlp::encode_transaction(blockhash_tx));
    auto const enc_transfer_tx =
        rlp::encode_string2(rlp::encode_transaction(transfer_tx));
    auto const enc_create_tx =
        rlp::encode_string2(rlp::encode_transaction(create_tx));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_blockhash_tx, enc_transfer_tx, enc_create_tx),
        rlp::encode_list2(enc_blockhash_tx),
        rlp::encode_list2(enc_blockhash_tx)));

    // Without a database the base block hash is derived from this header.
    BlockHeader const header{.number = 255, .gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *const so = monad_state_override_vec_create(3);
    add_override_address_at(so, 0, sender.bytes, sizeof(sender.bytes));
    set_override_balance_at(
        so,
        0,
        sender.bytes,
        sizeof(sender.bytes),
        balance.bytes,
        sizeof(balance.bytes));
    add_override_address_at(
        so, 0, blockhash_contract.bytes, sizeof(blockhash_contract.bytes));
    set_override_code_at(
        so,
        0,
        blockhash_contract.bytes,
        sizeof(blockhash_contract.bytes),
        code.data(),
        code.size());
    auto *const bo = monad_block_override_vec_create(3);
    set_block_override_number_at(bo, 2, 511); // forces synthetic blocks

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        255,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so,
        bo,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json const output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 256);

    // The first block reads the derived base block hash, transfers to an
    // absent account, and deploys a contract.
    auto const expected_base_hash = std::format(
        "0x{}", to_hex(to_bytes(keccak256(rlp::encode_block_header(header)))));
    ASSERT_EQ(output[0]["calls"].size(), 3);
    for (auto const &call : output[0]["calls"]) {
        EXPECT_EQ(call["status"], "0x1");
    }
    EXPECT_EQ(output[0]["parentHash"], expected_base_hash);
    EXPECT_EQ(output[0]["calls"][0]["returnData"], expected_base_hash);

    ASSERT_EQ(output[1]["calls"].size(), 1);
    EXPECT_EQ(output[1]["calls"][0]["status"], "0x1");
    EXPECT_EQ(output[1]["parentHash"], output[0]["hash"]);
    EXPECT_EQ(output[1]["calls"][0]["returnData"], output[0]["hash"]);

    for (size_t i = 2; i < output.size() - 1; ++i) {
        ASSERT_EQ(output[i]["calls"].size(), 0);
        EXPECT_EQ(output[i]["parentHash"], output[i - 1]["hash"]);
    }

    auto const &last = output[output.size() - 1];
    ASSERT_EQ(last["calls"].size(), 1);
    EXPECT_EQ(last["calls"][0]["status"], "0x1");
    EXPECT_EQ(last["parentHash"], output[output.size() - 2]["hash"]);
    EXPECT_EQ(
        last["calls"][0]["returnData"], output[output.size() - 2]["hash"]);

    monad_block_override_vec_destroy(bo);
    monad_state_override_vec_destroy(so);
    monad_executor_destroy(executor);
}

TEST(EthCallFixtureNoDb, trace_is_rejected)
{
    auto *const executor = create_executor_without_db();

    BlockHeader const header{.number = 256};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_run_transactions(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_header),
        header.number,
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_block_id),
        -1,
        complete_callback,
        (void *)&ctx,
        PRESTATE_TRACER,
        prestate_tracer_config);
    f.get();

    EXPECT_EQ(
        ctx.result->status_code, std::to_underlying(CallStatus::Rejected));
    EXPECT_STREQ(ctx.result->message, "cannot trace without a database");

    monad_executor_destroy(executor);
}

// Without a pinned revision, Ethereum mainnet derives each block's fork from
// its number and timestamp, and block 1 predates the earliest supported fork.
TEST(
    EthCallFixtureNoDb, eth_simulate_v1_rejects_unsupported_ethereum_base_block)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;

    auto *const executor = create_executor_without_db();
    auto *const state_overrides = monad_state_override_vec_create(1);
    auto *const block_overrides = monad_block_override_vec_create(1);
    Transaction const tx{.gas_limit = 100'000, .to = recipient};
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_string2(rlp::encode_transaction(tx)))));
    BlockHeader const header{.number = 1, .gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    // The executor may still be completing a context's promise after the waiter
    // wakes, so contexts outlive the executor.
    std::vector<std::unique_ptr<callback_context>> contexts;
    for (bool const validation : {true, false}) {
        SCOPED_TRACE(std::format("validation={}", validation));
        auto config = default_simulate_config(CHAIN_CONFIG_ETHEREUM_MAINNET);
        config.validation = validation;
        auto &ctx =
            *contexts.emplace_back(std::make_unique<callback_context>());
        boost::fibers::future<void> f = ctx.promise.get_future();
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            header.number,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            state_overrides,
            block_overrides,
            complete_callback,
            (void *)&ctx);
        f.get();
        EXPECT_EQ(
            ctx.result->status_code,
            std::to_underlying(CallStatus::InternalError));
        EXPECT_STREQ(
            ctx.result->message,
            "the base block predates the earliest supported fork");
    }

    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

// Block timestamps that would overflow are rejected rather than
// wrapped. A wrapped timestamp moves backwards, which on Ethereum
// mainnet selects a fork that predates the earliest supported one and
// on Monad regresses the revision.
TEST(EthCallFixtureNoDb, eth_simulate_v1_rejects_timestamp_overflow)
{
    static constexpr uint64_t max_timestamp =
        std::numeric_limits<uint64_t>::max();
    static constexpr char const *overflow =
        "block timestamps must be monotonically increasing";

    struct SimulatedBlock
    {
        std::optional<uint64_t> number{};
        std::optional<uint64_t> time{};
    };

    struct TestCase
    {
        char const *name;
        monad_chain_config chain_config;
        uint64_t base_timestamp;
        std::vector<SimulatedBlock> blocks;
        // Null if the simulation succeeds.
        char const *error;
    };

    // The base block is block 1, so `.number = 4` after a default block
    // leaves a gap with one synthetic block.
    std::array const test_cases{
        TestCase{
            "base timestamp at maximum",
            CHAIN_CONFIG_ETHEREUM_MAINNET,
            max_timestamp,
            {SimulatedBlock{}},
            overflow},
        TestCase{
            "default timestamp after maximum override",
            CHAIN_CONFIG_ETHEREUM_MAINNET,
            eth_forks::OSAKA_ACTIVATION_TIMESTAMP,
            {SimulatedBlock{.time = max_timestamp}, SimulatedBlock{}},
            overflow},
        TestCase{
            "synthetic block overflows before override",
            CHAIN_CONFIG_ETHEREUM_MAINNET,
            max_timestamp - 1,
            {SimulatedBlock{},
             SimulatedBlock{.number = 4, .time = max_timestamp}},
            overflow},
        TestCase{
            "monad default timestamp after maximum override",
            CHAIN_CONFIG_MONAD_DEVNET,
            0,
            {SimulatedBlock{.time = max_timestamp}, SimulatedBlock{}},
            overflow},
        TestCase{
            "default timestamp reaches maximum",
            CHAIN_CONFIG_ETHEREUM_MAINNET,
            max_timestamp - 1,
            {SimulatedBlock{}},
            nullptr},
        TestCase{
            "synthetic block reaches maximum",
            CHAIN_CONFIG_ETHEREUM_MAINNET,
            max_timestamp - 2,
            {SimulatedBlock{},
             SimulatedBlock{.number = 4, .time = max_timestamp}},
            nullptr},
    };

    auto *const executor = create_executor_without_db();

    // The executor may still be completing a context's promise after
    // the waiter wakes, so contexts outlive the executor.
    std::vector<std::unique_ptr<callback_context>> contexts;
    for (auto const &test_case : test_cases) {
        SCOPED_TRACE(test_case.name);
        size_t const num_blocks = test_case.blocks.size();

        // Blocks without calls.
        byte_string empty_blocks;
        for (size_t i = 0; i < num_blocks; ++i) {
            empty_blocks += rlp::encode_list2(byte_string{});
        }
        auto const rlp_empty_blocks = to_vec(rlp::encode_list2(empty_blocks));
        BlockHeader const header{
            .number = 1,
            .gas_limit = 200'000'000,
            .timestamp = test_case.base_timestamp};
        auto const rlp_header = to_vec(rlp::encode_block_header(header));
        auto const rlp_block_id = to_vec(rlp_finalized_id);

        auto *const so = monad_state_override_vec_create(num_blocks);
        std::vector<uint8_t> const stop_code{0x00};
        set_code_override_at(so, 0, withdrawal_request_address, stop_code);
        set_code_override_at(so, 0, consolidation_request_address, stop_code);
        auto *const bo = monad_block_override_vec_create(num_blocks);
        for (size_t i = 0; i < num_blocks; ++i) {
            auto const &block = test_case.blocks[i];
            if (block.number.has_value()) {
                set_block_override_number_at(bo, i, *block.number);
            }
            if (block.time.has_value()) {
                set_block_override_time_at(bo, i, *block.time);
            }
        }

        auto const config = default_simulate_config(test_case.chain_config);
        auto &ctx =
            *contexts.emplace_back(std::make_unique<callback_context>());
        boost::fibers::future<void> f = ctx.promise.get_future();
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_empty_blocks),
            to_byte_view(rlp_empty_blocks),
            header.number,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            so,
            bo,
            complete_callback,
            (void *)&ctx);
        f.get();
        monad_block_override_vec_destroy(bo);
        monad_state_override_vec_destroy(so);

        if (test_case.error != nullptr) {
            EXPECT_EQ(
                ctx.result->status_code,
                std::to_underlying(CallStatus::InternalError));
            EXPECT_STREQ(ctx.result->message, test_case.error);
            continue;
        }
        ASSERT_EQ(
            ctx.result->status_code, std::to_underlying(CallStatus::Success));
        nlohmann::json const output = nlohmann::json::from_cbor(
            ctx.result->encoded_trace,
            ctx.result->encoded_trace + ctx.result->encoded_trace_len);
        ASSERT_FALSE(output.empty());
        EXPECT_EQ(
            output.back()["timestamp"], std::format("0x{:x}", max_timestamp));
    }

    monad_executor_destroy(executor);
}

// Ethereum simulations run in the simulation execution mode, which
// skips the sender-is-EOA check (EIP-3607) in both validation modes.
TEST(EthCallFixtureNoDb, eth_simulate_v1_ethereum_contract_sender)
{
    static constexpr Address sender =
        0x000000000000000000000000000000000000c0de_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;
    std::vector<uint8_t> const stop_code{0x00};
    bytes32_t const balance = store_be_as<bytes32_t>(uint256_t{1_ether});

    auto *const executor = create_executor_without_db();
    auto *const state_overrides = monad_state_override_vec_create(1);
    add_override_address_at(
        state_overrides, 0, sender.bytes, sizeof(sender.bytes));
    set_override_balance_at(
        state_overrides,
        0,
        sender.bytes,
        sizeof(sender.bytes),
        balance.bytes,
        sizeof(balance.bytes));
    set_override_code_at(
        state_overrides,
        0,
        sender.bytes,
        sizeof(sender.bytes),
        stop_code.data(),
        stop_code.size());
    auto *const block_overrides = monad_block_override_vec_create(1);
    Transaction const tx{
        .gas_limit = 100'000, .value = uint256_t{1'000}, .to = recipient};
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_string2(rlp::encode_transaction(tx)))));
    BlockHeader const header{.gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    // The executor may still be completing a context's promise after
    // the waiter wakes, so contexts outlive the executor.
    std::vector<std::unique_ptr<callback_context>> contexts;
    for (bool const validation : {true, false}) {
        SCOPED_TRACE(std::format("validation={}", validation));
        auto config = default_simulate_config(CHAIN_CONFIG_ETHEREUM_MAINNET);
        config.revision = std::to_underlying(EvmRevision::Cancun);
        config.validation = validation;
        auto &ctx =
            *contexts.emplace_back(std::make_unique<callback_context>());
        boost::fibers::future<void> f = ctx.promise.get_future();
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            header.number,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            state_overrides,
            block_overrides,
            complete_callback,
            (void *)&ctx);
        f.get();
        ASSERT_EQ(
            ctx.result->status_code, std::to_underlying(CallStatus::Success));
        nlohmann::json const output = nlohmann::json::from_cbor(
            ctx.result->encoded_trace,
            ctx.result->encoded_trace + ctx.result->encoded_trace_len);
        ASSERT_EQ(output.size(), 1);
        ASSERT_EQ(output[0]["calls"].size(), 1);
        EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");
    }

    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

// EthSimulateBlockHashBuffer only retains 256 simulated block hashes,
// so a larger max_blocks is rejected as a misconfiguration even when
// the request itself would fit.
TEST(EthCallFixtureNoDb, eth_simulate_v1_rejects_unsupported_max_blocks)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;

    auto *const executor = create_executor_without_db();
    auto *const state_overrides = monad_state_override_vec_create(1);
    auto *const block_overrides = monad_block_override_vec_create(1);
    Transaction const tx{.gas_limit = 100'000, .to = recipient};
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_string2(rlp::encode_transaction(tx)))));
    BlockHeader const header{.number = 1, .gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    callback_context ctx;
    auto future = ctx.promise.get_future();
    auto config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    config.max_blocks = simulate_max_blocks + 1;
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        header.number,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        state_overrides,
        block_overrides,
        complete_callback,
        (void *)&ctx);
    future.get();

    EXPECT_EQ(
        ctx.result->status_code, std::to_underlying(CallStatus::Rejected));
    EXPECT_STREQ(
        ctx.result->message, "max blocks exceeds the supported maximum of 256");

    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_validation_modes_match_for_eoa)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;
    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = uint256_t{1'000'000}, .nonce = 0}}}},
            {recipient,
             StateDelta{
                 .account =
                     {std::nullopt, Account{.balance = 0, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});
    for (uint64_t block_number = 1; block_number < 256; ++block_number) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = block_number});
    }

    auto *executor = create_executor(dbname.string());
    auto *const state_overrides = monad_state_override_vec_create(1);
    auto *const block_overrides = monad_block_override_vec_create(1);
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));
    Transaction const tx{
        .gas_limit = 200'000'000,
        .value = uint256_t{1'000},
        .to = recipient,
    };
    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_string2(rlp::encode_transaction(tx)))));
    BlockHeader const header{.number = 1, .gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    nlohmann::json validated_output;
    std::vector<std::unique_ptr<callback_context>> contexts;
    contexts.reserve(2);
    for (bool const validation : {true, false}) {
        SCOPED_TRACE(validation);
        auto &ctx =
            *contexts.emplace_back(std::make_unique<callback_context>());
        auto future = ctx.promise.get_future();
        monad_eth_simulate_config const config{
            .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
            .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            .max_output_size = simulate_max_output_size,
            .validation = validation,
            .emit_native_transfer_logs = false};
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            1,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            state_overrides,
            block_overrides,
            complete_callback,
            (void *)&ctx);
        future.get();
        ASSERT_EQ(
            ctx.result->status_code, std::to_underlying(CallStatus::Success));
        ASSERT_GT(ctx.result->encoded_trace_len, 0);
        auto const output = nlohmann::json::from_cbor(
            ctx.result->encoded_trace,
            ctx.result->encoded_trace + ctx.result->encoded_trace_len);
        ASSERT_EQ(output.size(), 1);
        ASSERT_EQ(output[0]["calls"].size(), 1);
        EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");
        if (validation) {
            validated_output = output;
        }
        else {
            EXPECT_EQ(output, validated_output);
        }
    }

    auto const sender_account = tdb.read_account(sender);
    ASSERT_TRUE(sender_account.has_value());
    EXPECT_EQ(sender_account->balance, uint256_t{1'000'000});
    EXPECT_EQ(sender_account->nonce, 0);
    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

TEST_F(
    EthCallFixture,
    eth_simulate_v1_validation_modes_match_for_monad_balance_rules)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;
    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = uint256_t{1'000'000}, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});
    for (uint64_t block_number = 1; block_number < 256; ++block_number) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = block_number});
    }

    auto *executor = create_executor(dbname.string());
    auto *const state_overrides = monad_state_override_vec_create(1);
    auto *const block_overrides = monad_block_override_vec_create(1);
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));
    BlockHeader const header{.number = 1, .gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    struct TestCase
    {
        char const *name;
        TransactionType type;
        uint64_t max_fee_per_gas;
        uint64_t max_priority_fee_per_gas;
        uint64_t value;
        char const *call_status;
        char const *error;
    };

    // Monad only requires the sender's balance to cover the gas fee at
    // the effective gas price. A value transfer that exceeds the
    // remaining balance fails during execution instead. Relaxed
    // validation must not reject what strict validation accepts.
    auto const test_cases = std::array{
        TestCase{
            "value exceeds balance",
            TransactionType::legacy,
            0,
            0,
            1'000'001,
            "0x0",
            nullptr},
        TestCase{
            "fee and value exceed balance",
            TransactionType::legacy,
            10,
            0,
            1,
            "0x0",
            nullptr},
        TestCase{
            "max fee exceeds balance",
            TransactionType::eip1559,
            11,
            1,
            0,
            "0x1",
            nullptr},
        TestCase{
            "fee exceeds balance",
            TransactionType::legacy,
            11,
            0,
            0,
            nullptr,
            "insufficient balance for fee"},
    };

    std::vector<std::unique_ptr<callback_context>> contexts;
    contexts.reserve(2 * test_cases.size());
    for (auto const &test_case : test_cases) {
        SCOPED_TRACE(test_case.name);
        Transaction const tx{
            .sc = {.chain_id = devnet_chain_id},
            .max_fee_per_gas = test_case.max_fee_per_gas,
            .gas_limit = 100'000,
            .value = test_case.value,
            .to = recipient,
            .type = test_case.type,
            .max_priority_fee_per_gas = test_case.max_priority_fee_per_gas,
        };
        auto const rlp_calls = to_vec(rlp::encode_list2(rlp::encode_list2(
            rlp::encode_string2(rlp::encode_transaction(tx)))));

        nlohmann::json validated_output;
        for (bool const validation : {true, false}) {
            SCOPED_TRACE(validation);
            auto &ctx =
                *contexts.emplace_back(std::make_unique<callback_context>());
            auto future = ctx.promise.get_future();
            monad_eth_simulate_config const config{
                .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
                .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
                .gas_limit = simulate_gas_limit,
                .max_blocks = simulate_max_blocks,
                .max_output_size = simulate_max_output_size,
                .validation = validation,
                .emit_native_transfer_logs = false};
            monad_executor_eth_simulate_submit(
                executor,
                &config,
                to_byte_view(rlp_senders),
                to_byte_view(rlp_calls),
                1,
                to_byte_view(rlp_header),
                to_byte_view(rlp_block_id),
                to_byte_view(rlp_finalized_id),
                state_overrides,
                block_overrides,
                complete_callback,
                (void *)&ctx);
            future.get();

            if (test_case.error != nullptr) {
                ASSERT_EQ(
                    ctx.result->status_code,
                    std::to_underlying(CallStatus::Rejected));
                EXPECT_STREQ(ctx.result->message, test_case.error);
                continue;
            }
            ASSERT_EQ(
                ctx.result->status_code,
                std::to_underlying(CallStatus::Success));
            auto const output = nlohmann::json::from_cbor(
                ctx.result->encoded_trace,
                ctx.result->encoded_trace + ctx.result->encoded_trace_len);
            ASSERT_EQ(output.size(), 1);
            ASSERT_EQ(output[0]["calls"].size(), 1);
            EXPECT_EQ(output[0]["calls"][0]["status"], test_case.call_status);
            if (validation) {
                validated_output = output;
            }
            else {
                EXPECT_EQ(output, validated_output);
            }
        }
    }

    auto const sender_account = tdb.read_account(sender);
    ASSERT_TRUE(sender_account.has_value());
    EXPECT_EQ(sender_account->balance, uint256_t{1'000'000});
    EXPECT_EQ(sender_account->nonce, 0);
    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_relaxed_sender_validation)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    auto const code = 0x3360005260206000f3_bytes;
    auto const code_hash = to_bytes(keccak256(code));
    auto const icode = monad::vm::make_shared_intercode(code);

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 1'000,
                          .code_hash = code_hash,
                          .nonce = 7}}}}},
        Code{{code_hash, icode}},
        BlockHeader{.number = 0});
    for (uint64_t block_number = 1; block_number < 256; ++block_number) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = block_number});
    }

    auto *executor = create_executor(dbname.string());
    auto *const state_overrides = monad_state_override_vec_create(1);
    auto *const block_overrides = monad_block_override_vec_create(1);
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));
    BlockHeader const header{.number = 1, .gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    struct TestCase
    {
        bool validation;
        uint64_t gas_limit;
        uint256_t max_fee_per_gas;
        size_t data_size;
        char const *error;
    };

    std::vector<std::unique_ptr<callback_context>> contexts;
    contexts.reserve(5);
    // Per the eth_simulateV1 spec, neither validation mode rejects a
    // contract sender.
    for (auto const &test_case :
         {TestCase{true, 100'000, 0, 0, nullptr},
          TestCase{false, 100'000, 0, 0, nullptr},
          TestCase{false, 20'999, 0, 0, "intrinsic gas greater than limit"},
          TestCase{false, 38'000, 0, 1'000, "intrinsic gas greater than limit"},
          TestCase{false, 100'000, 1, 0, "insufficient balance for fee"}}) {
        SCOPED_TRACE(std::format(
            "validation={}, gas_limit={}, max_fee_per_gas={}, "
            "data_size={}",
            test_case.validation,
            test_case.gas_limit,
            test_case.max_fee_per_gas,
            test_case.data_size));
        Transaction const tx{
            .nonce = 99,
            .max_fee_per_gas = test_case.max_fee_per_gas,
            .gas_limit = test_case.gas_limit,
            .to = sender,
            .data = byte_string(test_case.data_size, 0x01),
        };
        auto const rlp_calls = to_vec(rlp::encode_list2(rlp::encode_list2(
            rlp::encode_string2(rlp::encode_transaction(tx)))));
        auto &ctx =
            *contexts.emplace_back(std::make_unique<callback_context>());
        auto future = ctx.promise.get_future();
        monad_eth_simulate_config const config{
            .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
            .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            .max_output_size = simulate_max_output_size,
            .validation = test_case.validation,
            .emit_native_transfer_logs = false};
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            1,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            state_overrides,
            block_overrides,
            complete_callback,
            (void *)&ctx);
        future.get();

        if (test_case.error != nullptr) {
            ASSERT_EQ(
                ctx.result->status_code,
                std::to_underlying(CallStatus::Rejected));
            EXPECT_STREQ(ctx.result->message, test_case.error);
            continue;
        }
        ASSERT_EQ(
            ctx.result->status_code, std::to_underlying(CallStatus::Success));
        auto const output = nlohmann::json::from_cbor(
            ctx.result->encoded_trace,
            ctx.result->encoded_trace + ctx.result->encoded_trace_len);
        ASSERT_EQ(output.size(), 1);
        ASSERT_EQ(output[0]["calls"].size(), 1);
        EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");
        EXPECT_EQ(
            output[0]["calls"][0]["returnData"],
            "0x00000000000000000000000000000000000000000000000000000000"
            "dead"
            "beef");
    }

    auto const sender_account = tdb.read_account(sender);
    ASSERT_TRUE(sender_account.has_value());
    EXPECT_EQ(sender_account->balance, 1'000);
    EXPECT_EQ(sender_account->nonce, 7);
    EXPECT_EQ(sender_account->code_hash, code_hash);
    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_validation_false_matches_eth_call)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address reverting_contract =
        0x00000000000000000000000000000000feedface_address;
    auto const code = 0x336000523460205260406000f3_bytes;
    auto const code_hash = to_bytes(keccak256(code));
    auto const revert_code = 0x602a60005260206000fd_bytes;
    auto const revert_code_hash = to_bytes(keccak256(revert_code));
    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 1'000'000,
                          .code_hash = code_hash,
                          .nonce = 7}}}},
            {reverting_contract,
             StateDelta{
                 .account =
                     {std::nullopt, Account{.code_hash = revert_code_hash}}}}},
        Code{
            {code_hash, monad::vm::make_shared_intercode(code)},
            {revert_code_hash, monad::vm::make_shared_intercode(revert_code)}},
        BlockHeader{.number = 0});
    for (uint64_t block_number = 1; block_number < 256; ++block_number) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = block_number});
    }

    auto *executor = create_executor(dbname.string());
    auto *const call_overrides = monad_state_override_create();
    auto *const state_overrides = monad_state_override_vec_create(1);
    auto *const block_overrides = monad_block_override_vec_create(1);
    auto const encoded_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_sender = to_vec(encoded_sender);
    auto const rlp_senders =
        to_vec(rlp::encode_list2(rlp::encode_list2(encoded_sender)));
    BlockHeader const base_header{.number = 1, .gas_limit = 200'000'000};
    auto const rlp_base_header = to_vec(rlp::encode_block_header(base_header));
    BlockHeader const call_header{
        .number = 2, .gas_limit = base_header.gas_limit, .timestamp = 1};
    auto const rlp_call_header = to_vec(rlp::encode_block_header(call_header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    struct TestCase
    {
        char const *name;
        uint64_t nonce;
        uint64_t gas_limit;
        uint64_t max_fee_per_gas;
        uint64_t value;
        size_t data_size;
        Address to;
        CallStatus status;
        char const *error;
    };

    // Balance failures are excluded: eth_call applies Ethereum's
    // balance rule, whereas eth_simulateV1 applies the chain's rule in
    // both validation modes (see
    // eth_simulate_v1_validation_modes_match_for_monad_balance_rules).
    auto const test_cases = std::array{
        TestCase{
            "contract sender",
            7,
            100'000,
            0,
            0,
            0,
            sender,
            CallStatus::Success,
            nullptr},
        TestCase{
            "nonce mismatch",
            99,
            100'000,
            0,
            0,
            0,
            sender,
            CallStatus::Success,
            nullptr},
        TestCase{
            "funded fee and value",
            99,
            100'000,
            1,
            100,
            0,
            sender,
            CallStatus::Success,
            nullptr},
        TestCase{
            "intrinsic gas",
            20'999,
            0,
            0,
            0,
            0,
            sender,
            CallStatus::Rejected,
            "intrinsic gas greater than limit"},
        TestCase{
            "floor gas",
            99,
            38'000,
            0,
            0,
            1'000,
            sender,
            CallStatus::Rejected,
            "intrinsic gas greater than limit"},
        TestCase{
            "revert payload",
            99,
            100'000,
            0,
            0,
            0,
            reverting_contract,
            CallStatus::Revert,
            nullptr},
    };

    std::vector<std::unique_ptr<callback_context>> contexts;
    contexts.reserve(2 * test_cases.size());
    for (auto const &test_case : test_cases) {
        SCOPED_TRACE(test_case.name);
        Transaction const tx{
            .sc = {.signature = {.r = 0, .s = 0}, .chain_id = devnet_chain_id},
            .nonce = test_case.nonce,
            .max_fee_per_gas = test_case.max_fee_per_gas,
            .gas_limit = test_case.gas_limit,
            .value = test_case.value,
            .to = test_case.to,
            .data = byte_string(test_case.data_size, 0x01),
        };
        auto const rlp_tx = to_vec(rlp::encode_transaction(tx));
        auto const rlp_calls = to_vec(rlp::encode_list2(rlp::encode_list2(
            rlp::encode_string2(rlp::encode_transaction(tx)))));
        auto &call_ctx =
            *contexts.emplace_back(std::make_unique<callback_context>());
        auto call_future = call_ctx.promise.get_future();
        monad_executor_eth_call_submit(
            executor,
            CHAIN_CONFIG_MONAD_DEVNET,
            to_byte_view(rlp_tx),
            to_byte_view(rlp_call_header),
            to_byte_view(rlp_sender),
            base_header.number,
            to_byte_view(rlp_block_id),
            call_overrides,
            complete_callback,
            &call_ctx,
            CALL_TRACER,
            call_tracer_max_size,
            prestate_tracer_config);
        call_future.get();

        auto &simulate_ctx =
            *contexts.emplace_back(std::make_unique<callback_context>());
        auto simulate_future = simulate_ctx.promise.get_future();
        monad_eth_simulate_config const config{
            .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
            .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            .max_output_size = simulate_max_output_size,
            .validation = false,
            .emit_native_transfer_logs = false};
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            base_header.number,
            to_byte_view(rlp_base_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            state_overrides,
            block_overrides,
            complete_callback,
            &simulate_ctx);
        simulate_future.get();

        ASSERT_EQ(
            call_ctx.result->status_code, std::to_underlying(test_case.status));
        if (test_case.error != nullptr) {
            EXPECT_STREQ(call_ctx.result->message, test_case.error);
            EXPECT_EQ(
                simulate_ctx.result->status_code,
                std::to_underlying(CallStatus::Rejected));
            EXPECT_STREQ(
                simulate_ctx.result->message, call_ctx.result->message);
            continue;
        }

        ASSERT_EQ(
            simulate_ctx.result->status_code,
            std::to_underlying(CallStatus::Success));
        ASSERT_GT(call_ctx.result->encoded_trace_len, 0);
        byte_string_view trace_view{
            call_ctx.result->encoded_trace, call_ctx.result->encoded_trace_len};
        auto const call_frames = rlp::decode_call_frames(trace_view);
        ASSERT_TRUE(call_frames.has_value());
        ASSERT_EQ(call_frames.value().size(), 1);
        auto const &frame = call_frames.value().front();
        auto const output = nlohmann::json::from_cbor(
            simulate_ctx.result->encoded_trace,
            simulate_ctx.result->encoded_trace +
                simulate_ctx.result->encoded_trace_len);
        ASSERT_EQ(output.size(), 1);
        ASSERT_EQ(output[0]["calls"].size(), 1);
        auto const &simulated_call = output[0]["calls"][0];
        EXPECT_EQ(
            simulated_call["status"],
            test_case.status == CallStatus::Success ? "0x1" : "0x0");
        EXPECT_EQ(
            simulated_call["returnData"],
            std::format("0x{}", to_hex(frame.output)));
        EXPECT_EQ(
            simulated_call["gasUsed"], std::format("0x{:x}", frame.gas_used));
        EXPECT_EQ(output[0]["gasUsed"], simulated_call["gasUsed"]);
        EXPECT_EQ(frame.gas_used, test_case.gas_limit);
        if (test_case.status == CallStatus::Success) {
            EXPECT_EQ(
                simulated_call["returnData"],
                std::format(
                    "0x000000000000000000000000000000000000000000000000"
                    "00000000"
                    "deadbeef{:064x}",
                    test_case.value));
            EXPECT_FALSE(simulated_call.contains("error"));
            EXPECT_TRUE(simulated_call["logs"].empty());
        }
        else {
            EXPECT_EQ(
                simulated_call["returnData"],
                "0x0000000000000000000000000000000000000000000000000000"
                "00000000"
                "002a");
            EXPECT_TRUE(simulated_call.contains("error"));
        }
    }

    auto const sender_account = tdb.read_account(sender);
    ASSERT_TRUE(sender_account.has_value());
    EXPECT_EQ(sender_account->balance, 1'000'000);
    EXPECT_EQ(sender_account->nonce, 7);
    EXPECT_EQ(sender_account->code_hash, code_hash);
    monad_state_override_destroy(call_overrides);
    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_max_sender_nonce_differs_from_eth_call)
{
    using namespace monad::vm::utils;

    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;
    constexpr auto max_nonce = std::numeric_limits<uint64_t>::max();
    auto const program =
        evm_as::latest().caller().push(0).mstore().push(32).push(0).return_();
    std::vector<uint8_t> bytecode;
    ASSERT_TRUE(evm_as::validate(program));
    evm_as::compile(program, bytecode);
    for (uint64_t block_number = 0; block_number < 256; ++block_number) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = block_number});
    }

    auto *executor = create_executor(dbname.string());
    auto *const call_overrides = monad_state_override_create();
    auto *const state_overrides = monad_state_override_vec_create(1);
    auto *const block_overrides = monad_block_override_vec_create(1);
    add_override_address(call_overrides, sender.bytes, sizeof(sender));
    set_override_nonce(call_overrides, sender.bytes, sizeof(sender), max_nonce);
    add_override_address(call_overrides, recipient.bytes, sizeof(recipient));
    set_override_code(
        call_overrides,
        recipient.bytes,
        sizeof(recipient),
        bytecode.data(),
        bytecode.size());
    add_override_address_at(state_overrides, 0, sender.bytes, sizeof(sender));
    set_override_nonce_at(
        state_overrides, 0, sender.bytes, sizeof(sender), max_nonce);
    add_override_address_at(
        state_overrides, 0, recipient.bytes, sizeof(recipient));
    set_override_code_at(
        state_overrides,
        0,
        recipient.bytes,
        sizeof(recipient),
        bytecode.data(),
        bytecode.size());
    auto const encoded_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_sender = to_vec(encoded_sender);
    auto const rlp_senders =
        to_vec(rlp::encode_list2(rlp::encode_list2(encoded_sender)));
    BlockHeader const base_header{.number = 1, .gas_limit = 200'000'000};
    auto const rlp_base_header = to_vec(rlp::encode_block_header(base_header));
    BlockHeader const call_header{
        .number = 2, .gas_limit = base_header.gas_limit, .timestamp = 1};
    auto const rlp_call_header = to_vec(rlp::encode_block_header(call_header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);
    Transaction const tx{.nonce = 0, .gas_limit = 100'000, .to = recipient};
    auto const encoded_tx = rlp::encode_transaction(tx);
    auto const rlp_tx = to_vec(encoded_tx);
    auto const rlp_calls = to_vec(
        rlp::encode_list2(rlp::encode_list2(rlp::encode_string2(encoded_tx))));

    callback_context call_ctx;
    auto call_future = call_ctx.promise.get_future();
    monad_executor_eth_call_submit(
        executor,
        CHAIN_CONFIG_MONAD_DEVNET,
        to_byte_view(rlp_tx),
        to_byte_view(rlp_call_header),
        to_byte_view(rlp_sender),
        base_header.number,
        to_byte_view(rlp_block_id),
        call_overrides,
        complete_callback,
        &call_ctx,
        NOOP_TRACER,
        call_tracer_max_size,
        prestate_tracer_config);
    call_future.get();

    callback_context simulate_ctx;
    auto simulate_future = simulate_ctx.promise.get_future();
    monad_eth_simulate_config const config{
        .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
        .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
        .gas_limit = simulate_gas_limit,
        .max_blocks = simulate_max_blocks,
        .max_output_size = simulate_max_output_size,
        .validation = false,
        .emit_native_transfer_logs = false};
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        base_header.number,
        to_byte_view(rlp_base_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        state_overrides,
        block_overrides,
        complete_callback,
        &simulate_ctx);
    simulate_future.get();

    ASSERT_EQ(
        call_ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_EQ(call_ctx.result->output_data_len, 32);
    EXPECT_EQ(
        to_hex(byte_string_view{
            call_ctx.result->output_data, call_ctx.result->output_data_len}),
        "00000000000000000000000000000000000000000000000000000000deadbe"
        "ef");
    EXPECT_EQ(
        simulate_ctx.result->status_code,
        std::to_underlying(CallStatus::Rejected));
    EXPECT_STREQ(simulate_ctx.result->message, "nonce exceeds max");

    EXPECT_FALSE(tdb.read_account(sender).has_value());
    EXPECT_FALSE(tdb.read_account(recipient).has_value());
    monad_state_override_destroy(call_overrides);
    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

TEST_F(EthCallFixture, eth_simulate_v1_validation_false_bounds_sender_nonce)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;
    constexpr auto max_nonce = std::numeric_limits<uint64_t>::max();
    // CREATE(0, 0, 0); STOP
    auto const code = 0x600060006000f000_bytes;
    auto const code_hash = to_bytes(keccak256(code));
    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 1'000'000,
                          .code_hash = code_hash,
                          .nonce = max_nonce - 2}}}}},
        Code{{code_hash, monad::vm::make_shared_intercode(code)}},
        BlockHeader{.number = 0});
    for (uint64_t block_number = 1; block_number < 256; ++block_number) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = block_number});
    }

    auto *executor = create_executor(dbname.string());
    auto *const state_overrides = monad_state_override_vec_create(1);
    auto *const block_overrides = monad_block_override_vec_create(1);
    BlockHeader const header{.number = 1, .gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    // The sender runs its own code, whose CREATE raises the sender's
    // nonce to 2^64 - 1. The nonces assigned to the calls before
    // execution do not account for this.
    Transaction const bump_nonce{.gas_limit = 100'000, .to = sender};
    Transaction const call{.gas_limit = 100'000, .to = recipient};

    struct TestCase
    {
        char const *name;
        std::vector<Transaction> calls;
        char const *error;
    };

    auto const test_cases = std::array{
        TestCase{"nonce reaches max", {bump_nonce}, nullptr},
        TestCase{"call at max nonce", {bump_nonce, call}, "nonce exceeds max"},
    };

    std::vector<std::unique_ptr<callback_context>> contexts;
    contexts.reserve(test_cases.size());
    for (auto const &test_case : test_cases) {
        SCOPED_TRACE(test_case.name);
        byte_string encoded_senders;
        byte_string encoded_calls;
        for (auto const &tx : test_case.calls) {
            encoded_senders += rlp::encode_address(std::make_optional(sender));
            encoded_calls += rlp::encode_string2(rlp::encode_transaction(tx));
        }
        auto const rlp_senders =
            to_vec(rlp::encode_list2(rlp::encode_list2(encoded_senders)));
        auto const rlp_calls =
            to_vec(rlp::encode_list2(rlp::encode_list2(encoded_calls)));

        auto &ctx =
            *contexts.emplace_back(std::make_unique<callback_context>());
        auto future = ctx.promise.get_future();
        monad_eth_simulate_config const config{
            .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
            .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            .max_output_size = simulate_max_output_size,
            .validation = false,
            .emit_native_transfer_logs = false};
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            1,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            state_overrides,
            block_overrides,
            complete_callback,
            (void *)&ctx);
        future.get();

        if (test_case.error != nullptr) {
            ASSERT_EQ(
                ctx.result->status_code,
                std::to_underlying(CallStatus::Rejected));
            EXPECT_STREQ(ctx.result->message, test_case.error);
            continue;
        }
        ASSERT_EQ(
            ctx.result->status_code, std::to_underlying(CallStatus::Success));
        auto const output = nlohmann::json::from_cbor(
            ctx.result->encoded_trace,
            ctx.result->encoded_trace + ctx.result->encoded_trace_len);
        ASSERT_EQ(output.size(), 1);
        ASSERT_EQ(output[0]["calls"].size(), test_case.calls.size());
        EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");
    }

    auto const sender_account = tdb.read_account(sender);
    ASSERT_TRUE(sender_account.has_value());
    EXPECT_EQ(sender_account->balance, 1'000'000);
    EXPECT_EQ(sender_account->nonce, max_nonce - 2);
    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

// Simulation skips the check that the sender's state nonce equals
// `tx.nonce`, so it bounds the state nonce separately: a sender can
// reach 2^64-1 inside a simulated block. Here contract C starts at
// 2^64-2, call 0 runs C's CREATE (C -> 2^64-1), and call 1 is an
// unfunded top-level CREATE from C. Monad's balance rule admits call 1,
// so without the bound it would reach execute_create_message and fail
// MONAD_ASSERT(nonce != UINT64_MAX).
TEST_F(
    EthCallFixture,
    eth_simulate_v1_validation_false_unfunded_create_at_max_nonce)
{
    static constexpr Address eoa =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address contract =
        0x00000000000000000000000000000000000c0de0_address;
    // PUSH1 0 PUSH1 0 PUSH1 0 CREATE POP STOP
    auto const code = 0x600060006000f05000_bytes;
    auto const code_hash = to_bytes(keccak256(code));
    commit_sequential(
        tdb,
        StateDeltas{
            {eoa,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = uint256_t{1'000'000}, .nonce = 0}}}},
            {contract,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = code_hash,
                          .nonce =
                              std::numeric_limits<uint64_t>::max() - 1}}}}},
        Code{{code_hash, monad::vm::make_shared_intercode(code)}},
        BlockHeader{.number = 0});
    for (uint64_t block_number = 1; block_number < 256; ++block_number) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = block_number});
    }

    auto *executor = create_executor(dbname.string());
    auto *const state_overrides = monad_state_override_vec_create(1);
    auto *const block_overrides = monad_block_override_vec_create(1);
    auto const rlp_senders = to_vec(rlp::encode_list2(rlp::encode_list2(
        rlp::encode_address(std::make_optional(eoa)),
        rlp::encode_address(std::make_optional(contract)))));
    Transaction const call_c{.gas_limit = 200'000, .to = contract};
    Transaction const create_from_c{
        .gas_limit = 100'000, .value = uint256_t{1}};
    auto const rlp_calls = to_vec(rlp::encode_list2(rlp::encode_list2(
        rlp::encode_string2(rlp::encode_transaction(call_c)),
        rlp::encode_string2(rlp::encode_transaction(create_from_c)))));
    BlockHeader const header{.number = 1, .gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    callback_context ctx;
    auto future = ctx.promise.get_future();
    monad_eth_simulate_config const config{
        .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
        .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
        .gas_limit = simulate_gas_limit,
        .max_blocks = simulate_max_blocks,
        .max_output_size = simulate_max_output_size,
        .validation = false,
        .emit_native_transfer_logs = false};
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        1,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        state_overrides,
        block_overrides,
        complete_callback,
        (void *)&ctx);
    future.get();

    EXPECT_EQ(
        ctx.result->status_code, std::to_underlying(CallStatus::Rejected));
    EXPECT_STREQ(ctx.result->message, "nonce exceeds max");

    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

// An earlier call's 7702 authorization moves a later sender's nonce.
// The nonce pre-pass in eth_simulate_impl patches call 1 with the
// authority's pre-block nonce (0), but it is 1 by the time call 1 runs.
// Simulation does not check sender nonces, so both validation modes
// succeed, as in geth, which fills each nonce when the call runs.
TEST_F(EthCallFixture, eth_simulate_v1_nonce_moved_by_earlier_authorization)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;
    // The pre-signed authorization from
    // eth_simulate_v1_typed_transaction_7702.
    AuthorizationEntry const auth{
        .sc =
            {
                .signature =
                    {
                        .r =
                            from_string<uint256_t>("200243422738954192737895577"
                                                   "305537705175585899164895777"
                                                   "58020700015851504969560"),
                        .s =
                            from_string<uint256_t>("530584326759386138899955455"
                                                   "622746682303141934549216843"
                                                   "63060655866328293077815"),
                        .y_parity = 0,
                    },
                .chain_id = uint256_t{20143},
            },
        .address = 0xdeadbeef00000000000000000000000000000000_address,
        .nonce = 0,
    };
    auto const authority = recover_authority(auth);
    ASSERT_TRUE(authority.has_value());

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {*authority,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {recipient,
             StateDelta{
                 .account =
                     {std::nullopt, Account{.balance = 0, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});
    for (uint64_t block_number = 1; block_number < 256; ++block_number) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = block_number});
    }

    auto *executor = create_executor(dbname.string());
    auto *const state_overrides = monad_state_override_vec_create(1);
    auto *const block_overrides = monad_block_override_vec_create(1);
    auto const rlp_senders = to_vec(rlp::encode_list2(rlp::encode_list2(
        rlp::encode_address(std::make_optional(sender)),
        rlp::encode_address(authority))));
    Transaction const with_auth{
        .sc = {.chain_id = devnet_chain_id},
        .max_fee_per_gas = 1,
        .gas_limit = 200'000,
        .value = uint256_t{1'000},
        .to = recipient,
        .type = TransactionType::eip7702,
        .max_priority_fee_per_gas = 0,
        .authorization_list = {auth},
    };
    Transaction const from_authority{
        .gas_limit = 100'000, .value = uint256_t{1}, .to = recipient};
    auto const rlp_calls = to_vec(rlp::encode_list2(rlp::encode_list2(
        rlp::encode_string2(rlp::encode_transaction(with_auth)),
        rlp::encode_string2(rlp::encode_transaction(from_authority)))));
    BlockHeader const header{.number = 1, .gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    std::vector<std::unique_ptr<callback_context>> contexts;
    contexts.reserve(2);
    for (bool const validation : {true, false}) {
        SCOPED_TRACE(validation);
        auto &ctx =
            *contexts.emplace_back(std::make_unique<callback_context>());
        auto future = ctx.promise.get_future();
        monad_eth_simulate_config const config{
            .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
            .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            .max_output_size = simulate_max_output_size,
            .validation = validation,
            .emit_native_transfer_logs = false};
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            1,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            state_overrides,
            block_overrides,
            complete_callback,
            (void *)&ctx);
        future.get();

        ASSERT_EQ(
            ctx.result->status_code, std::to_underlying(CallStatus::Success));
        auto const output = nlohmann::json::from_cbor(
            ctx.result->encoded_trace,
            ctx.result->encoded_trace + ctx.result->encoded_trace_len);
        EXPECT_EQ(output[0]["calls"][0]["status"], "0x1");
        EXPECT_EQ(output[0]["calls"][1]["status"], "0x1");
    }

    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

// An earlier call's 7702 authorization raises the authority's nonce to
// 2^64 - 1. Simulation does not check sender nonces, so without the
// state nonce bound call 1 would run and wrap the authority's nonce to
// 0. Both validation modes report "nonce exceeds max", as geth does.
TEST_F(EthCallFixture, eth_simulate_v1_authorization_raises_sender_nonce_to_max)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;
    constexpr auto max_nonce = std::numeric_limits<uint64_t>::max();
    auto const auth = sign_authorization(
        AuthorizationEntry{
            .sc = {.chain_id = uint256_t{20143}},
            .address = 0xdeadbeef00000000000000000000000000000000_address,
            .nonce = max_nonce - 1,
        },
        0x4c0883a69102937d6231471b5dbb6204fe5129617082792ae468d01a3f362318_bytes32);
    auto const authority = recover_authority(auth);
    ASSERT_TRUE(authority.has_value());

    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}},
            {*authority,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = max_nonce - 1}}}},
            {recipient,
             StateDelta{
                 .account =
                     {std::nullopt, Account{.balance = 0, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});
    for (uint64_t block_number = 1; block_number < 256; ++block_number) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = block_number});
    }

    auto *executor = create_executor(dbname.string());
    auto *const state_overrides = monad_state_override_vec_create(1);
    auto *const block_overrides = monad_block_override_vec_create(1);
    auto const rlp_senders = to_vec(rlp::encode_list2(rlp::encode_list2(
        rlp::encode_address(std::make_optional(sender)),
        rlp::encode_address(authority))));
    Transaction const with_auth{
        .sc = {.chain_id = devnet_chain_id},
        .max_fee_per_gas = 1,
        .gas_limit = 200'000,
        .value = uint256_t{1'000},
        .to = recipient,
        .type = TransactionType::eip7702,
        .max_priority_fee_per_gas = 0,
        .authorization_list = {auth},
    };
    Transaction const from_authority{
        .gas_limit = 100'000, .value = uint256_t{1}, .to = recipient};
    auto const rlp_calls = to_vec(rlp::encode_list2(rlp::encode_list2(
        rlp::encode_string2(rlp::encode_transaction(with_auth)),
        rlp::encode_string2(rlp::encode_transaction(from_authority)))));
    BlockHeader const header{.number = 1, .gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    std::vector<std::unique_ptr<callback_context>> contexts;
    contexts.reserve(2);
    for (bool const validation : {true, false}) {
        SCOPED_TRACE(validation);
        auto &ctx =
            *contexts.emplace_back(std::make_unique<callback_context>());
        auto future = ctx.promise.get_future();
        monad_eth_simulate_config const config{
            .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
            .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            .max_output_size = simulate_max_output_size,
            .validation = validation,
            .emit_native_transfer_logs = false};
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            1,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            state_overrides,
            block_overrides,
            complete_callback,
            (void *)&ctx);
        future.get();

        EXPECT_EQ(
            ctx.result->status_code, std::to_underlying(CallStatus::Rejected));
        EXPECT_STREQ(ctx.result->message, "nonce exceeds max");
    }

    auto const authority_account = tdb.read_account(*authority);
    ASSERT_TRUE(authority_account.has_value());
    EXPECT_EQ(authority_account->nonce, max_nonce - 1);
    monad_block_override_vec_destroy(block_overrides);
    monad_state_override_vec_destroy(state_overrides);
    monad_executor_destroy(executor);
}

// Following Geth, `validation: true` gives a simulated block without a
// base fee override its parent's base fee, meaning calls must cover it,
// whereas `validation: false` uses a base fee of 0. Synthetic blocks
// follow the same rule.
TEST_F(EthCallFixture, eth_simulate_v1_validation_controls_base_fee)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;
    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 100_ether, .nonce = 0}}}}},
        {},
        BlockHeader{.number = 0});
    for (uint64_t block_number = 1; block_number < 256; ++block_number) {
        commit_sequential(tdb, {}, {}, BlockHeader{.number = block_number});
    }

    auto *executor = create_executor(dbname.string());
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(rlp::encode_address(std::make_optional(sender)))));
    BlockHeader const header{
        .number = 1, .gas_limit = 200'000'000, .base_fee_per_gas = 100};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);
    Transaction const unpriced{.gas_limit = 100'000, .to = recipient};
    Transaction const priced{
        .max_fee_per_gas = 100, .gas_limit = 100'000, .to = recipient};

    struct TestCase
    {
        char const *name;
        bool validation;
        Transaction tx;
        std::optional<uint64_t> block_number;
        std::optional<uint8_t> base_fee;
        char const *error;
        std::vector<char const *> base_fees;
    };

    auto const test_cases = std::array{
        TestCase{
            "unpriced call",
            true,
            unpriced,
            std::nullopt,
            std::nullopt,
            "max fee less than base",
            {}},
        TestCase{
            "unpriced call",
            false,
            unpriced,
            std::nullopt,
            std::nullopt,
            nullptr,
            {"0x0"}},
        TestCase{
            "priced call",
            true,
            priced,
            std::nullopt,
            std::nullopt,
            nullptr,
            {"0x64"}},
        TestCase{
            "priced call",
            false,
            priced,
            std::nullopt,
            std::nullopt,
            nullptr,
            {"0x0"}},
        TestCase{
            "base fee override",
            true,
            priced,
            std::nullopt,
            7,
            nullptr,
            {"0x7"}},
        TestCase{
            "base fee override",
            false,
            priced,
            std::nullopt,
            7,
            nullptr,
            {"0x7"}},
        TestCase{
            "synthetic blocks",
            true,
            priced,
            4,
            std::nullopt,
            nullptr,
            {"0x64", "0x64", "0x64"}},
        TestCase{
            "synthetic blocks",
            false,
            priced,
            4,
            std::nullopt,
            nullptr,
            {"0x0", "0x0", "0x0"}},
    };

    std::vector<std::unique_ptr<callback_context>> contexts;
    contexts.reserve(test_cases.size());
    for (auto const &test_case : test_cases) {
        SCOPED_TRACE(std::format(
            "{}, validation={}", test_case.name, test_case.validation));
        auto const rlp_calls = to_vec(rlp::encode_list2(rlp::encode_list2(
            rlp::encode_string2(rlp::encode_transaction(test_case.tx)))));
        auto *const state_overrides = monad_state_override_vec_create(1);
        auto *const block_overrides = monad_block_override_vec_create(1);
        if (test_case.block_number.has_value()) {
            set_block_override_number_at(
                block_overrides, 0, *test_case.block_number);
        }
        if (test_case.base_fee.has_value()) {
            uint8_t base_fee[32] = {};
            base_fee[31] = *test_case.base_fee;
            set_block_override_base_fee_per_gas_at(
                block_overrides, 0, base_fee, sizeof(base_fee));
        }

        auto &ctx =
            *contexts.emplace_back(std::make_unique<callback_context>());
        auto future = ctx.promise.get_future();
        monad_eth_simulate_config const config{
            .chain_config = CHAIN_CONFIG_MONAD_DEVNET,
            .revision = MONAD_ETH_SIMULATE_REVISION_DEFAULT,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            .max_output_size = simulate_max_output_size,
            .validation = test_case.validation,
            .emit_native_transfer_logs = false};
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            header.number,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            state_overrides,
            block_overrides,
            complete_callback,
            (void *)&ctx);
        future.get();
        monad_block_override_vec_destroy(block_overrides);
        monad_state_override_vec_destroy(state_overrides);

        if (test_case.error != nullptr) {
            ASSERT_EQ(
                ctx.result->status_code,
                std::to_underlying(CallStatus::Rejected));
            EXPECT_STREQ(ctx.result->message, test_case.error);
            continue;
        }
        ASSERT_EQ(
            ctx.result->status_code, std::to_underlying(CallStatus::Success));

        auto const output = nlohmann::json::from_cbor(
            ctx.result->encoded_trace,
            ctx.result->encoded_trace + ctx.result->encoded_trace_len);
        ASSERT_EQ(output.size(), test_case.base_fees.size());
        for (size_t i = 0; i < output.size(); ++i) {
            EXPECT_EQ(output[i]["baseFeePerGas"], test_case.base_fees[i]);
        }
        EXPECT_EQ(output.back()["calls"][0]["status"], "0x1");
    }

    monad_executor_destroy(executor);
}

// Port of GeneralStateTests/stChainId/chainId.json::chainId. The
// fixture's `pre` accounts become state overrides and its `env` becomes
// block overrides on top of an empty world; zero-valued `pre` fields
// need no override. The simulation output omits storage, so a second
// block swaps in code that reads back the slot written by the fixture
// transaction. Mainnet would derive a pre-Berlin fork from the
// fixture's block 1 at timestamp 1000, so the fixture's fork is pinned.
TEST(EthCallFixtureNoDb, eth_simulate_v1_chain_id)
{
    using namespace monad::vm::utils;

    static constexpr Address coinbase =
        0x2adc25665018aa1fe0e6bc666dac8fc2697ff9ba_address;
    static constexpr Address contract =
        0x1000000000000000000000000000000000000000_address;
    static constexpr Address sender =
        0xa94f5374fce5edbc8e2a8697c15331677e6ebf0b_address;
    static constexpr bytes32_t prev_randao =
        0x0000000000000000000000000000000000000000000000000000000000020000_bytes32;
    static constexpr uint64_t block_gas_limit = 0x02540be400;
    static constexpr uint64_t block_timestamp = 0x03e8;
    static constexpr uint64_t tx_gas_limit = 0x05f5e100;

    // CHAINID PUSH1 0x01 SSTORE STOP
    auto const chain_id_code = from_hex("0x4660015500").value();

    // Returns the value of storage slot 1.
    auto const eb = evm_as::latest()
                        .push(1)
                        .sload()
                        .push0()
                        .mstore()
                        .push(32)
                        .push0()
                        .return_();
    ASSERT_TRUE(evm_as::validate(eb));
    std::vector<uint8_t> read_slot_code{};
    evm_as::compile(eb, read_slot_code);

    bytes32_t const sender_balance =
        store_be_as<bytes32_t>(0x3635c9adc5dea00000_u256);
    bytes32_t const base_fee = store_be_as<bytes32_t>(uint256_t{0x0a});

    auto *const executor = create_executor_without_db();

    Transaction const chain_id_tx{
        .max_fee_per_gas = 0x0a,
        .gas_limit = tx_gas_limit,
        .to = contract,
    };
    // Strict validation inherits the fixture block's base fee.
    Transaction const read_slot_tx{
        .max_fee_per_gas = 0x0a, .gas_limit = 100'000, .to = contract};

    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders = to_vec(rlp::encode_list2(
        rlp::encode_list2(enc_sender), rlp::encode_list2(enc_sender)));

    auto const rlp_calls = to_vec(rlp::encode_list2(
        rlp::encode_list2(
            rlp::encode_string2(rlp::encode_transaction(chain_id_tx))),
        rlp::encode_list2(
            rlp::encode_string2(rlp::encode_transaction(read_slot_tx)))));

    // The fixture block is block 1, so simulate on top of block 0.
    BlockHeader const header{};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *const so = monad_state_override_vec_create(2);
    add_override_address_at(so, 0, contract.bytes, sizeof(contract.bytes));
    set_override_code_at(
        so,
        0,
        contract.bytes,
        sizeof(contract.bytes),
        chain_id_code.data(),
        chain_id_code.size());
    add_override_address_at(so, 0, sender.bytes, sizeof(sender.bytes));
    set_override_balance_at(
        so,
        0,
        sender.bytes,
        sizeof(sender.bytes),
        sender_balance.bytes,
        sizeof(sender_balance.bytes));
    add_override_address_at(so, 1, contract.bytes, sizeof(contract.bytes));
    set_override_code_at(
        so,
        1,
        contract.bytes,
        sizeof(contract.bytes),
        read_slot_code.data(),
        read_slot_code.size());

    auto *const bo = monad_block_override_vec_create(2);
    set_block_override_number_at(bo, 0, 1);
    set_block_override_time_at(bo, 0, block_timestamp);
    set_block_override_gas_limit_at(bo, 0, block_gas_limit);
    set_block_override_fee_recipient_at(
        bo, 0, coinbase.bytes, sizeof(coinbase.bytes));
    set_block_override_prev_randao_at(
        bo, 0, prev_randao.bytes, sizeof(prev_randao.bytes));
    set_block_override_base_fee_per_gas_at(
        bo, 0, base_fee.bytes, sizeof(base_fee.bytes));

    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();

    monad_eth_simulate_config const config{
        .chain_config = CHAIN_CONFIG_ETHEREUM_MAINNET,
        .revision = std::to_underlying(EvmRevision::Cancun),
        .gas_limit = simulate_gas_limit,
        .max_blocks = simulate_max_blocks,
        .max_output_size = simulate_max_output_size,
        .validation = true,
        .emit_native_transfer_logs = false};
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        header.number,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so,
        bo,
        complete_callback,
        (void *)&ctx);
    f.get();

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success));
    ASSERT_TRUE(ctx.result->encoded_trace_len > 0);

    nlohmann::json const output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);

    ASSERT_EQ(output.size(), 2);

    auto const &block = output[0];
    EXPECT_EQ(block["number"], "0x1");
    EXPECT_EQ(block["timestamp"], std::format("0x{:x}", block_timestamp));
    EXPECT_EQ(block["gasLimit"], std::format("0x{:x}", block_gas_limit));
    EXPECT_EQ(block["miner"], std::format("0x{}", to_hex(coinbase)));
    EXPECT_EQ(block["mixHash"], std::format("0x{}", to_hex(prev_randao)));
    EXPECT_EQ(block["baseFeePerGas"], "0xa");

    ASSERT_EQ(block["calls"].size(), 1);
    auto const &call = block["calls"][0];
    EXPECT_EQ(call["status"], "0x1");
    EXPECT_EQ(call["returnData"], "0x");
    // Intrinsic 21000 + CHAINID 2 + PUSH1 3 + cold zero-to-nonzero
    // SSTORE 22100.
    EXPECT_EQ(call["gasUsed"], std::format("0x{:x}", 43'105));
    EXPECT_TRUE(call["logs"].empty());

    // The header is a complete Cancun header; only the state root is
    // not computed in simulation. The simulator only assigns the nonce, which
    // is already the sender's next nonce here, so the simulated transaction is
    // hashed exactly as given: zero signature, no chain id.
    EthereumMainnet const mainnet;
    auto const hex = [](bytes32_t const &bytes) {
        return std::format("0x{}", to_hex(bytes));
    };
    byte_string const encoded_tx = rlp::encode_transaction(chain_id_tx);
    ASSERT_EQ(block["transactions"].size(), 1);
    EXPECT_EQ(block["transactions"][0], hex(to_bytes(keccak256(encoded_tx))));
    BlockHeader const expected_header{
        .parent_hash = to_bytes(keccak256(rlp::encode_block_header(header))),
        .transactions_root = ordered_trie_root(std::array{encoded_tx}),
        .receipts_root = ordered_trie_root(std::array{
            rlp::encode_receipt(Receipt{.status = 1, .gas_used = 43'105})}),
        .prev_randao = prev_randao,
        .number = 1,
        .gas_limit = block_gas_limit,
        .gas_used = 43'105,
        .timestamp = block_timestamp,
        .beneficiary = coinbase,
        .base_fee_per_gas = uint256_t{0x0a},
        .withdrawals_root = NULL_ROOT,
        .blob_gas_used = 0,
        .excess_blob_gas = 0,
        .parent_beacon_block_root = bytes32_t{},
    };
    EXPECT_EQ(block["parentHash"], hex(expected_header.parent_hash));
    EXPECT_EQ(block["sha3Uncles"], hex(NULL_LIST_HASH));
    EXPECT_EQ(
        block["transactionsRoot"], hex(expected_header.transactions_root));
    EXPECT_EQ(block["receiptsRoot"], hex(expected_header.receipts_root));
    EXPECT_EQ(block["withdrawalsRoot"], hex(NULL_ROOT));
    EXPECT_EQ(
        block["hash"],
        hex(to_bytes(keccak256(rlp::encode_block_header(expected_header)))));

    // CHAINID reports the chain the simulation runs on.
    auto const expected_chain_id = std::format(
        "0x{}", to_hex(store_be_as<bytes32_t>(mainnet.get_chain_id())));
    ASSERT_EQ(output[1]["calls"].size(), 1);
    EXPECT_EQ(output[1]["calls"][0]["status"], "0x1");
    EXPECT_EQ(output[1]["calls"][0]["returnData"], expected_chain_id);

    monad_block_override_vec_destroy(bo);
    monad_state_override_vec_destroy(so);
    monad_executor_destroy(executor);
}

TEST(EthCallFixtureNoDb, eth_simulate_v1_pinned_revision_validation)
{
    auto *const executor = create_executor_without_db();

    // A single block without calls.
    auto const rlp_senders =
        to_vec(rlp::encode_list2(rlp::encode_list2(byte_string{})));
    auto const rlp_calls =
        to_vec(rlp::encode_list2(rlp::encode_list2(byte_string{})));
    BlockHeader const header{};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);
    auto *const so = monad_state_override_vec_create(1);
    auto *const bo = monad_block_override_vec_create(1);

    // The executor may still be completing a context's promise after
    // the waiter wakes, so contexts outlive the executor.
    std::vector<std::unique_ptr<callback_context>> contexts;
    auto const simulate = [&](monad_chain_config const chain_config,
                              int32_t const revision) {
        auto &ctx =
            *contexts.emplace_back(std::make_unique<callback_context>());
        boost::fibers::future<void> f = ctx.promise.get_future();
        monad_eth_simulate_config const config{
            .chain_config = chain_config,
            .revision = revision,
            .gas_limit = simulate_gas_limit,
            .max_blocks = simulate_max_blocks,
            .max_output_size = simulate_max_output_size,
            .validation = true,
            .emit_native_transfer_logs = false};
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            header.number,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            so,
            bo,
            complete_callback,
            (void *)&ctx);
        f.get();
        return std::make_pair(
            ctx.result->status_code,
            std::string{
                ctx.result->message == nullptr ? "" : ctx.result->message});
    };

    EXPECT_EQ(
        simulate(CHAIN_CONFIG_MONAD_DEVNET, MONAD_ETH_SIMULATE_REVISION_DEFAULT)
            .first,
        std::to_underlying(CallStatus::Success));

    auto const [monad_status, monad_message] = simulate(
        CHAIN_CONFIG_MONAD_DEVNET, std::to_underlying(EvmRevision::Cancun));
    EXPECT_EQ(monad_status, std::to_underlying(CallStatus::InternalError));
    EXPECT_EQ(
        monad_message, "revision pinning is only supported on Ethereum chains");

    for (int32_t const rev :
         {std::to_underlying(EvmRevision::Istanbul),
          std::to_underlying(EvmRevision::Experimental),
          1000}) {
        auto const [status, message] =
            simulate(CHAIN_CONFIG_ETHEREUM_MAINNET, rev);
        EXPECT_EQ(status, std::to_underlying(CallStatus::InternalError)) << rev;
        EXPECT_EQ(message, "pinned revision is not supported") << rev;
    }

    monad_block_override_vec_destroy(bo);
    monad_state_override_vec_destroy(so);
    monad_executor_destroy(executor);
}

// A simulated Ethereum block carries exactly the header fields of its
// fork, so its hash is that of the fork's canonical header, and it
// reports exactly those fields. The state root is not computed in
// simulation. The request system contracts are
// stubs that return no requests, so blocks from Prague onwards carry
// the hash of an empty request list.
TEST(EthCallFixtureNoDb, eth_simulate_v1_ethereum_header_fields)
{
    auto *const executor = create_executor_without_db();

    // A single block without calls.
    auto const rlp_senders =
        to_vec(rlp::encode_list2(rlp::encode_list2(byte_string{})));
    auto const rlp_calls =
        to_vec(rlp::encode_list2(rlp::encode_list2(byte_string{})));
    BlockHeader const header{};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);
    auto *const so = monad_state_override_vec_create(1);
    std::vector<uint8_t> const stop_code{0x00};
    set_code_override_at(so, 0, withdrawal_request_address, stop_code);
    set_code_override_at(so, 0, consolidation_request_address, stop_code);
    auto *const bo = monad_block_override_vec_create(1);

    BlockHeader const berlin{
        .parent_hash = to_bytes(keccak256(rlp::encode_block_header(header))),
        .number = 1,
        .timestamp = 1,
    };
    BlockHeader london = berlin;
    london.base_fee_per_gas = 0;
    BlockHeader shanghai = london;
    shanghai.withdrawals_root = NULL_ROOT;
    BlockHeader cancun = shanghai;
    cancun.blob_gas_used = 0;
    cancun.excess_blob_gas = 0;
    cancun.parent_beacon_block_root = bytes32_t{};
    BlockHeader prague = cancun;
    // sha256 of the empty request list.
    prague.requests_hash =
        0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855_bytes32;
    BlockHeader amsterdam = prague;
    amsterdam.block_access_list_hash = bytes32_t{};
    amsterdam.slot_number = 0;

    struct TestCase
    {
        EvmRevision revision;
        BlockHeader expected;
    };

    std::array const test_cases{
        TestCase{EvmRevision::Berlin, berlin},
        TestCase{EvmRevision::London, london},
        TestCase{EvmRevision::Paris, london},
        TestCase{EvmRevision::Shanghai, shanghai},
        TestCase{EvmRevision::Cancun, cancun},
        TestCase{EvmRevision::Prague, prague},
        TestCase{EvmRevision::Osaka, prague},
        TestCase{EvmRevision::Amsterdam, amsterdam},
    };

    // The executor may still be completing a context's promise after
    // the waiter wakes, so contexts outlive the executor.
    std::vector<std::unique_ptr<callback_context>> contexts;
    for (auto const &test_case : test_cases) {
        SCOPED_TRACE(to_string(test_case.revision));
        auto config = default_simulate_config(CHAIN_CONFIG_ETHEREUM_MAINNET);
        config.revision = std::to_underlying(test_case.revision);
        auto &ctx =
            *contexts.emplace_back(std::make_unique<callback_context>());
        boost::fibers::future<void> f = ctx.promise.get_future();
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            header.number,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            so,
            bo,
            complete_callback,
            (void *)&ctx);
        f.get();

        ASSERT_EQ(
            ctx.result->status_code, std::to_underlying(CallStatus::Success));
        nlohmann::json const output = nlohmann::json::from_cbor(
            ctx.result->encoded_trace,
            ctx.result->encoded_trace + ctx.result->encoded_trace_len);
        ASSERT_EQ(output.size(), 1);
        EXPECT_EQ(
            output[0]["hash"],
            std::format(
                "0x{}",
                to_hex(to_bytes(
                    keccak256(rlp::encode_block_header(test_case.expected))))));
        // The reported fields are exactly those of the hashed header.
        EXPECT_EQ(header_from_json(output[0]), test_case.expected);
    }

    monad_block_override_vec_destroy(bo);
    monad_state_override_vec_destroy(so);
    monad_executor_destroy(executor);
}

// Simulation processes EIP-7685 requests without validating the
// header's requests hash, and the simulated header carries the computed
// hash.
TEST(EthCallFixtureNoDb, eth_simulate_v1_ethereum_requests_hash)
{
    auto *const executor = create_executor_without_db();

    // A single block without calls.
    auto const rlp_senders =
        to_vec(rlp::encode_list2(rlp::encode_list2(byte_string{})));
    auto const rlp_calls =
        to_vec(rlp::encode_list2(rlp::encode_list2(byte_string{})));
    BlockHeader const header{};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    // The withdrawal request contract returns the single byte 0x2a as
    // its request data: PUSH1 0x2a PUSH1 0 MSTORE8 PUSH1 1 PUSH1 0
    // RETURN.
    std::vector<uint8_t> const withdrawal_request_code{
        0x60, 0x2a, 0x60, 0x00, 0x53, 0x60, 0x01, 0x60, 0x00, 0xf3};
    std::vector<uint8_t> const stop_code{0x00};
    auto *const so = monad_state_override_vec_create(1);
    set_code_override_at(
        so, 0, withdrawal_request_address, withdrawal_request_code);
    set_code_override_at(so, 0, consolidation_request_address, stop_code);
    auto *const bo = monad_block_override_vec_create(1);

    std::array<BlockRequest, 1> const requests{
        BlockRequest{.type = 0x01, .data = byte_string{0x2a}}};
    bytes32_t const requests_hash = compute_requests_hash(requests);
    ASSERT_NE(requests_hash, compute_requests_hash({}));
    BlockHeader const expected{
        .parent_hash = to_bytes(keccak256(rlp::encode_block_header(header))),
        .number = 1,
        .timestamp = 1,
        .base_fee_per_gas = 0,
        .withdrawals_root = NULL_ROOT,
        .blob_gas_used = 0,
        .excess_blob_gas = 0,
        .parent_beacon_block_root = bytes32_t{},
        .requests_hash = requests_hash,
    };

    auto config = default_simulate_config(CHAIN_CONFIG_ETHEREUM_MAINNET);
    config.revision = std::to_underlying(EvmRevision::Prague);
    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        header.number,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so,
        bo,
        complete_callback,
        (void *)&ctx);
    f.get();
    monad_executor_destroy(executor);

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success))
        << ctx.result->message;
    nlohmann::json const output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);
    ASSERT_EQ(output.size(), 1);
    EXPECT_EQ(
        output[0]["hash"],
        std::format(
            "0x{}",
            to_hex(to_bytes(keccak256(rlp::encode_block_header(expected))))));

    monad_block_override_vec_destroy(bo);
    monad_state_override_vec_destroy(so);
}

// EIP-7708 blocks already log native transfers, so traceTransfers adds no
// 0xeeee log.
TEST(EthCallFixtureNoDb, eth_simulate_v1_ethereum_trace_transfers_amsterdam)
{
    using namespace monad::vm::utils;

    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address emitter =
        0x00000000000000000000000000000000feedface_address;
    static constexpr uint256_t topic = 0x1234;

    auto const emitter_eb = evm_as::latest().log1(0, 0, topic).stop();
    ASSERT_TRUE(evm_as::validate(emitter_eb));
    std::vector<uint8_t> emitter_code{};
    evm_as::compile(emitter_eb, emitter_code);

    Transaction const tx{
        .gas_limit = 1'000'000,
        .value = 1_ether,
        .to = emitter,
    };
    auto const enc_sender = rlp::encode_address(std::make_optional(sender));
    auto const rlp_senders =
        to_vec(rlp::encode_list2(rlp::encode_list2(enc_sender)));
    auto const enc_tx = rlp::encode_string2(rlp::encode_transaction(tx));
    auto const rlp_calls = to_vec(rlp::encode_list2(rlp::encode_list2(enc_tx)));
    BlockHeader const header{.gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *const executor = create_executor_without_db();
    auto *const so = monad_state_override_vec_create(1);
    bytes32_t const balance = store_be_as<bytes32_t>(uint256_t{10_ether});
    add_override_address_at(so, 0, sender.bytes, sizeof(sender.bytes));
    set_override_balance_at(
        so,
        0,
        sender.bytes,
        sizeof(sender.bytes),
        balance.bytes,
        sizeof(balance.bytes));
    set_code_override_at(so, 0, emitter, emitter_code);
    std::vector<uint8_t> const stop_code{0x00};
    set_code_override_at(so, 0, withdrawal_request_address, stop_code);
    set_code_override_at(so, 0, consolidation_request_address, stop_code);
    auto *const bo = monad_block_override_vec_create(1);

    auto config = default_simulate_config(CHAIN_CONFIG_ETHEREUM_MAINNET);
    config.revision = std::to_underlying(EvmRevision::Amsterdam);
    config.emit_native_transfer_logs = true;
    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        header.number,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so,
        bo,
        complete_callback,
        (void *)&ctx);
    f.get();
    monad_executor_destroy(executor);

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success))
        << ctx.result->message;
    nlohmann::json const output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);
    ASSERT_EQ(output.size(), 1);
    ASSERT_EQ(output[0]["calls"].size(), 1);
    ASSERT_EQ(output[0]["calls"][0]["status"], "0x1");

    auto const hex = [](auto const &bytes) {
        return std::format("0x{}", to_hex(bytes));
    };
    auto const &logs = output[0]["calls"][0]["logs"];
    ASSERT_EQ(logs.size(), 2);
    EXPECT_EQ(logs[0]["address"], hex(ETH_SYSTEM_ADDRESS));
    EXPECT_EQ(
        logs[0]["topics"],
        nlohmann::json::array(
            {hex(transfer_sig),
             hex(abi_encode_address(sender)),
             hex(abi_encode_address(emitter))}));
    EXPECT_EQ(logs[0]["data"], hex(store_be_as<bytes32_t>(1_ether)));
    EXPECT_EQ(logs[0]["logIndex"], "0x0");
    EXPECT_EQ(logs[1]["address"], hex(emitter));
    EXPECT_EQ(logs[1]["logIndex"], "0x1");

    Receipt::Bloom bloom{};
    populate_bloom(
        bloom,
        Receipt::Log{
            .topics =
                {transfer_sig,
                 abi_encode_address(sender),
                 abi_encode_address(emitter)},
            .address = ETH_SYSTEM_ADDRESS});
    populate_bloom(
        bloom,
        Receipt::Log{
            .topics = {store_be_as<bytes32_t>(topic)}, .address = emitter});
    EXPECT_EQ(
        output[0]["logsBloom"],
        hex(byte_string_view{bloom.data(), bloom.size()}));

    monad_block_override_vec_destroy(bo);
    monad_state_override_vec_destroy(so);
}

// Simulated withdrawals are reported with the field names of the
// execution-apis `Withdrawal` schema, which geth also uses.
TEST(EthCallFixtureNoDb, eth_simulate_v1_ethereum_withdrawals)
{
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;

    auto *const executor = create_executor_without_db();

    // A single block without calls.
    auto const rlp_senders =
        to_vec(rlp::encode_list2(rlp::encode_list2(byte_string{})));
    auto const rlp_calls =
        to_vec(rlp::encode_list2(rlp::encode_list2(byte_string{})));
    BlockHeader const header{};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);

    auto *const so = monad_state_override_vec_create(1);
    auto *const bo = monad_block_override_vec_create(1);
    add_block_override_withdrawal_at(
        bo, 0, 1, 2, 3, recipient.bytes, sizeof(recipient.bytes));

    // Shanghai is the first fork with withdrawals (EIP-4895).
    auto config = default_simulate_config(CHAIN_CONFIG_ETHEREUM_MAINNET);
    config.revision = std::to_underlying(EvmRevision::Shanghai);
    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_senders),
        to_byte_view(rlp_calls),
        header.number,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so,
        bo,
        complete_callback,
        (void *)&ctx);
    f.get();
    monad_executor_destroy(executor);

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success))
        << ctx.result->message;
    nlohmann::json const output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);
    ASSERT_EQ(output.size(), 1);
    nlohmann::json const expected_withdrawal{
        {"index", "0x1"},
        {"validatorIndex", "0x2"},
        {"amount", "0x3"},
        {"address", std::format("0x{}", to_hex(recipient))},
    };
    ASSERT_EQ(output[0]["withdrawals"].size(), 1);
    EXPECT_EQ(output[0]["withdrawals"][0], expected_withdrawal);

    monad_block_override_vec_destroy(bo);
    monad_state_override_vec_destroy(so);
}

// Simulation rejects a block whose blob gas exceeds the maximum of the
// pinned fork's blob schedule (EIP-4844, raised by EIP-7691 in Prague).
// `execute_block` does not check this limit, so the simulated header
// preparation must.
TEST(EthCallFixtureNoDb, eth_simulate_v1_ethereum_blob_gas_above_limit)
{
    static constexpr Address sender =
        0x00000000000000000000000000000000deadbeef_address;
    static constexpr Address recipient =
        0x00000000000000000000000000000000feedface_address;
    // A versioned hash carrying the KZG version byte.
    static constexpr bytes32_t blob_hash =
        0x0100000000000000000000000000000000000000000000000000000000000000_bytes32;
    static constexpr uint64_t cancun_max_blobs =
        CANCUN_BLOB_SCHEDULE.max_blobs_per_block;
    static constexpr uint64_t prague_max_blobs =
        PRAGUE_BLOB_SCHEDULE.max_blobs_per_block;
    // Each of two such transactions is within the limit, but their sum
    // is not.
    static constexpr uint64_t cancun_split_blobs = cancun_max_blobs / 2 + 1;

    struct TestCase
    {
        char const *name;
        EvmRevision revision;
        // The number of blobs carried by each transaction in the block.
        std::vector<uint64_t> blobs_per_tx;
        bool rejected;
    };

    std::array const test_cases{
        TestCase{
            "Cancun at limit", EvmRevision::Cancun, {cancun_max_blobs}, false},
        TestCase{
            "Cancun above limit",
            EvmRevision::Cancun,
            {cancun_max_blobs + 1},
            true},
        TestCase{
            "Cancun above limit across transactions",
            EvmRevision::Cancun,
            {cancun_split_blobs, cancun_split_blobs},
            true},
        TestCase{
            "Prague at limit", EvmRevision::Prague, {prague_max_blobs}, false},
        TestCase{
            "Prague above limit",
            EvmRevision::Prague,
            {prague_max_blobs + 1},
            true},
    };

    BlockHeader const header{.gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);
    auto const encoded_sender = rlp::encode_address(std::make_optional(sender));

    auto *const executor = create_executor_without_db();
    auto *const so = monad_state_override_vec_create(1);
    bytes32_t const balance = store_be_as<bytes32_t>(uint256_t{1_ether});
    add_override_address_at(so, 0, sender.bytes, sizeof(sender.bytes));
    set_override_balance_at(
        so,
        0,
        sender.bytes,
        sizeof(sender.bytes),
        balance.bytes,
        sizeof(balance.bytes));
    std::vector<uint8_t> const stop_code{0x00};
    set_code_override_at(so, 0, withdrawal_request_address, stop_code);
    set_code_override_at(so, 0, consolidation_request_address, stop_code);
    auto *const bo = monad_block_override_vec_create(1);

    // The executor may still be completing a context's promise after
    // the waiter wakes, so contexts outlive the executor.
    std::vector<std::unique_ptr<callback_context>> contexts;
    for (auto const &test_case : test_cases) {
        SCOPED_TRACE(test_case.name);

        byte_string encoded_senders;
        byte_string encoded_calls;
        for (uint64_t const num_blobs : test_case.blobs_per_tx) {
            Transaction const tx{
                .sc = {.chain_id = mainnet_chain_id},
                .gas_limit = 100'000,
                .to = recipient,
                .type = TransactionType::eip4844,
                .max_fee_per_blob_gas = 1,
                .blob_versioned_hashes =
                    std::vector<bytes32_t>(num_blobs, blob_hash),
            };
            encoded_senders += encoded_sender;
            encoded_calls += rlp::encode_string2(rlp::encode_transaction(tx));
        }
        auto const rlp_senders =
            to_vec(rlp::encode_list2(rlp::encode_list2(encoded_senders)));
        auto const rlp_calls =
            to_vec(rlp::encode_list2(rlp::encode_list2(encoded_calls)));

        auto config = default_simulate_config(CHAIN_CONFIG_ETHEREUM_MAINNET);
        config.revision = std::to_underlying(test_case.revision);
        auto &ctx =
            *contexts.emplace_back(std::make_unique<callback_context>());
        boost::fibers::future<void> f = ctx.promise.get_future();
        monad_executor_eth_simulate_submit(
            executor,
            &config,
            to_byte_view(rlp_senders),
            to_byte_view(rlp_calls),
            header.number,
            to_byte_view(rlp_header),
            to_byte_view(rlp_block_id),
            to_byte_view(rlp_finalized_id),
            so,
            bo,
            complete_callback,
            (void *)&ctx);
        f.get();

        if (test_case.rejected) {
            EXPECT_EQ(
                ctx.result->status_code,
                std::to_underlying(CallStatus::Rejected));
            EXPECT_STREQ(ctx.result->message, "gas above limit");
            continue;
        }
        ASSERT_EQ(
            ctx.result->status_code, std::to_underlying(CallStatus::Success))
            << ctx.result->message;
        nlohmann::json const output = nlohmann::json::from_cbor(
            ctx.result->encoded_trace,
            ctx.result->encoded_trace + ctx.result->encoded_trace_len);
        ASSERT_EQ(output.size(), 1);
        auto const &calls = output[0]["calls"];
        ASSERT_EQ(calls.size(), test_case.blobs_per_tx.size());
        for (auto const &call : calls) {
            EXPECT_EQ(call["status"], "0x1");
        }
    }

    monad_block_override_vec_destroy(bo);
    monad_state_override_vec_destroy(so);
    monad_executor_destroy(executor);
}

// A synthetic block that fills a block number gap is prepared under its
// own fork, which may differ from the base block's. Here the base block
// and the first simulated block are Shanghai blocks on Ethereum mainnet,
// and the synthetic block after them is the first Cancun block, so it
// must carry a parent beacon block root (EIP-4788).
TEST(EthCallFixtureNoDb, eth_simulate_v1_synthetic_block_crosses_fork)
{
    static constexpr uint64_t cancun = eth_forks::CANCUN_ACTIVATION_TIMESTAMP;
    static constexpr Address beacon_roots =
        0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02_address;

    BlockHeader const header{
        .number = 1, .gas_limit = 200'000'000, .timestamp = cancun - 2};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);
    // Two blocks without calls.
    auto const rlp_empty_blocks = to_vec(rlp::encode_list2(
        rlp::encode_list2(byte_string{}), rlp::encode_list2(byte_string{})));

    auto *const executor = create_executor_without_db();
    // The beacon root is only stored when the EIP-4788 contract exists.
    // State overrides apply after the synthetic blocks preceding their
    // block, so the contract is deployed by the first block.
    auto *const so = monad_state_override_vec_create(2);
    std::vector<uint8_t> const stop_code{0x00};
    set_code_override_at(so, 0, beacon_roots, stop_code);
    // Skipping a block number after the first block inserts one synthetic
    // block.
    auto *const bo = monad_block_override_vec_create(2);
    set_block_override_number_at(bo, 1, header.number + 3);

    auto const config = default_simulate_config(CHAIN_CONFIG_ETHEREUM_MAINNET);
    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_empty_blocks),
        to_byte_view(rlp_empty_blocks),
        header.number,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so,
        bo,
        complete_callback,
        (void *)&ctx);
    f.get();
    monad_executor_destroy(executor);

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success))
        << ctx.result->message;
    nlohmann::json const output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);
    ASSERT_EQ(output.size(), 3);
    EXPECT_EQ(output[0]["timestamp"], std::format("0x{:x}", cancun - 1));
    EXPECT_EQ(output[1]["number"], "0x3");
    EXPECT_EQ(output[1]["timestamp"], std::format("0x{:x}", cancun));
    EXPECT_EQ(output[2]["number"], "0x4");

    monad_block_override_vec_destroy(bo);
    monad_state_override_vec_destroy(so);
}

// Like a real Monad block, every simulated Monad block, synthetic or
// user-defined, carries an empty withdrawal list, whose root is
// `NULL_ROOT`. Each block reports exactly the fields of its hashed
// header, and its parent hash is the hash reported for its predecessor.
TEST(EthCallFixtureNoDb, eth_simulate_v1_monad_withdrawals_root)
{
    BlockHeader const header{.number = 1, .gas_limit = 200'000'000};
    auto const rlp_header = to_vec(rlp::encode_block_header(header));
    auto const rlp_block_id = to_vec(rlp_finalized_id);
    // A single block without calls.
    auto const rlp_empty_blocks =
        to_vec(rlp::encode_list2(rlp::encode_list2(byte_string{})));

    auto *const executor = create_executor_without_db();
    auto *const so = monad_state_override_vec_create(1);
    // Skipping two block numbers inserts two synthetic blocks.
    auto *const bo = monad_block_override_vec_create(1);
    set_block_override_number_at(bo, 0, header.number + 3);

    auto const config = default_simulate_config(CHAIN_CONFIG_MONAD_DEVNET);
    struct callback_context ctx;
    boost::fibers::future<void> f = ctx.promise.get_future();
    monad_executor_eth_simulate_submit(
        executor,
        &config,
        to_byte_view(rlp_empty_blocks),
        to_byte_view(rlp_empty_blocks),
        header.number,
        to_byte_view(rlp_header),
        to_byte_view(rlp_block_id),
        to_byte_view(rlp_finalized_id),
        so,
        bo,
        complete_callback,
        (void *)&ctx);
    f.get();
    monad_executor_destroy(executor);

    ASSERT_EQ(ctx.result->status_code, std::to_underlying(CallStatus::Success))
        << ctx.result->message;
    nlohmann::json const output = nlohmann::json::from_cbor(
        ctx.result->encoded_trace,
        ctx.result->encoded_trace + ctx.result->encoded_trace_len);
    ASSERT_EQ(output.size(), 3);
    std::string const null_root = std::format("0x{}", to_hex(NULL_ROOT));
    for (size_t i = 0; i < output.size(); ++i) {
        SCOPED_TRACE(std::format("block {}", i));
        EXPECT_EQ(output[i]["withdrawalsRoot"], null_root);
        EXPECT_EQ(
            output[i]["hash"],
            std::format(
                "0x{}",
                to_hex(to_bytes(keccak256(
                    rlp::encode_block_header(header_from_json(output[i])))))));
        if (i > 0) {
            EXPECT_EQ(output[i]["parentHash"], output[i - 1]["hash"]);
        }
    }

    monad_block_override_vec_destroy(bo);
    monad_state_override_vec_destroy(so);
}
