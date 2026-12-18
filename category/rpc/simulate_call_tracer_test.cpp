// Copyright (C) 2025-26 Category Labs, Inc.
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

#include <category/core/address.hpp>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/hex.hpp>
#include <category/core/int.hpp>
#include <category/core/keccak.hpp>
#include <category/core/monad_exception.hpp>
#include <category/execution/ethereum/block_hash_buffer.hpp>
#include <category/execution/ethereum/chain/chain.hpp>
#include <category/execution/ethereum/chain/ethereum_mainnet.hpp>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/contract/abi_encode.hpp>
#include <category/execution/ethereum/core/contract/abi_signatures.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/db/trie_db.hpp>
#include <category/execution/ethereum/db/util.hpp>
#include <category/execution/ethereum/execute_transaction.hpp>
#include <category/execution/ethereum/native_transfer_log.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state2/state_deltas.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/state_host.hpp>
#include <category/execution/ethereum/trace/call_frame.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/types/incarnation.hpp>
#include <category/execution/monad/chain/monad_chain.hpp>
#include <category/rpc/simulate_call_tracer.hpp>
#include <category/vm/code.hpp>
#include <category/vm/evm/call_status.hpp>
#include <category/vm/evm/message.hpp>
#include <category/vm/evm/result.hpp>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/tx_context.hpp>
#include <category/vm/utils/evm-as.hpp> // IWYU pragma: keep
#include <category/vm/utils/evm-as/builder.hpp>
#include <category/vm/vm.hpp>
#include <monad/test/traits_test.hpp>

#include <gtest/gtest.h>

#include <test_resource_data.h>

#include <cstddef>
#include <cstdint>
#include <limits>
#include <memory>
#include <optional>
#include <span>
#include <utility>
#include <variant>
#include <vector>

using namespace monad;
using namespace monad::literals;
using namespace monad::test;

namespace
{
    constexpr auto a = 0x5353535353535353535353535353535353535353_address;
    constexpr auto b = 0xbebebebebebebebebebebebebebebebebebebebe_address;
    constexpr auto c = 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3_address;

    uint8_t const input[] = {'i'};
    Transaction const tx{.gas_limit = 10'000u};
    vm::Result const success{CallStatus::Success};
    vm::Result const revert{CallStatus::Revert};

    Receipt::Log real_log(Address const &address)
    {
        return Receipt::Log{.address = address};
    }

    Receipt::Log
    transfer_log(Address const &from, Address const &to, uint256_t const &value)
    {
        return make_native_transfer_log(
            SIMULATE_NATIVE_TOKEN_LOG_ADDRESS, from, to, value);
    }

    std::vector<Receipt::Log> merge(
        std::vector<Receipt::Log> const &real_logs,
        std::vector<TransferLog> const &transfer_logs)
    {
        std::vector<Receipt::Log> logs;
        for_each_simulate_log(
            real_logs, transfer_logs, [&](Receipt::Log const &log) {
                logs.push_back(log);
            });
        return logs;
    }

    // The logs eth_simulate returns for a transaction.
    std::vector<Receipt::Log>
    simulate_logs(State &state, SimulateCallTracer &call_tracer)
    {
        std::vector<Receipt::Log> const real_logs{
            state.logs().begin(), state.logs().end()};
        auto const transfer_logs = call_tracer.take_transfer_logs();
        EXPECT_EQ(transfer_logs.real_log_count, real_logs.size());
        return merge(real_logs, transfer_logs.logs);
    }
}

TEST(SimulateCallTracer, logs_interleave_in_call_order)
{
    std::vector<CallFrame> call_frames;
    SimulateCallTracer call_tracer{
        tx, call_frames, std::numeric_limits<size_t>::max()};
    call_tracer.set_trace_transfers(true);

    vm::Message msg{.input_data = input};
    call_tracer.on_enter(msg);
    call_tracer.on_log(real_log(a));
    call_tracer.on_native_transfer(a, b, 1);
    msg.depth = 1;
    call_tracer.on_enter(msg);
    call_tracer.on_native_transfer(b, c, 2);
    call_tracer.on_log(real_log(b));
    call_tracer.on_exit(success);
    call_tracer.on_log(real_log(c));
    call_tracer.on_exit(success);

    auto const transfer_logs = call_tracer.take_transfer_logs();
    EXPECT_EQ(transfer_logs.real_log_count, 3);
    EXPECT_EQ(
        merge({real_log(a), real_log(b), real_log(c)}, transfer_logs.logs),
        (std::vector{
            real_log(a),
            transfer_log(a, b, 1),
            transfer_log(b, c, 2),
            real_log(b),
            real_log(c)}));
}

TEST(SimulateCallTracer, failed_call_drops_its_logs)
{
    std::vector<CallFrame> call_frames;
    SimulateCallTracer call_tracer{
        tx, call_frames, std::numeric_limits<size_t>::max()};
    call_tracer.set_trace_transfers(true);

    vm::Message msg{.input_data = input};
    call_tracer.on_enter(msg);
    call_tracer.on_native_transfer(a, b, 1);
    call_tracer.on_log(real_log(a));
    msg.depth = 1;
    call_tracer.on_enter(msg);
    call_tracer.on_native_transfer(b, c, 2);
    call_tracer.on_log(real_log(b));
    call_tracer.on_exit(revert);
    call_tracer.on_native_transfer(a, c, 3);
    call_tracer.on_log(real_log(c));
    call_tracer.on_exit(success);

    auto const transfer_logs = call_tracer.take_transfer_logs();
    EXPECT_EQ(transfer_logs.real_log_count, 2);
    EXPECT_EQ(
        merge({real_log(a), real_log(c)}, transfer_logs.logs),
        (std::vector{
            transfer_log(a, b, 1),
            real_log(a),
            transfer_log(a, c, 3),
            real_log(c)}));
}

TEST(SimulateCallTracer, failed_call_drops_its_successful_inner_calls)
{
    std::vector<CallFrame> call_frames;
    SimulateCallTracer call_tracer{
        tx, call_frames, std::numeric_limits<size_t>::max()};
    call_tracer.set_trace_transfers(true);

    vm::Message msg{.input_data = input};
    call_tracer.on_enter(msg);
    call_tracer.on_log(real_log(a));
    msg.depth = 1;
    call_tracer.on_enter(msg);
    call_tracer.on_native_transfer(a, b, 1);
    msg.depth = 2;
    call_tracer.on_enter(msg);
    call_tracer.on_native_transfer(b, c, 2);
    call_tracer.on_log(real_log(b));
    call_tracer.on_exit(success);
    call_tracer.on_exit(revert);
    call_tracer.on_native_transfer(a, c, 3);
    call_tracer.on_log(real_log(c));
    call_tracer.on_exit(success);

    auto const transfer_logs = call_tracer.take_transfer_logs();
    EXPECT_EQ(transfer_logs.real_log_count, 2);
    EXPECT_EQ(
        merge({real_log(a), real_log(c)}, transfer_logs.logs),
        (std::vector{real_log(a), transfer_log(a, c, 3), real_log(c)}));
}

TEST(SimulateCallTracer, failed_top_level_call_leaves_no_logs)
{
    std::vector<CallFrame> call_frames;
    SimulateCallTracer call_tracer{
        tx, call_frames, std::numeric_limits<size_t>::max()};
    call_tracer.set_trace_transfers(true);

    call_tracer.on_enter(vm::Message{.input_data = input});
    call_tracer.on_native_transfer(a, b, 1);
    call_tracer.on_log(real_log(a));
    call_tracer.on_exit(revert);

    auto const transfer_logs = call_tracer.take_transfer_logs();
    EXPECT_EQ(transfer_logs.real_log_count, 0);
    EXPECT_TRUE(transfer_logs.logs.empty());
}

TEST(SimulateCallTracer, self_transfer_has_no_log)
{
    std::vector<CallFrame> call_frames;
    SimulateCallTracer call_tracer{
        tx, call_frames, std::numeric_limits<size_t>::max()};
    call_tracer.set_trace_transfers(true);

    call_tracer.on_enter(vm::Message{.input_data = input});
    call_tracer.on_native_transfer(a, a, 1);
    call_tracer.on_exit(success);

    EXPECT_TRUE(call_tracer.take_transfer_logs().logs.empty());
    ASSERT_TRUE(call_frames[0].logs.has_value());
    EXPECT_TRUE(call_frames[0].logs->empty());
}

TEST(SimulateCallTracer, no_transfer_logs_when_off)
{
    std::vector<CallFrame> call_frames;
    SimulateCallTracer call_tracer{
        tx, call_frames, std::numeric_limits<size_t>::max()};

    call_tracer.on_enter(vm::Message{.input_data = input});
    call_tracer.on_native_transfer(a, b, 1);
    call_tracer.on_exit(success);

    EXPECT_TRUE(call_tracer.take_transfer_logs().logs.empty());
    ASSERT_TRUE(call_frames[0].logs.has_value());
    EXPECT_TRUE(call_frames[0].logs->empty());
}

TEST(SimulateCallTracer, call_frames_get_the_transfer_log)
{
    std::vector<CallFrame> call_frames;
    SimulateCallTracer call_tracer{
        tx, call_frames, std::numeric_limits<size_t>::max()};
    call_tracer.set_trace_transfers(true);

    call_tracer.on_enter(vm::Message{.input_data = input});
    call_tracer.on_native_transfer(a, b, 1);
    call_tracer.on_exit(success);

    ASSERT_EQ(call_frames.size(), 1);
    ASSERT_TRUE(call_frames[0].logs.has_value());
    EXPECT_EQ(
        *call_frames[0].logs,
        (std::vector<CallFrame::Log>{{transfer_log(a, b, 1), 0}}));
}

TEST(SimulateCallTracer, reset_keeps_trace_transfers)
{
    std::vector<CallFrame> call_frames;
    SimulateCallTracer call_tracer{
        tx, call_frames, std::numeric_limits<size_t>::max()};
    call_tracer.set_trace_transfers(true);

    call_tracer.on_enter(vm::Message{.input_data = input});
    call_tracer.on_native_transfer(a, b, 1);
    call_tracer.on_log(real_log(a));
    call_tracer.reset();

    call_tracer.on_enter(vm::Message{.input_data = input});
    call_tracer.on_native_transfer(a, c, 2);
    call_tracer.on_exit(success);

    auto const transfer_logs = call_tracer.take_transfer_logs();
    EXPECT_EQ(transfer_logs.real_log_count, 0);
    EXPECT_EQ(
        merge({}, transfer_logs.logs), std::vector{transfer_log(a, c, 2)});
}

TEST(SimulateCallTracer, take_transfer_logs_with_open_call_throws)
{
    std::vector<CallFrame> call_frames;
    SimulateCallTracer call_tracer{
        tx, call_frames, std::numeric_limits<size_t>::max()};

    call_tracer.on_enter(vm::Message{.input_data = input});
    EXPECT_THROW(call_tracer.take_transfer_logs(), MonadException);
}

TEST(SimulateCallTracer, merge_order)
{
    std::vector<TransferLog> const transfer_logs{
        {.real_logs_before = 0, .log = transfer_log(a, b, 1)},
        {.real_logs_before = 1, .log = transfer_log(a, b, 2)},
        {.real_logs_before = 1, .log = transfer_log(a, b, 3)},
        {.real_logs_before = 2, .log = transfer_log(a, b, 4)},
    };
    EXPECT_EQ(
        merge({real_log(a), real_log(b)}, transfer_logs),
        (std::vector{
            transfer_log(a, b, 1),
            real_log(a),
            transfer_log(a, b, 2),
            transfer_log(a, b, 3),
            real_log(b),
            transfer_log(a, b, 4)}));
}

TYPED_TEST(TraitsTest, simulate_v1_trace)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    TrieDb tdb{db};
    vm::VM vm;

    commit_sequential(
        tdb,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = std::numeric_limits<uint256_t>::max()}}}},
             {ADDR_B,
              StateDelta{.account = {std::nullopt, Account{.balance = 0}}}}}),
        Code{},
        BlockHeader{});

    BlockState bs{tdb, vm};
    Incarnation const incarnation{0, 0};
    State s{bs, incarnation};

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 1'000'000,
        .value = 1'000'000,
        .to = ADDR_B,
    };

    auto const &sender = ADDR_A;
    auto const &beneficiary = ADDR_A;

    vm::TxContext const tx_context{};
    BlockHashBufferFinalized const buffer{};
    std::vector<CallFrame> call_frames;
    SimulateCallTracer call_tracer{
        tx, call_frames, std::numeric_limits<size_t>::max()};
    call_tracer.set_trace_transfers(!TestFixture::Trait::eip_7708_active());

    uint256_t base_fee{0};

    trace::StateTracer noop_state_tracer = std::monostate{};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    constexpr std::span<std::optional<Address> const> authorities_empty{};

    StateHost<typename TestFixture::Trait> host{
        call_tracer,
        noop_state_tracer,
        tx_context,
        buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx,
    };

    auto const result =
        ExecuteTransactionNoValidation<typename TestFixture::Trait>(
            EthereumMainnet{},
            tx,
            sender,
            authorities_empty,
            BlockHeader{.beneficiary = beneficiary})(s, host);

    EXPECT_TRUE(result.status_code == CallStatus::Success);
    EXPECT_EQ(call_frames.size(), 1);

    CallFrame const expected{
        .type = CallType::CALL,
        .flags = 0,
        .from = sender,
        .to = ADDR_B,
        .value = 1'000'000,
        .gas = 1'000'000,
        .gas_used = 21'000,
        .status = CallStatus::Success,
        .depth = 0,
        .logs = std::vector<CallFrame::Log>{{
            {
                .data =
                    byte_string{store_be_as<bytes32_t, uint256_t>(1'000'000)},
                .topics =
                    std::vector{
                        0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef_bytes32,
                        0x0000000000000000000000000000000000000000000000000000000000000100_bytes32,
                        0x0000000000000000000000000000000000000000000000000000000000000101_bytes32,
                    },
                .address = TestFixture::Trait::eip_7708_active()
                               ? ETH_SYSTEM_ADDRESS
                               : SIMULATE_NATIVE_TOKEN_LOG_ADDRESS,
            },
            0,
        }},
    };

    EXPECT_EQ(call_frames[0], expected);
    EXPECT_EQ(
        simulate_logs(s, call_tracer), std::vector{expected.logs->at(0).log});
}

TYPED_TEST(TraitsTest, simulate_v1_trace_selfdestruct)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    TrieDb tdb{db};
    vm::VM vm;

    // selfdestruct(ADDR_C): PUSH2 0x0102, SELFDESTRUCT
    static_assert(ADDR_C == 0x0000000000000000000000000000000000000102_address);
    auto const code = from_hex("0x610102FF").value();
    auto const icode = vm::make_shared_intercode(code);
    auto const code_hash = to_bytes(keccak256(code));

    commit_sequential(
        tdb,
        StateDeltas(
            {{ADDR_C,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = std::numeric_limits<uint256_t>::max()}}}},
             {ADDR_B,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 1000u, .code_hash = code_hash}}}}}),
        Code{
            {code_hash, icode},
        },
        BlockHeader{});

    BlockState bs{tdb, vm};
    Incarnation const incarnation{0, 0};
    State s{bs, incarnation};

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 1'000'000,
        .value = 0,
        .to = ADDR_B,
    };

    auto const &sender = ADDR_C;
    auto const &beneficiary = ADDR_C;

    vm::TxContext const tx_context{};
    BlockHashBufferFinalized const buffer{};
    std::vector<CallFrame> call_frames;
    SimulateCallTracer call_tracer{
        tx, call_frames, std::numeric_limits<size_t>::max()};
    call_tracer.set_trace_transfers(!TestFixture::Trait::eip_7708_active());

    uint256_t base_fee{0};

    trace::StateTracer noop_state_tracer = std::monostate{};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    constexpr std::span<std::optional<Address> const> authorities_empty{};

    StateHost<typename TestFixture::Trait> host{
        call_tracer,
        noop_state_tracer,
        tx_context,
        buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx,
    };

    auto const result =
        ExecuteTransactionNoValidation<typename TestFixture::Trait>(
            EthereumMainnet{},
            tx,
            sender,
            authorities_empty,
            BlockHeader{.beneficiary = beneficiary})(s, host);

    EXPECT_TRUE(result.status_code == CallStatus::Success);
    ASSERT_EQ(call_frames.size(), 2);
    EXPECT_EQ(call_frames[0].type, CallType::CALL);
    EXPECT_EQ(call_frames[1].type, CallType::SELFDESTRUCT);
    EXPECT_EQ(call_frames[1].value, 1000u);

    // The Transfer log appears in the parent CALL frame
    ASSERT_TRUE(call_frames[0].logs.has_value());
    ASSERT_EQ(call_frames[0].logs->size(), 1);

    CallFrame::Log const expected_log{
        {
            .data = byte_string{store_be_as<bytes32_t, uint256_t>(1000)},
            .topics =
                std::vector{
                    0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef_bytes32,
                    0x0000000000000000000000000000000000000000000000000000000000000101_bytes32,
                    0x0000000000000000000000000000000000000000000000000000000000000102_bytes32,
                },
            .address = TestFixture::Trait::eip_7708_active()
                           ? ETH_SYSTEM_ADDRESS
                           : SIMULATE_NATIVE_TOKEN_LOG_ADDRESS,
        },
        1, // position: after the selfdestruct sub-frame
    };

    EXPECT_EQ(call_frames[0].logs->at(0), expected_log);
    EXPECT_EQ(simulate_logs(s, call_tracer), std::vector{expected_log.log});
}

TYPED_TEST(TraitsTest, simulate_v1_trace_selfdestruct_zero_balance)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    TrieDb tdb{db};
    vm::VM vm;

    // selfdestruct(ADDR_C): PUSH2 0x0102, SELFDESTRUCT
    static_assert(ADDR_C == 0x0000000000000000000000000000000000000102_address);
    auto const code = from_hex("0x610102FF").value();
    auto const icode = vm::make_shared_intercode(code);
    auto const code_hash = to_bytes(keccak256(code));

    commit_sequential(
        tdb,
        StateDeltas(
            {{ADDR_C,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = std::numeric_limits<uint256_t>::max()}}}},
             {ADDR_B,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 0u, .code_hash = code_hash}}}}}),
        Code{
            {code_hash, icode},
        },
        BlockHeader{});

    BlockState bs{tdb, vm};
    Incarnation const incarnation{0, 0};
    State s{bs, incarnation};

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 1'000'000,
        .value = 0,
        .to = ADDR_B,
    };

    auto const &sender = ADDR_C;
    auto const &beneficiary = ADDR_C;

    vm::TxContext const tx_context{};
    BlockHashBufferFinalized const buffer{};
    std::vector<CallFrame> call_frames;
    SimulateCallTracer call_tracer{
        tx, call_frames, std::numeric_limits<size_t>::max()};
    call_tracer.set_trace_transfers(!TestFixture::Trait::eip_7708_active());

    uint256_t base_fee{0};

    trace::StateTracer noop_state_tracer = std::monostate{};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    constexpr std::span<std::optional<Address> const> authorities_empty{};

    StateHost<typename TestFixture::Trait> host{
        call_tracer,
        noop_state_tracer,
        tx_context,
        buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx,
    };

    auto const result =
        ExecuteTransactionNoValidation<typename TestFixture::Trait>(
            EthereumMainnet{},
            tx,
            sender,
            authorities_empty,
            BlockHeader{.beneficiary = beneficiary})(s, host);

    EXPECT_TRUE(result.status_code == CallStatus::Success);
    ASSERT_EQ(call_frames.size(), 2);
    EXPECT_EQ(call_frames[0].type, CallType::CALL);
    EXPECT_EQ(call_frames[1].type, CallType::SELFDESTRUCT);
    EXPECT_EQ(call_frames[1].value, 0u);

    // No Transfer event emitted when balance is zero
    ASSERT_TRUE(call_frames[0].logs.has_value());
    EXPECT_TRUE(call_frames[0].logs->empty());
    EXPECT_TRUE(simulate_logs(s, call_tracer).empty());
}

TYPED_TEST(TraitsTest, simulate_v1_trace_multiple_selfdestructs)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    TrieDb tdb{db};
    vm::VM vm;

    static constexpr Address TX_SENDER_ADDR =
        0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_address;
    static constexpr Address INTERMEDIARY_CONTRACT_ADDR =
        0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb_address;
    static constexpr Address SELFDESTRUCT_CONTRACT_ADDR =
        0xcccccccccccccccccccccccccccccccccccccccc_address;

    // The idea here is to check that when multiple selfdestruct happen during
    // the same transaction, then multiple corresponding Transfer events are
    // emitted. The setup is as follows:
    // 1. We have a SELFDESTRUCT CONTRACT, which has code that simply
    // selfdestructs itself, sending all its balance to the caller.
    // 2. We have an INTERMEDIARY CONTRACT, which calls the SELFDESTRUCT
    // CONTRACT twice. First time it calls with zero value, and the second time
    // it calls with value 1'000'000, effectively resurrecting the SELFDESTRUCT
    // CONTRACT.
    // 3. We have TX SENDER, which initially sends a transaction to the
    // INTERMEDIARY CONTRACT.

    using traits = typename TestFixture::Trait;
    using namespace vm::utils;

    auto const [selfdestruct_contract, selfdestruct_code_hash] =
        [&]() -> std::pair<vm::SharedIntercode, bytes32_t> {
        auto eb = evm_as::EvmBuilder<traits>();
        std::vector<uint8_t> bytecode{};
        evm_as::compile(eb.caller().selfdestruct(), bytecode);
        return {
            vm::make_shared_intercode(bytecode),
            to_bytes(
                keccak256(byte_string_view{bytecode.data(), bytecode.size()}))};
    }();

    auto const [intermediary_contract, intermediary_code_hash] =
        [&]() -> std::pair<vm::SharedIntercode, bytes32_t> {
        using namespace vm::utils::evm_as::sugar;
        auto eb = evm_as::EvmBuilder<traits>();
        std::vector<uint8_t> bytecode;
        evm_as::compile(
            eb.call({.gas = 1'000'000, .address = SELFDESTRUCT_CONTRACT_ADDR})
                .pop()
                .call(
                    {.gas = 1'000'000,
                     .address = SELFDESTRUCT_CONTRACT_ADDR,
                     .value = 1'000'000})
                .pop()
                .stop(),
            bytecode);
        return {
            vm::make_shared_intercode(bytecode),
            to_bytes(
                keccak256(byte_string_view{bytecode.data(), bytecode.size()}))};
    }();

    commit_sequential(
        tdb,
        StateDeltas(
            {{TX_SENDER_ADDR,
              StateDelta{
                  .account =
                      {std::nullopt, Account{.balance = 1'000'000'000'000u}}}},
             {INTERMEDIARY_CONTRACT_ADDR,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 1'000'000'000u,
                           .code_hash = intermediary_code_hash}}}},
             {SELFDESTRUCT_CONTRACT_ADDR,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 1'000'000,
                           .code_hash = selfdestruct_code_hash}}}}})

            ,
        Code{
            {intermediary_code_hash, intermediary_contract},
            {selfdestruct_code_hash, selfdestruct_contract},
        },
        BlockHeader{});

    BlockState bs{tdb, vm};
    Incarnation const incarnation{0, 0};
    State s{bs, incarnation};

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 10'000'000,
        .value = 0,
        .to = INTERMEDIARY_CONTRACT_ADDR,
    };

    vm::TxContext const tx_context{};
    BlockHashBufferFinalized const buffer{};
    std::vector<CallFrame> call_frames;
    SimulateCallTracer call_tracer{
        tx, call_frames, std::numeric_limits<size_t>::max()};
    call_tracer.set_trace_transfers(!TestFixture::Trait::eip_7708_active());

    uint256_t base_fee{0};

    trace::StateTracer noop_state_tracer = std::monostate{};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    constexpr std::span<std::optional<Address> const> authorities_empty{};

    StateHost<typename TestFixture::Trait> host{
        call_tracer,
        noop_state_tracer,
        tx_context,
        buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx,
    };

    auto const result =
        ExecuteTransactionNoValidation<typename TestFixture::Trait>(
            EthereumMainnet{},
            tx,
            TX_SENDER_ADDR,
            authorities_empty,
            BlockHeader{})(s, host);

    EXPECT_EQ(result.status_code, CallStatus::Success);

    ASSERT_EQ(call_frames.size(), 5);
    ASSERT_TRUE(call_frames[0].logs.has_value());
    ASSERT_EQ(call_frames[0].logs->size(), 0);
    EXPECT_EQ(call_frames[0].type, CallType::CALL);

    ASSERT_TRUE(call_frames[1].logs.has_value());
    ASSERT_EQ(call_frames[1].logs->size(), 1);
    EXPECT_EQ(call_frames[1].type, CallType::CALL);

    ASSERT_TRUE(call_frames[2].logs.has_value());
    ASSERT_EQ(call_frames[2].logs->size(), 0);
    EXPECT_EQ(call_frames[2].type, CallType::SELFDESTRUCT);

    ASSERT_TRUE(call_frames[3].logs.has_value());
    ASSERT_EQ(call_frames[3].logs->size(), 2);
    EXPECT_EQ(call_frames[3].type, CallType::CALL);

    ASSERT_TRUE(call_frames[4].logs.has_value());
    ASSERT_EQ(call_frames[4].logs->size(), 0);
    EXPECT_EQ(call_frames[4].type, CallType::SELFDESTRUCT);

    static constexpr auto transfer_signature =
        abi_encode_event_signature("Transfer(address,address,uint256)");

    // call_frames[1].logs[0] should contain a Transfer event from
    // `SELFDESTRUCT_CONTRACT_ADDR` to `INTERMEDIARY_CONTRACT_ADDR` with value
    // 1'000'000 due to the selfdestruct.
    {
        std::vector<bytes32_t> const expected_topics{
            transfer_signature,
            abi_encode_address(SELFDESTRUCT_CONTRACT_ADDR),
            abi_encode_address(INTERMEDIARY_CONTRACT_ADDR),
        };

        byte_string const expected_data =
            from_hex("0x00000000000000000000000000000000000000000000000000000"
                     "000000F4240")
                .value(); // 1'000'000 in hex (left padded)

        EXPECT_EQ(
            call_frames[1].logs->at(0).log.address,
            traits::eip_7708_active() ? ETH_SYSTEM_ADDRESS
                                      : SIMULATE_NATIVE_TOKEN_LOG_ADDRESS);
        EXPECT_EQ(call_frames[1].logs->at(0).log.topics, expected_topics);
        EXPECT_EQ(call_frames[1].logs->at(0).log.data, expected_data);
    }

    std::vector<CallFrame::Log> const &logs = *call_frames[3].logs;

    // call_frames[3].logs[0] should contain a Transfer event from
    // `INTERMEDIARY_CONTRACT_ADDR` to `SELFDESTRUCT_CONTRACT_ADDR` with value
    // 1'000'000 due to the call, which revives the selfdestruct contract.
    {
        std::vector<bytes32_t> const expected_topics{
            transfer_signature,
            abi_encode_address(INTERMEDIARY_CONTRACT_ADDR),
            abi_encode_address(SELFDESTRUCT_CONTRACT_ADDR)};

        byte_string const expected_data =
            from_hex("0x00000000000000000000000000000000000000000000000000000"
                     "000000F4240")
                .value(); // 1'000'000 in hex (left padded)

        EXPECT_EQ(
            logs[0].log.address,
            traits::eip_7708_active() ? ETH_SYSTEM_ADDRESS
                                      : SIMULATE_NATIVE_TOKEN_LOG_ADDRESS);
        EXPECT_EQ(logs[0].log.topics, expected_topics);
        EXPECT_EQ(logs[0].log.data, expected_data);
    }
    // call_frames[3].logs[1] should contain a Transfer event from
    // `SELFDESTRUCT_CONTRACT_ADDR` to `INTERMEDIARY_CONTRACT_ADDR` with value
    // 1'000'000 due to the selfdestruct.
    {
        std::vector<bytes32_t> const expected_topics{
            transfer_signature,
            abi_encode_address(SELFDESTRUCT_CONTRACT_ADDR),
            abi_encode_address(INTERMEDIARY_CONTRACT_ADDR),
        };

        byte_string const expected_data =
            from_hex("0x00000000000000000000000000000000000000000000000000000"
                     "000000F4240")
                .value(); // 1'000'000 in hex (left padded)

        EXPECT_EQ(
            logs[1].log.address,
            traits::eip_7708_active() ? ETH_SYSTEM_ADDRESS
                                      : SIMULATE_NATIVE_TOKEN_LOG_ADDRESS);
        EXPECT_EQ(logs[1].log.topics, expected_topics);
        EXPECT_EQ(logs[1].log.data, expected_data);
    }
    EXPECT_EQ(
        simulate_logs(s, call_tracer),
        (std::vector{
            call_frames[1].logs->at(0).log, logs[0].log, logs[1].log}));
}

// Like `simulate_v1_trace_multiple_selfdestructs`, but with no intermediary
// contract.
TYPED_TEST(TraitsTest, simulate_v1_trace_multiple_selfdestructs_recursive)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    TrieDb tdb{db};
    vm::VM vm;

    static constexpr Address TX_SENDER_ADDR =
        0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_address;
    static constexpr Address SELFDESTRUCT_CONTRACT_ADDR =
        0xcccccccccccccccccccccccccccccccccccccccc_address;

    // The idea here is to check that when multiple recursive selfdestructs
    // happen during the same transaction, *no* Transfer events are
    // emitted. The setup is as follows:
    // 1. We have a SELFDESTRUCT CONTRACT, when invoked with calldata != 0x00
    // self-destructs, transferring its balance to its caller (itself).
    // 2. We have TX SENDER, which initially sends a transaction to the
    // SELFDESTRUCT CONTRACT.

    using traits = typename TestFixture::Trait;
    using namespace vm::utils;

    auto const [selfdestruct_contract, selfdestruct_code_hash] =
        [&]() -> std::pair<vm::SharedIntercode, bytes32_t> {
        using namespace vm::utils::evm_as::sugar;
        auto eb = evm_as::EvmBuilder<traits>();
        std::vector<uint8_t> bytecode{};
        // In pseudocode:
        // clang-format off
        // if calldataload(0) == 0x00:
        //     call(address(), 0)
        //     call(address(), 0)
        // else:
        //     selfdestruct(address())
        // clang-format on
        evm_as::compile(
            eb.mstore(
                  0,
                  // non-zero value such that subsequent calls
                  // go-to the selfdestruct branch
                  std::numeric_limits<uint256_t>::max())
                .push(0)
                .calldataload()
                .iszero()
                .jumpi(".CALL_SEQUENCE")
                .address()
                .selfdestruct()
                .jumpdest(".CALL_SEQUENCE")
                .call(
                    {.gas = 1'000'000,
                     .address = SELFDESTRUCT_CONTRACT_ADDR,
                     .args_size = sizeof(uint256_t)})
                .pop()
                .call(
                    {.gas = 1'000'000,
                     .address = SELFDESTRUCT_CONTRACT_ADDR,
                     .args_size = sizeof(uint256_t)})
                .pop()
                .stop(),
            bytecode);
        return {
            vm::make_shared_intercode(bytecode),
            to_bytes(
                keccak256(byte_string_view{bytecode.data(), bytecode.size()}))};
    }();

    commit_sequential(
        tdb,
        StateDeltas(
            {{TX_SENDER_ADDR,
              StateDelta{
                  .account =
                      {std::nullopt, Account{.balance = 1'000'000'000'000UL}}}},
             {SELFDESTRUCT_CONTRACT_ADDR,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 1'000'000UL,
                           .code_hash = selfdestruct_code_hash}}}}})

            ,
        Code{
            {selfdestruct_code_hash, selfdestruct_contract},
        },
        BlockHeader{});

    BlockState bs{tdb, vm};
    Incarnation const incarnation{0, 0};
    State s{bs, incarnation};

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 10'000'000,
        .value = 0,
        .to = SELFDESTRUCT_CONTRACT_ADDR};

    vm::TxContext const tx_context{};
    BlockHashBufferFinalized const buffer{};
    std::vector<CallFrame> call_frames;
    SimulateCallTracer call_tracer{
        tx, call_frames, std::numeric_limits<size_t>::max()};
    call_tracer.set_trace_transfers(!TestFixture::Trait::eip_7708_active());

    uint256_t base_fee{0};

    trace::StateTracer noop_state_tracer = std::monostate{};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    constexpr std::span<std::optional<Address> const> authorities_empty{};

    StateHost<typename TestFixture::Trait> host{
        call_tracer,
        noop_state_tracer,
        tx_context,
        buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx,
    };

    auto const result =
        ExecuteTransactionNoValidation<typename TestFixture::Trait>(
            EthereumMainnet{},
            tx,
            TX_SENDER_ADDR,
            authorities_empty,
            BlockHeader{})(s, host);

    EXPECT_EQ(result.status_code, CallStatus::Success);

    // As in `simulate_v1_trace_multiple_selfdestructs`, there are 5 call
    // frames, but in this case no logs should be emitted because the sender and
    // the beneficiary are the same.
    ASSERT_EQ(call_frames.size(), 5);
    ASSERT_TRUE(call_frames[0].logs.has_value());
    ASSERT_EQ(call_frames[0].logs->size(), 0);
    EXPECT_EQ(call_frames[0].type, CallType::CALL);

    ASSERT_TRUE(call_frames[1].logs.has_value());
    ASSERT_EQ(call_frames[1].logs->size(), 0);
    EXPECT_EQ(call_frames[1].type, CallType::CALL);

    ASSERT_TRUE(call_frames[2].logs.has_value());
    ASSERT_EQ(call_frames[2].logs->size(), 0);
    EXPECT_EQ(call_frames[2].type, CallType::SELFDESTRUCT);
    // The frame reports the balance read before the guard, at every revision.
    EXPECT_EQ(call_frames[2].value, 1'000'000);

    ASSERT_TRUE(call_frames[3].logs.has_value());
    ASSERT_EQ(call_frames[3].logs->size(), 0);
    EXPECT_EQ(call_frames[3].type, CallType::CALL);

    ASSERT_TRUE(call_frames[4].logs.has_value());
    ASSERT_EQ(call_frames[4].logs->size(), 0);
    EXPECT_EQ(call_frames[4].type, CallType::SELFDESTRUCT);
    // Destructs to itself twice with matching incarnations. Pre-8246 the first
    // burns the balance, so this frame reports zero; under EIP-8246 nothing is
    // destroyed and it sees the full balance.
    if constexpr (TestFixture::Trait::eip_8246_active()) {
        EXPECT_EQ(call_frames[4].value, 1'000'000);
    }
    else {
        EXPECT_EQ(call_frames[4].value, 0);
    }
    EXPECT_TRUE(simulate_logs(s, call_tracer).empty());
}

TYPED_TEST(TraitsTest, simulate_v1_trace_transfers)
{
    static_assert(TestFixture::Trait::evm_rev() >= EvmRevision::Byzantium);

    // This test checks that no events are emitted for self-transfers.
    // Furthermore, it checks that:
    // * CALL: emits an event with value to non-self
    // * CALLCODE: no event emission, when calling with value (because it would
    // be a self-transfer)
    // * DELEGATECALL: no event emission
    // * STATICCALL: no event emission
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    TrieDb tdb{db};
    vm::VM vm;

    static constexpr Address ADDR_A =
        0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_address;
    static constexpr Address ADDR_B =
        0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb_address;

    using traits = typename TestFixture::Trait;
    using namespace vm::utils;

    auto const [a_contract, a_code_hash] =
        [&]() -> std::pair<vm::SharedIntercode, bytes32_t> {
        using namespace vm::utils::evm_as::sugar;
        auto eb = evm_as::EvmBuilder<traits>();
        std::vector<uint8_t> bytecode{};
        evm_as::compile(
            eb.push(0)
                .calldataload()
                .dup(1)
                .iszero()
                .jumpi(".CALL")
                .dup(1)
                .push(1)
                .eq()
                .jumpi(".CALLCODE")
                .dup(1)
                .push(2)
                .eq()
                .jumpi(".DELEGATECALL")
                .push(3)
                .eq()
                .jumpi(".STATICCALL")
                .revert() // invalid input
                .jumpdest(".CALL")
                .call({.gas = 1'000'000, .address = ADDR_B, .value = 1})
                .pop()
                .stop()
                .jumpdest(".CALLCODE")
                .callcode({.gas = 1'000'000, .address = ADDR_B, .value = 1})
                .pop()
                .stop()
                .jumpdest(".DELEGATECALL")
                .delegatecall({.gas = 1'000'000, .address = ADDR_B})
                .pop()
                .stop()
                .jumpdest(".STATICCALL")
                .staticcall({.gas = 1'000'000, .address = ADDR_B})
                .pop()
                .stop(),
            bytecode);
        return {
            vm::make_shared_intercode(bytecode),
            to_bytes(
                keccak256(byte_string_view{bytecode.data(), bytecode.size()}))};
    }();

    commit_sequential(
        tdb,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 1'000'000'000'000UL,
                           .code_hash = a_code_hash}}}},
             {ADDR_B,
              StateDelta{.account = {std::nullopt, Account{.balance = 1UL}}}}})

            ,
        Code{{a_code_hash, a_contract}},
        BlockHeader{});

    for (uint8_t i = 0; i <= 3; i++) {
        BlockState bs{tdb, vm};
        Incarnation const incarnation{0, 0};
        State s{bs, incarnation};

        byte_string calldata(32, 0);
        calldata[31] = i; // 0 for CALL, 1 for CALLCODE, 2 for DELEGATECALL, 3
                          // for STATICCALL

        Transaction const tx{
            .max_fee_per_gas = 1,
            .gas_limit = 10'000'000,
            .value = 1,
            .to = ADDR_A,
            .data = calldata};

        vm::TxContext const tx_context{};
        BlockHashBufferFinalized const buffer{};
        std::vector<CallFrame> call_frames;
        SimulateCallTracer call_tracer{
            tx, call_frames, std::numeric_limits<size_t>::max()};
        call_tracer.set_trace_transfers(!TestFixture::Trait::eip_7708_active());

        uint256_t base_fee{0};

        trace::StateTracer noop_state_tracer = std::monostate{};
        auto const chain_ctx =
            ChainContext<typename TestFixture::Trait>::debug_empty();
        constexpr std::span<std::optional<Address> const> authorities_empty{};

        StateHost<typename TestFixture::Trait> host{
            call_tracer,
            noop_state_tracer,
            tx_context,
            buffer,
            s,
            tx,
            base_fee,
            0,
            chain_ctx,
        };

        auto const result =
            ExecuteTransactionNoValidation<typename TestFixture::Trait>(
                EthereumMainnet{},
                tx,
                ADDR_A,
                authorities_empty,
                BlockHeader{})(s, host);

        EXPECT_EQ(result.status_code, CallStatus::Success);

        if (i == 0) { // CALL
            ASSERT_EQ(call_frames.size(), 2);
            EXPECT_EQ(call_frames[0].type, CallType::CALL);
            ASSERT_TRUE(call_frames[0].logs.has_value());
            ASSERT_EQ(call_frames[0].logs->size(), 0);

            ASSERT_TRUE(call_frames[1].logs.has_value());
            EXPECT_EQ(call_frames[1].type, CallType::CALL);
            ASSERT_TRUE(call_frames[1].logs.has_value());
            ASSERT_EQ(call_frames[1].logs->size(), 1);

            std::vector<bytes32_t> const expected_topics{
                abi_encode_event_signature("Transfer(address,address,uint256)"),
                abi_encode_address(ADDR_A),
                abi_encode_address(ADDR_B)};

            EXPECT_EQ(
                call_frames[1].logs->at(0).log.address,
                traits::eip_7708_active() ? ETH_SYSTEM_ADDRESS
                                          : SIMULATE_NATIVE_TOKEN_LOG_ADDRESS);
            EXPECT_EQ(call_frames[1].logs->at(0).log.topics, expected_topics);

            byte_string const expected_data =
                from_hex("0x0000000000000000000000000000000000000000000000000"
                         "000000000000001")
                    .value();

            EXPECT_EQ(call_frames[1].logs->at(0).log.data, expected_data);
            EXPECT_EQ(
                simulate_logs(s, call_tracer),
                std::vector{call_frames[1].logs->at(0).log});
        }
        else { // CALLCODE, DELEGATECALL, or STATICCALL
            ASSERT_EQ(call_frames.size(), 2);
            EXPECT_EQ(call_frames[0].type, CallType::CALL);
            ASSERT_TRUE(call_frames[0].logs.has_value());
            ASSERT_EQ(call_frames[0].logs->size(), 0);

            ASSERT_TRUE(call_frames[1].logs.has_value());
            switch (i) {
            case 1:
                EXPECT_EQ(call_frames[1].type, CallType::CALLCODE);
                break;
            case 2:
                EXPECT_EQ(call_frames[1].type, CallType::DELEGATECALL);
                break;
            case 3:
                // STATICCALL
                EXPECT_EQ(call_frames[1].type, CallType::CALL);
                break;
            default:
                ASSERT_TRUE(false) << "invalid call type";
            }
            ASSERT_TRUE(call_frames[1].logs.has_value());
            EXPECT_EQ(call_frames[1].logs->size(), 0);
            EXPECT_TRUE(simulate_logs(s, call_tracer).empty());
        }
    }
}
