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
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/types/incarnation.hpp>
#include <category/execution/monad/chain/monad_chain.hpp>
#include <category/vm/code.hpp>
#include <category/vm/evm/call_status.hpp>
#include <category/vm/evm/message.hpp>
#include <category/vm/evm/result.hpp>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/tx_context.hpp>
#include <category/vm/utils/evm-as.hpp>
#include <category/vm/utils/evm-as.hpp> // IWYU pragma: keep
#include <category/vm/utils/evm-as/builder.hpp>
#include <category/vm/vm.hpp>
#include <monad/test/recording_call_tracer.hpp>
#include <monad/test/traits_test.hpp>

#include <nlohmann/json.hpp>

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
    uint8_t const input[] = {'i', 'n', 'p', 'u', 't'};
    uint8_t const output[] = {'o', 'u', 't', 'p', 'u', 't'};
    static Transaction const tx{.gas_limit = 10'000u};

    constexpr auto a = 0x5353535353535353535353535353535353535353_address;
    constexpr auto b = 0xbebebebebebebebebebebebebebebebebebebebe_address;

    // The receipt's logs (State::store_log) must match the frame's.
    void expect_receipt_logs_match(
        State &state, std::vector<CallFrame::Log> const &frame_logs)
    {
        ASSERT_EQ(state.logs().size(), frame_logs.size());
        for (size_t i = 0; i < frame_logs.size(); ++i) {
            EXPECT_EQ(state.logs()[i], frame_logs[i].log);
        }
    }
}

TEST(CallFrame, to_json)
{
    CallFrame const call_frame{
        .type = CallType::CALL,
        .from = a,
        .to = std::make_optional(b),
        .value = 20'901u,
        .gas = 100'000u,
        .gas_used = 21'000u,
        .input = byte_string{},
        .status = CallStatus::Success,
    };

    auto const *const json_str = R"(
    {
        "from":"0x5353535353535353535353535353535353535353",
        "gas":"0x186a0",
        "gasUsed":"0x5208",
        "input":"0x",
        "to":"0xbebebebebebebebebebebebebebebebebebebebe",
        "type":"CALL",
        "value":"0x51a5",
        "depth":0,
        "calls":[],
        "output":"0x"
    })";

    EXPECT_EQ(to_json(call_frame), nlohmann::json::parse(json_str));
}

TEST(CallTrace, enter_and_exit)
{
    vm::Message msg{.input_data = input};
    vm::Result const res{};

    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{tx, call_frames};
    {
        msg.depth = 0;
        call_tracer.on_enter(msg);
        {
            msg.depth = 1;
            call_tracer.on_enter(msg);
            call_tracer.on_exit(res);
        }
        call_tracer.on_exit(res);
    }

    EXPECT_EQ(call_frames.size(), 2);
    EXPECT_EQ(call_frames[0].depth, 0);
    EXPECT_EQ(call_frames[1].depth, 1);
}

TEST(CallTrace, initial_capacity_is_bounded_by_size_limit)
{
    constexpr size_t max_size = 2 * sizeof(CallFrame);
    std::vector<CallFrame> call_frames;
    CallTracer const call_tracer{tx, call_frames, max_size};

    EXPECT_GE(call_frames.capacity(), 2);
    EXPECT_LT(call_frames.capacity(), 128);
}

TEST(CallTrace, unlimited_size_uses_target_initial_capacity)
{
    std::vector<CallFrame> call_frames;
    CallTracer const call_tracer{tx, call_frames};

    EXPECT_LE(call_frames.capacity(), 128);
}

TEST(CallTrace, size_limit_is_checked_explicitly)
{
    Transaction const tx{};
    std::vector<CallFrame> frames;
    CallTracer tracer{tx, frames, 0};
    vm::Message const msg{};

    EXPECT_NO_THROW(tracer.on_enter(msg));
    EXPECT_NO_THROW(tracer.on_exit(vm::Result{CallStatus::Success, 0, 0}));
    EXPECT_NO_THROW(tracer.on_finish(0));
    EXPECT_THROW(tracer.check_size_limit(), MonadException);
    EXPECT_THROW(tracer.to_json(), MonadException);

    tracer.reset();
    EXPECT_NO_THROW(tracer.check_size_limit());
}

TEST(CallTrace, frame_size_limit_throws_on_check)
{
    vm::Message msg{.input_data = input, .input_size = sizeof(input)};

    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{tx, call_frames, sizeof(CallFrame) + sizeof(input)};

    msg.depth = 0;
    call_tracer.on_enter(msg);

    msg.depth = 1;
    EXPECT_NO_THROW(call_tracer.on_enter(msg));
    EXPECT_EQ(call_frames.size(), 1);
    EXPECT_NO_THROW(call_tracer.on_finish(1'000));
    EXPECT_THROW(call_tracer.check_size_limit(), MonadException);
}

TEST(CallTrace, zero_size_limit_throws_on_check)
{
    vm::Message msg{.input_data = input, .input_size = sizeof(input)};

    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{tx, call_frames, 0};

    msg.depth = 0;
    EXPECT_NO_THROW(call_tracer.on_enter(msg));
    EXPECT_TRUE(call_frames.empty());
    EXPECT_NO_THROW(call_tracer.on_finish(1'000));
    EXPECT_THROW(call_tracer.check_size_limit(), MonadException);
}

TEST(CallTrace, output_size_limit_throws_on_check)
{
    vm::Message msg{.input_data = input, .input_size = sizeof(input)};
    vm::Result const res{CallStatus::Success, 9'000, 0, output, sizeof(output)};

    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{tx, call_frames, sizeof(CallFrame) + sizeof(input)};

    msg.depth = 0;
    call_tracer.on_enter(msg);
    EXPECT_NO_THROW(call_tracer.on_exit(res));
    ASSERT_EQ(call_frames.size(), 1);
    EXPECT_TRUE(call_frames.front().output.empty());
    EXPECT_NO_THROW(call_tracer.on_finish(1'000));
    EXPECT_THROW(call_tracer.check_size_limit(), MonadException);
}

TEST(CallTrace, log_size_limit_throws_on_check)
{
    vm::Message const msg{.input_data = input, .input_size = sizeof(input)};

    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{tx, call_frames, sizeof(CallFrame) + sizeof(input)};

    call_tracer.on_enter(msg);
    EXPECT_NO_THROW(call_tracer.on_log(Receipt::Log{}));
    ASSERT_EQ(call_frames.size(), 1);
    ASSERT_TRUE(call_frames.front().logs.has_value());
    EXPECT_TRUE(call_frames.front().logs->empty());
    EXPECT_NO_THROW(call_tracer.on_finish(1'000));
    EXPECT_THROW(call_tracer.check_size_limit(), MonadException);
}

TEST(CallTrace, self_destruct_size_limit_throws_on_check)
{
    vm::Message const msg{.input_data = input, .input_size = sizeof(input)};

    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{tx, call_frames, sizeof(CallFrame) + sizeof(input)};

    call_tracer.on_enter(msg);
    EXPECT_NO_THROW(call_tracer.on_self_destruct(a, b, 0));
    EXPECT_EQ(call_frames.size(), 1);
    EXPECT_NO_THROW(call_tracer.on_finish(1'000));
    EXPECT_THROW(call_tracer.check_size_limit(), MonadException);
}

TEST(CallTrace, callbacks_after_size_limit_exceeded_are_ignored)
{
    vm::Message msg{.input_data = input, .input_size = sizeof(input)};
    vm::Result const res{CallStatus::Success};

    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{tx, call_frames, sizeof(CallFrame) + sizeof(input)};

    call_tracer.on_enter(msg);
    msg.depth = 1;
    EXPECT_NO_THROW(call_tracer.on_enter(msg));
    EXPECT_NO_THROW(call_tracer.on_exit(res));
    EXPECT_NO_THROW(call_tracer.on_log(Receipt::Log{}));
    EXPECT_NO_THROW(call_tracer.on_self_destruct(a, b, 0));
    msg.depth = 0;
    EXPECT_NO_THROW(call_tracer.on_exit(res));

    ASSERT_EQ(call_frames.size(), 1);
    EXPECT_EQ(call_frames.front().status, CallStatus::Failure);
    ASSERT_TRUE(call_frames.front().logs.has_value());
    EXPECT_TRUE(call_frames.front().logs->empty());
    EXPECT_NO_THROW(call_tracer.on_finish(1'000));
    EXPECT_THROW(call_tracer.check_size_limit(), MonadException);
}

TEST(CallTrace, reset_clears_size_limit_exceeded)
{
    vm::Message const msg{.input_data = input, .input_size = sizeof(input)};
    vm::Result const res{CallStatus::Success, 9'000};

    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{tx, call_frames, sizeof(CallFrame) + sizeof(input)};

    call_tracer.on_enter(msg);
    EXPECT_NO_THROW(call_tracer.on_log(Receipt::Log{}));
    EXPECT_NO_THROW(call_tracer.on_finish(1'000));
    EXPECT_THROW(call_tracer.check_size_limit(), MonadException);

    call_tracer.reset();
    EXPECT_TRUE(call_frames.empty());
    call_tracer.on_enter(msg);
    call_tracer.on_exit(res);
    EXPECT_NO_THROW(call_tracer.on_finish(1'000));
    EXPECT_NO_THROW(call_tracer.check_size_limit());

    ASSERT_EQ(call_frames.size(), 1);
    EXPECT_EQ(call_frames.front().status, CallStatus::Success);
    EXPECT_EQ(call_frames.front().gas_used, 1'000);

    call_tracer.on_enter(msg);
    EXPECT_EQ(call_frames.size(), 1);
    EXPECT_THROW(call_tracer.check_size_limit(), MonadException);
}

TEST(CallTrace, exact_size_limit_succeeds)
{
    vm::Message const msg{.input_data = input, .input_size = sizeof(input)};
    vm::Result const res{CallStatus::Success, 9'000, 0, output, sizeof(output)};

    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{
        tx, call_frames, sizeof(CallFrame) + sizeof(input) + sizeof(output)};

    call_tracer.on_enter(msg);
    call_tracer.on_exit(res);
    EXPECT_NO_THROW(call_tracer.on_finish(1'000));
    EXPECT_NO_THROW(call_tracer.check_size_limit());

    ASSERT_EQ(call_frames.size(), 1);
    EXPECT_EQ(call_frames.front().output.size(), sizeof(output));
}

TEST(CallTrace, one_byte_over_size_limit_is_rejected)
{
    vm::Message const msg{.input_data = input, .input_size = sizeof(input)};
    vm::Result const res{CallStatus::Success, 9'000, 0, output, sizeof(output)};

    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{
        tx,
        call_frames,
        sizeof(CallFrame) + sizeof(input) + sizeof(output) - 1};

    call_tracer.on_enter(msg);
    EXPECT_NO_THROW(call_tracer.on_exit(res));
    EXPECT_NO_THROW(call_tracer.on_finish(1'000));
    EXPECT_THROW(call_tracer.check_size_limit(), MonadException);
    ASSERT_EQ(call_frames.size(), 1);
    EXPECT_TRUE(call_frames.front().output.empty());
}

TEST(CallTrace, input_size_overflow_is_rejected)
{
    vm::Message const msg{.input_size = std::numeric_limits<size_t>::max()};
    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{tx, call_frames};

    EXPECT_NO_THROW(call_tracer.on_enter(msg));
    EXPECT_TRUE(call_frames.empty());
    EXPECT_NO_THROW(call_tracer.on_exit(vm::Result{CallStatus::Success, 0, 0}));
    EXPECT_NO_THROW(call_tracer.on_finish(0));
    EXPECT_THROW(call_tracer.check_size_limit(), MonadException);
}

TEST(CallTrace, output_size_overflow_is_rejected)
{
    vm::Message const msg{};
    vm::Result res{CallStatus::Success};
    res.output_size = std::numeric_limits<size_t>::max();

    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{tx, call_frames};
    call_tracer.on_enter(msg);

    EXPECT_NO_THROW(call_tracer.on_exit(res));
    EXPECT_NO_THROW(call_tracer.on_finish(0));
    EXPECT_THROW(call_tracer.check_size_limit(), MonadException);
    ASSERT_EQ(call_frames.size(), 1);
    EXPECT_TRUE(call_frames.front().output.empty());
}

TEST(CallTrace, exact_log_size_limit_succeeds)
{
    vm::Message const msg{};
    vm::Result const res{CallStatus::Success, 9'000};
    Receipt::Log const log{
        .data = byte_string{output, sizeof(output)},
        .topics = {bytes32_t{}, bytes32_t{}},
    };

    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{
        tx,
        call_frames,
        sizeof(CallFrame) + sizeof(CallFrame::Log) + log.data.size() +
            log.topics.size() * sizeof(bytes32_t)};

    call_tracer.on_enter(msg);
    call_tracer.on_log(log);
    call_tracer.on_exit(res);
    EXPECT_NO_THROW(call_tracer.on_finish(1'000));
    EXPECT_NO_THROW(call_tracer.check_size_limit());
    ASSERT_EQ(call_frames.size(), 1);
    ASSERT_TRUE(call_frames.front().logs.has_value());
    ASSERT_EQ(call_frames.front().logs->size(), 1);
    EXPECT_EQ(call_frames.front().logs->front().log, log);
}

TEST(CallTrace, json_output_has_empty_calls_without_nested_frames)
{
    vm::Message msg{.input_data = input, .input_size = sizeof(input)};
    vm::Result const res{CallStatus::Success, 9'000};

    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{tx, call_frames};

    msg.depth = 0;
    call_tracer.on_enter(msg);
    call_tracer.on_exit(res);
    call_tracer.on_finish(1'000);

    ASSERT_EQ(call_frames.size(), 1);

    nlohmann::json const trace = call_tracer.to_json().begin().value();
    ASSERT_TRUE(trace.contains("calls"));
    EXPECT_TRUE(trace["calls"].empty());
}

TYPED_TEST(TraitsTest, execute_success)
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
                           .balance = 0x200000,
                           .code_hash = NULL_HASH,
                           .nonce = 0x0}}}},
             {ADDR_B,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 0, .code_hash = NULL_HASH}}}}}),
        Code{},
        BlockHeader{});

    BlockState bs{tdb, vm};
    Incarnation const incarnation{0, 0};
    State s{bs, incarnation};

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 0x100000,
        .value = 0x10000,
        .to = ADDR_B,
    };

    auto const &sender = ADDR_A;
    auto const &beneficiary = ADDR_A;

    vm::TxContext const tx_context{};
    BlockHashBufferFinalized const buffer{};
    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{tx, call_frames};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    constexpr std::span<std::optional<Address> const> authorities_empty{};
    uint256_t base_fee{0};
    trace::StateTracer noop_state_tracer = std::monostate{};
    StateHost<typename TestFixture::Trait> host{
        call_tracer,
        noop_state_tracer,
        tx_context,
        buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx};

    auto const result =
        ExecuteTransactionNoValidation<typename TestFixture::Trait>(
            EthereumMainnet{},
            tx,
            sender,
            authorities_empty,
            BlockHeader{.beneficiary = beneficiary})(s, host);
    EXPECT_TRUE(result.status_code == CallStatus::Success);
    ASSERT_TRUE(call_frames.size() == 1);

    CallFrame expected{
        .type = CallType::CALL,
        .flags = 0,
        .from = sender,
        .to = ADDR_B,
        .value = 0x10000,
        .gas = 0x100000,
        .gas_used = 0x5208,
        .status = CallStatus::Success,
        .depth = 0,
        .logs = std::vector<CallFrame::Log>{},
    };

    if constexpr (TestFixture::Trait::eip_7708_active()) {
        // EIP-7708: log the top-level transfer
        expected.logs->push_back(
            {{
                 .data =
                     byte_string{store_be_as<bytes32_t>(uint256_t{0x10000})},
                 .topics =
                     std::vector{
                         0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef_bytes32,
                         abi_encode_address(sender),
                         abi_encode_address(ADDR_B),
                     },
                 .address = ETH_SYSTEM_ADDRESS,
             },
             0});
    }

    EXPECT_EQ(call_frames[0], expected);
    expect_receipt_logs_match(s, *expected.logs);
}

TYPED_TEST(TraitsTest, execute_reverted_insufficient_balance)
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
                           .balance = 0x10000,
                           .code_hash = NULL_HASH,
                           .nonce = 0x0}}}},
             {ADDR_B,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 0, .code_hash = NULL_HASH}}}}}),
        Code{},
        BlockHeader{});

    BlockState bs{tdb, vm};
    Incarnation const incarnation{0, 0};
    State s{bs, incarnation};

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 0x10000,
        .value = 0x10000,
        .to = ADDR_B,
    };

    auto const &sender = ADDR_A;
    auto const &beneficiary = ADDR_A;

    vm::TxContext const tx_context{};
    BlockHashBufferFinalized const buffer{};
    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{tx, call_frames};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    constexpr std::span<std::optional<Address> const> authorities_empty{};
    uint256_t base_fee{0};
    trace::StateTracer noop_state_tracer = std::monostate{};
    StateHost<typename TestFixture::Trait> host{
        call_tracer,
        noop_state_tracer,
        tx_context,
        buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx};

    auto const result =
        ExecuteTransactionNoValidation<typename TestFixture::Trait>(
            EthereumMainnet{},
            tx,
            sender,
            authorities_empty,
            BlockHeader{.beneficiary = beneficiary})(s, host);
    EXPECT_TRUE(result.status_code == CallStatus::InsufficientBalance);
    ASSERT_TRUE(call_frames.size() == 1);

    CallFrame const expected{
        .type = CallType::CALL,
        .flags = 0,
        .from = sender,
        .to = ADDR_B,
        .value = 0x10000,
        .gas = 0x10000,
        .gas_used = 0x5208,
        .status = CallStatus::InsufficientBalance,
        .depth = 0,
        .logs = std::vector<CallFrame::Log>{},
    };

    EXPECT_EQ(call_frames[0], expected);
}

TYPED_TEST(TraitsTest, create_call_trace)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    TrieDb tdb{db};
    vm::VM vm;

    // Try to deploy a contract with reverting initcode
    auto const code = 0x60fe6000526001601f6000f0_bytes;
    auto const icode = vm::make_shared_intercode(code);
    auto const code_hash = to_bytes(keccak256(code));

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
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 0, .code_hash = code_hash}}}}}),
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

    auto const &sender = ADDR_A;
    auto const &beneficiary = ADDR_A;

    vm::TxContext const tx_context{};
    BlockHashBufferFinalized const buffer{};
    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{tx, call_frames};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    constexpr std::span<std::optional<Address> const> authorities_empty{};
    uint256_t base_fee{0};
    trace::StateTracer noop_state_tracer = std::monostate{};
    StateHost<typename TestFixture::Trait> host{
        call_tracer,
        noop_state_tracer,
        tx_context,
        buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx};

    auto const result =
        ExecuteTransactionNoValidation<typename TestFixture::Trait>(
            EthereumMainnet{},
            tx,
            sender,
            authorities_empty,
            BlockHeader{.beneficiary = beneficiary})(s, host);
    EXPECT_TRUE(result.status_code == CallStatus::Success);
    ASSERT_TRUE(call_frames.size() == 2);

    // We don't care about the specific revision-dependent gas used in each call
    // frame, only that the outer frame succeeds while the inner one fails to
    // create and has a `std::nullopt` to address.

    EXPECT_EQ(call_frames[0].type, CallType::CALL);
    EXPECT_EQ(call_frames[0].flags, 0u);
    EXPECT_EQ(call_frames[0].from, sender);
    EXPECT_EQ(call_frames[0].to, ADDR_B);
    EXPECT_EQ(call_frames[0].value, 0u);
    EXPECT_EQ(call_frames[0].input, byte_string{});
    EXPECT_EQ(call_frames[0].output, byte_string{});
    EXPECT_EQ(call_frames[0].status, CallStatus::Success);
    EXPECT_EQ(call_frames[0].depth, 0u);
    EXPECT_EQ(call_frames[0].logs, std::vector<CallFrame::Log>{});

    EXPECT_EQ(call_frames[1].type, CallType::CREATE);
    EXPECT_EQ(call_frames[1].flags, 0u);
    EXPECT_EQ(call_frames[1].from, ADDR_B);
    EXPECT_EQ(call_frames[1].to, std::nullopt);
    EXPECT_EQ(call_frames[1].value, 0u);
    EXPECT_EQ(call_frames[1].input, 0xFE_bytes);
    EXPECT_EQ(call_frames[1].output, byte_string{});
    EXPECT_EQ(call_frames[1].status, CallStatus::Failure);
    EXPECT_EQ(call_frames[1].depth, 1u);
    EXPECT_EQ(call_frames[1].logs, std::vector<CallFrame::Log>{});
}

TYPED_TEST(TraitsTest, selfdestruct_logs)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    TrieDb tdb{db};
    vm::VM vm;

    // Deploy a nested contract, which then immediately selfdestructs.
    auto const code =
        from_hex(
            "0x60806040526004361061003f576000357c010000000000000000000000000000"
            "000000000000000000000000000090048063e2179b8e1461004b57610046565b36"
            "61004657005b600080fd5b34801561005757600080fd5b50610060610062565b00"
            "5b7f440a57bf0cad4531f0d64cfe9a30829810bbcd2b992d0ef6c9a6bd73bb65c5"
            "e560405160405180910390a160405161009a90610159565b604051809103906000"
            "f0801580156100b157600080fd5b5073ffffffffffffffffffffffffffffffffff"
            "ffffff166326121ff06040518163ffffffff167c01000000000000000000000000"
            "000000000000000000000000000000000281526004016000604051808303816000"
            "87803b15801561011557600080fd5b5060325a03f115801561012757600080fd5b"
            "505050507fd217144c730a1ad05c23bd421e694cff562f313468e7486c268e4930"
            "19a7829b60405160405180910390a1565b60ea806101668339019056fe60806040"
            "52348015600f57600080fd5b5060cd80601d6000396000f3fe6080604052348015"
            "600f57600080fd5b50600436106045576000357c01000000000000000000000000"
            "000000000000000000000000000000009004806326121ff014604a575b600080fd"
            "5b60506052565b005b7f6031a8d62d7c95988fa262657cd92107d90ed96e08d8f8"
            "67d32f26edfe85502260405160405180910390a13373ffffffffffffffffffffff"
            "ffffffffffffffffff16fffea26469706673582212206367043456832a7ff0e060"
            "4dde473049ca4ba64964041f92dfd8f25f0c37dafd64736f6c634300081e0033a2"
            "646970667358221220427a5624d9e1f84187016962f57b5c42f4b04d42afb5c627"
            "6904553a8a6ef61c64736f6c634300081e0033")
            .value();
    auto const icode = vm::make_shared_intercode(code);
    auto const code_hash = to_bytes(keccak256(code));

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
        .data = 0xe2179b8e_bytes,
    };

    auto const &sender = ADDR_A;
    auto const &beneficiary = ADDR_A;

    vm::TxContext const tx_context{};
    BlockHashBufferFinalized const buffer{};
    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{tx, call_frames};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    constexpr std::span<std::optional<Address> const> authorities_empty{};
    uint256_t base_fee{0};
    trace::StateTracer noop_state_tracer = std::monostate{};
    StateHost<typename TestFixture::Trait> host{
        call_tracer,
        noop_state_tracer,
        tx_context,
        buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx};

    auto const result =
        ExecuteTransactionNoValidation<typename TestFixture::Trait>(
            EthereumMainnet{},
            tx,
            sender,
            authorities_empty,
            BlockHeader{.beneficiary = beneficiary})(s, host);
    EXPECT_TRUE(result.status_code == CallStatus::Success);

    EXPECT_EQ(call_frames.size(), 4);
    EXPECT_EQ(call_frames[0].type, CallType::CALL);
    EXPECT_EQ(call_frames[1].type, CallType::CREATE);
    EXPECT_EQ(call_frames[2].type, CallType::CALL);
    EXPECT_EQ(call_frames[3].type, CallType::SELFDESTRUCT);
    // contract started with 1000 balance, but it's the nested contract that
    // selfdestructs, which has 0 balance
    EXPECT_EQ(call_frames[3].value, 0u);

    for (auto const &frame : call_frames) {
        EXPECT_TRUE(frame.logs.has_value());
    }
}

TYPED_TEST(TraitsTest, selfdestruct_logs_value)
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
    CallTracer call_tracer{tx, call_frames};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    constexpr std::span<std::optional<Address> const> authorities_empty{};
    uint256_t base_fee{0};
    trace::StateTracer noop_state_tracer = std::monostate{};
    StateHost<typename TestFixture::Trait> host{
        call_tracer,
        noop_state_tracer,
        tx_context,
        buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx};

    auto const result =
        ExecuteTransactionNoValidation<typename TestFixture::Trait>(
            EthereumMainnet{},
            tx,
            sender,
            authorities_empty,
            BlockHeader{.beneficiary = beneficiary})(s, host);

    EXPECT_TRUE(result.status_code == CallStatus::Success);

    EXPECT_EQ(call_frames.size(), 2);
    EXPECT_EQ(call_frames[0].type, CallType::CALL);
    EXPECT_EQ(call_frames[1].type, CallType::SELFDESTRUCT);
    EXPECT_EQ(
        call_frames[1].value,
        1000u); // contract started with 1000 balance, sent to ADDR_C
}

// Regression test for a bug where selfdestruct call frames would be incorrectly
// grouped together at the same depth when they occur consecutively. The buggy
// behaviour is, with depths in square brackets:
//
//   [0] Create A
//   [1] ---> Create B
//   [2] ---|---> Self Destruct B
//   [2] ---|---> Self Destruct A
//
// This is incorrect, because the self-destruct of A should be a child of the
// creation of A, not the creation of B. The behaviour we want is:
//
//   [0] Create A
//   [1] ---> Create B
//   [2] ---|---> Self Destruct B
//   [1] ---> Self Destruct A
//
TYPED_TEST(TraitsTest, selfdestruct_depth)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    TrieDb tdb{db};
    vm::VM vm;

    // Tries to deploy a contract that selfdestructs in its constructor, then
    // selfdestructs itself in the constructor. See diagram above.
    auto const initcode =
        from_hex(
            "0x6080604052348015600f57600080fd5b50604051601a906036565b6040518091"
            "03906000f080158015603057600080fd5b50329050ff5b60148060428339019056"
            "fe6080604052348015600f57600080fd5b5032fffe")
            .value();

    commit_sequential(
        tdb,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance =
                               std::numeric_limits<uint256_t>::max()}}}}}),
        Code{},
        BlockHeader{});

    BlockState bs{tdb, vm};
    Incarnation const incarnation{0, 0};
    State s{bs, incarnation};

    Transaction const tx{
        .max_fee_per_gas = 1,
        .gas_limit = 1'000'000,
        .value = 0,
        .to = std::nullopt,
        .data = initcode,
    };

    auto const &sender = ADDR_A;
    auto const &beneficiary = ADDR_A;

    vm::TxContext const tx_context{};
    BlockHashBufferFinalized const buffer{};
    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{tx, call_frames};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    constexpr std::span<std::optional<Address> const> authorities_empty{};
    uint256_t base_fee{0};
    trace::StateTracer noop_state_tracer = std::monostate{};
    StateHost<typename TestFixture::Trait> host{
        call_tracer,
        noop_state_tracer,
        tx_context,
        buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx};

    auto const result =
        ExecuteTransactionNoValidation<typename TestFixture::Trait>(
            EthereumMainnet{},
            tx,
            sender,
            authorities_empty,
            BlockHeader{.beneficiary = beneficiary})(s, host);
    EXPECT_TRUE(result.status_code == CallStatus::Success);

    EXPECT_EQ(call_frames.size(), 4);

    EXPECT_EQ(call_frames[0].type, CallType::CREATE);
    EXPECT_EQ(call_frames[0].depth, 0);

    EXPECT_EQ(call_frames[1].type, CallType::CREATE);
    EXPECT_EQ(call_frames[1].depth, 1);

    EXPECT_EQ(call_frames[2].type, CallType::SELFDESTRUCT);
    EXPECT_EQ(call_frames[2].depth, 2);
    EXPECT_EQ(call_frames[2].value, 0u); // Second contract had zero balance

    EXPECT_EQ(call_frames[3].type, CallType::SELFDESTRUCT);
    EXPECT_EQ(call_frames[3].depth, 1);
    EXPECT_EQ(call_frames[3].value, 0u); // First contract had zero balance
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
    RecordingCallTracer call_tracer{tx, call_frames};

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

    Receipt::Log const transfer_log{
        .data = byte_string{store_be_as<bytes32_t, uint256_t>(1'000'000)},
        .topics =
            std::vector{
                0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef_bytes32,
                0x0000000000000000000000000000000000000000000000000000000000000100_bytes32,
                0x0000000000000000000000000000000000000000000000000000000000000101_bytes32,
            },
        .address = ETH_SYSTEM_ADDRESS,
    };
    NativeTransfer const transfer{
        .from = sender, .to = ADDR_B, .value = 1'000'000};
    std::vector<CallFrame::Log> const expected_logs =
        TestFixture::Trait::eip_7708_active()
            ? std::vector<CallFrame::Log>{{transfer_log, 0}}
            : std::vector<CallFrame::Log>{};
    std::vector<TracedEvent> const expected_events =
        TestFixture::Trait::eip_7708_active()
            ? std::vector<TracedEvent>{transfer, transfer_log}
            : std::vector<TracedEvent>{transfer};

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
        .logs = expected_logs,
    };

    EXPECT_EQ(call_frames[0], expected);
    expect_receipt_logs_match(s, *expected.logs);
    EXPECT_EQ(call_tracer.events, expected_events);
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
    RecordingCallTracer call_tracer{tx, call_frames};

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

    NativeTransfer const transfer{.from = ADDR_B, .to = ADDR_C, .value = 1000};
    ASSERT_TRUE(call_frames[0].logs.has_value());
    if constexpr (TestFixture::Trait::eip_7708_active()) {
        // The Transfer log appears in the parent CALL frame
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
                .address = ETH_SYSTEM_ADDRESS,
            },
            1, // position: after the selfdestruct sub-frame
        };

        EXPECT_EQ(call_frames[0].logs->at(0), expected_log);
        EXPECT_EQ(
            call_tracer.events,
            (std::vector<TracedEvent>{transfer, expected_log.log}));
    }
    else {
        EXPECT_TRUE(call_frames[0].logs->empty());
        EXPECT_EQ(call_tracer.events, std::vector<TracedEvent>{transfer});
    }
    expect_receipt_logs_match(s, *call_frames[0].logs);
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
    RecordingCallTracer call_tracer{tx, call_frames};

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
    EXPECT_TRUE(call_tracer.events.empty());
    EXPECT_TRUE(s.logs().empty());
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
    // the same transaction, each transfer is reported, and logged from
    // EIP-7708 on. The setup is as follows:
    // 1. We have a SELFDESTRUCT CONTRACT, which has code that simply
    // selfdestructs itself, sending all its balance to the caller.
    // 2. We have an INTERMEDIARY CONTRACT, which calls the SELFDESTRUCT
    // CONTRACT twice. First time it calls with zero value, and the second time
    // it calls with value 1'000'000, effectively resurrecting the SELFDESTRUCT
    // CONTRACT.
    // 3. We have TX SENDER, which initially sends a transaction to the
    // INTERMEDIARY CONTRACT.

    using traits = typename TestFixture::Trait;
    using namespace monad::vm::utils;

    auto const [selfdestruct_contract, selfdestruct_code_hash] =
        [&]() -> std::pair<monad::vm::SharedIntercode, bytes32_t> {
        auto eb = evm_as::EvmBuilder<traits>();
        std::vector<uint8_t> bytecode{};
        evm_as::compile(eb.caller().selfdestruct(), bytecode);
        return {
            vm::make_shared_intercode(bytecode),
            to_bytes(
                keccak256(byte_string_view{bytecode.data(), bytecode.size()}))};
    }();

    auto const [intermediary_contract, intermediary_code_hash] =
        [&]() -> std::pair<monad::vm::SharedIntercode, bytes32_t> {
        using namespace monad::vm::utils::evm_as::sugar;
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
    RecordingCallTracer call_tracer{tx, call_frames};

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
    ASSERT_EQ(call_frames[1].logs->size(), traits::eip_7708_active() ? 1 : 0);
    EXPECT_EQ(call_frames[1].type, CallType::CALL);

    ASSERT_TRUE(call_frames[2].logs.has_value());
    ASSERT_EQ(call_frames[2].logs->size(), 0);
    EXPECT_EQ(call_frames[2].type, CallType::SELFDESTRUCT);

    ASSERT_TRUE(call_frames[3].logs.has_value());
    ASSERT_EQ(call_frames[3].logs->size(), traits::eip_7708_active() ? 2 : 0);
    EXPECT_EQ(call_frames[3].type, CallType::CALL);

    ASSERT_TRUE(call_frames[4].logs.has_value());
    ASSERT_EQ(call_frames[4].logs->size(), 0);
    EXPECT_EQ(call_frames[4].type, CallType::SELFDESTRUCT);

    NativeTransfer const destruct{
        .from = SELFDESTRUCT_CONTRACT_ADDR,
        .to = INTERMEDIARY_CONTRACT_ADDR,
        .value = 1'000'000};
    NativeTransfer const revive{
        .from = INTERMEDIARY_CONTRACT_ADDR,
        .to = SELFDESTRUCT_CONTRACT_ADDR,
        .value = 1'000'000};
    if constexpr (!traits::eip_7708_active()) {
        EXPECT_EQ(
            call_tracer.events,
            (std::vector<TracedEvent>{destruct, revive, destruct}));
        EXPECT_TRUE(s.logs().empty());
        return;
    }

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

        EXPECT_EQ(call_frames[1].logs->at(0).log.address, ETH_SYSTEM_ADDRESS);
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

        EXPECT_EQ(logs[0].log.address, ETH_SYSTEM_ADDRESS);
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

        EXPECT_EQ(logs[1].log.address, ETH_SYSTEM_ADDRESS);
        EXPECT_EQ(logs[1].log.topics, expected_topics);
        EXPECT_EQ(logs[1].log.data, expected_data);
    }
    EXPECT_EQ(
        call_tracer.events,
        (std::vector<TracedEvent>{
            destruct,
            call_frames[1].logs->at(0).log,
            revive,
            logs[0].log,
            destruct,
            logs[1].log}));
    EXPECT_EQ(
        (std::vector<Receipt::Log>{s.logs().begin(), s.logs().end()}),
        (std::vector<Receipt::Log>{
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
    // happen during the same transaction, *no* Transfer logs are
    // emitted. The setup is as follows:
    // 1. We have a SELFDESTRUCT CONTRACT, when invoked with calldata != 0x00
    // self-destructs, transferring its balance to its caller (itself).
    // 2. We have TX SENDER, which initially sends a transaction to the
    // SELFDESTRUCT CONTRACT.

    using traits = typename TestFixture::Trait;
    using namespace monad::vm::utils;

    auto const [selfdestruct_contract, selfdestruct_code_hash] =
        [&]() -> std::pair<monad::vm::SharedIntercode, bytes32_t> {
        using namespace monad::vm::utils::evm_as::sugar;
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
    BlockHashBufferFinalized buffer{};
    std::vector<CallFrame> call_frames;
    RecordingCallTracer call_tracer{tx, call_frames};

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
    NativeTransfer const to_self{
        .from = SELFDESTRUCT_CONTRACT_ADDR,
        .to = SELFDESTRUCT_CONTRACT_ADDR,
        .value = 1'000'000};
    if constexpr (TestFixture::Trait::eip_8246_active()) {
        EXPECT_EQ(
            call_tracer.events, (std::vector<TracedEvent>{to_self, to_self}));
    }
    else {
        EXPECT_EQ(call_tracer.events, std::vector<TracedEvent>{to_self});
    }
    EXPECT_TRUE(s.logs().empty());
}

TYPED_TEST(TraitsTest, simulate_v1_trace_transfers)
{
    static_assert(TestFixture::Trait::evm_rev() >= EvmRevision::Byzantium);

    // Checks the native transfer each call type reports:
    // * CALL with value: to ADDR_B, logged from EIP-7708 on
    // * CALLCODE with value: to itself, never logged
    // * DELEGATECALL and STATICCALL: none
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    TrieDb tdb{db};
    vm::VM vm;

    static constexpr Address ADDR_A =
        0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_address;
    static constexpr Address ADDR_B =
        0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb_address;

    using traits = typename TestFixture::Trait;
    using namespace monad::vm::utils;

    auto const [a_contract, a_code_hash] =
        [&]() -> std::pair<monad::vm::SharedIntercode, bytes32_t> {
        using namespace monad::vm::utils::evm_as::sugar;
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
        RecordingCallTracer call_tracer{tx, call_frames};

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
        // The transaction sends value from ADDR_A to itself.
        NativeTransfer const to_self{.from = ADDR_A, .to = ADDR_A, .value = 1};

        if (i == 0) { // CALL
            ASSERT_EQ(call_frames.size(), 2);
            EXPECT_EQ(call_frames[0].type, CallType::CALL);
            ASSERT_TRUE(call_frames[0].logs.has_value());
            ASSERT_EQ(call_frames[0].logs->size(), 0);

            ASSERT_TRUE(call_frames[1].logs.has_value());
            EXPECT_EQ(call_frames[1].type, CallType::CALL);
            ASSERT_TRUE(call_frames[1].logs.has_value());
            ASSERT_EQ(
                call_frames[1].logs->size(), traits::eip_7708_active() ? 1 : 0);
            expect_receipt_logs_match(s, *call_frames[1].logs);

            NativeTransfer const to_b{.from = ADDR_A, .to = ADDR_B, .value = 1};
            if constexpr (!traits::eip_7708_active()) {
                EXPECT_EQ(
                    call_tracer.events,
                    (std::vector<TracedEvent>{to_self, to_b}));
                continue;
            }

            std::vector<bytes32_t> const expected_topics{
                abi_encode_event_signature("Transfer(address,address,uint256)"),
                abi_encode_address(ADDR_A),
                abi_encode_address(ADDR_B)};

            EXPECT_EQ(
                call_frames[1].logs->at(0).log.address, ETH_SYSTEM_ADDRESS);
            EXPECT_EQ(call_frames[1].logs->at(0).log.topics, expected_topics);

            byte_string const expected_data =
                from_hex("0x0000000000000000000000000000000000000000000000000"
                         "000000000000001")
                    .value();

            EXPECT_EQ(call_frames[1].logs->at(0).log.data, expected_data);
            EXPECT_EQ(
                call_tracer.events,
                (std::vector<TracedEvent>{
                    to_self, to_b, call_frames[1].logs->at(0).log}));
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
            // CALLCODE moves value from the caller to itself.
            EXPECT_EQ(
                call_tracer.events,
                i == 1 ? (std::vector<TracedEvent>{to_self, to_self})
                       : std::vector<TracedEvent>{to_self});
        }
    }
}
