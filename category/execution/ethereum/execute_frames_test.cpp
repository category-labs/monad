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
#include <category/core/int.hpp>
#include <category/core/result.hpp>
#include <category/execution/ethereum/block_hash_buffer.hpp>
#include <category/execution/ethereum/chain/chain.hpp>
#include <category/execution/ethereum/core/frame.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/execute_frames.hpp>
#include <category/execution/ethereum/frame_transaction.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/state_host.hpp>
#include <category/execution/ethereum/test/test_traits_state.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/tx_context.hpp>
#include <category/execution/ethereum/validate_transaction_error.hpp>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/evm/tx_context.hpp>

#include <gtest/gtest.h>

#include <cstdint>
#include <limits>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

using namespace monad;
using namespace monad::literals;

namespace
{
    using traits = EvmTraits<EvmRevision::Osaka>;

    constexpr auto SENDER = 0xf6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff_address;
    constexpr auto OTHER = 0x00000000000000000000000000000000000000ee_address;
    constexpr auto COUNTER = 0x00000000000000000000000000000000000000c0_address;

    constexpr uint256_t BALANCE = 1'000'000;
    constexpr uint256_t GAS_FEE = 1'000;
    constexpr uint64_t FRAME_GAS = 100'000;

    constexpr uint8_t EXECUTION = frame_flags::APPROVE_EXECUTION;
    constexpr uint8_t PAYMENT = frame_flags::APPROVE_PAYMENT;

    // With no calldata, adds one to slot 0. With calldata, does nothing.
    //   CALLDATASIZE PUSH1 13 JUMPI
    //   PUSH1 0 SLOAD PUSH1 1 ADD PUSH1 0 SSTORE
    //   JUMPDEST STOP
    auto const COUNTER_CODE = 0x36600d576000546001016000555b00_bytes;

    Frame verify_frame(
        uint8_t const flags, std::optional<Address> const to = std::nullopt)
    {
        return Frame{
            .mode = FrameMode::Verify,
            .flags = flags,
            .to = to,
            .execution_gas_limit = FRAME_GAS};
    }

    Frame counter_frame(FrameMode const mode)
    {
        return Frame{
            .mode = mode, .to = COUNTER, .execution_gas_limit = FRAME_GAS};
    }

    using enum FrameStatus;
    using Statuses = std::vector<FrameStatus>;
    using Signers = std::vector<std::optional<Address>>;

    struct ExecuteFramesTest
        : public InMemoryStateTestBase
        , public ::testing::Test
    {
        void SetUp() override
        {
            state.add_to_balance(SENDER, BALANCE);
            state.create_contract(COUNTER);
            state.set_code(COUNTER, COUNTER_CODE);
        }

        Result<std::vector<FrameReceipt>> execute(
            std::vector<Frame> frames, Signers signers = {SENDER},
            uint256_t const &gas_fee = GAS_FEE)
        {
            Transaction tx{
                .type = TransactionType::eip8141,
                .frame = {.sender = SENDER, .frames = std::move(frames)}};
            tx.frame.signatures.resize(signers.size());
            if (explicit_digest) {
                tx.frame.signatures.front().message = bytes32_t{1};
            }
            FrameTransactionValidation const validation{
                .gas = {.frame_gas = frame_gas}, .signers = std::move(signers)};

            auto tx_context = EMPTY_TX_CONTEXT;
            NoopCallTracer call_tracer;
            trace::StateTracer state_tracer = std::monostate{};
            BlockHashBufferFinalized const block_hash_buffer;
            ChainContext<traits> const chain_context{};
            StateHost<traits> host{
                call_tracer,
                state_tracer,
                tx_context,
                block_hash_buffer,
                state,
                tx,
                std::nullopt,
                0,
                chain_context};
            return execute_frames<traits>(
                state, host, tx_context, validation, gas_fee);
        }

        void expect_valid(
            std::vector<Frame> frames, Statuses const &expected,
            Signers signers = {SENDER})
        {
            auto const result = execute(std::move(frames), std::move(signers));
            ASSERT_TRUE(result.has_value());
            Statuses statuses;
            for (auto const &receipt : result.value()) {
                statuses.push_back(receipt.status);
            }
            EXPECT_EQ(statuses, expected);
            EXPECT_EQ(state.get_nonce(SENDER), 1);
            EXPECT_EQ(state.get_balance(SENDER), BALANCE - GAS_FEE);
        }

        // Nothing the frames did remains.
        void expect_invalid(
            std::vector<Frame> frames, Signers signers = {SENDER},
            uint256_t const &gas_fee = GAS_FEE,
            TransactionError const error =
                TransactionError::FrameValidationFailed)
        {
            auto const result =
                execute(std::move(frames), std::move(signers), gas_fee);
            ASSERT_TRUE(result.has_error());
            EXPECT_EQ(result.error(), error);
            EXPECT_EQ(state.get_nonce(SENDER), 0);
            EXPECT_EQ(state.get_balance(SENDER), BALANCE);
            EXPECT_EQ(state.get_storage(COUNTER, bytes32_t{}), bytes32_t{});
        }

        bool explicit_digest{false};
        uint64_t frame_gas{10 * FRAME_GAS};
    };
}

TEST_F(ExecuteFramesTest, approvals)
{
    expect_valid({verify_frame(EXECUTION | PAYMENT)}, {Success});
}

TEST_F(ExecuteFramesTest, approvals_in_two_frames)
{
    expect_valid(
        {verify_frame(EXECUTION), verify_frame(PAYMENT)}, {Success, Success});
}

TEST_F(ExecuteFramesTest, approval_refused)
{
    // Payment is approved only once execution is.
    expect_invalid({verify_frame(PAYMENT), verify_frame(EXECUTION)});
    // An approval is given once.
    expect_invalid({verify_frame(EXECUTION | PAYMENT), verify_frame(PAYMENT)});
    expect_invalid(
        {verify_frame(EXECUTION | PAYMENT), verify_frame(EXECUTION)});
    // No approval asked for.
    expect_invalid({verify_frame(0), verify_frame(EXECUTION | PAYMENT)});
    // Only the sender pays.
    expect_invalid({verify_frame(EXECUTION), verify_frame(PAYMENT, OTHER)});
}

TEST_F(ExecuteFramesTest, signature)
{
    expect_invalid({verify_frame(EXECUTION | PAYMENT)}, {});
    expect_invalid({verify_frame(EXECUTION | PAYMENT)}, {std::nullopt});
    expect_invalid({verify_frame(EXECUTION | PAYMENT)}, {OTHER});
    expect_invalid({verify_frame(EXECUTION | PAYMENT)}, {OTHER, SENDER});

    explicit_digest = true;
    expect_invalid({verify_frame(EXECUTION | PAYMENT)});
}

TEST_F(ExecuteFramesTest, payment_not_approved)
{
    expect_invalid({counter_frame(FrameMode::Default)});
    expect_invalid({verify_frame(EXECUTION), counter_frame(FrameMode::Sender)});
}

TEST_F(ExecuteFramesTest, sender_frame_before_approval)
{
    expect_invalid(
        {counter_frame(FrameMode::Sender), verify_frame(EXECUTION | PAYMENT)});
    expect_invalid(
        {counter_frame(FrameMode::Default),
         counter_frame(FrameMode::Sender),
         verify_frame(EXECUTION | PAYMENT)});
}

TEST_F(ExecuteFramesTest, default_frame_before_approval)
{
    expect_valid(
        {counter_frame(FrameMode::Default), verify_frame(EXECUTION | PAYMENT)},
        {Success, Success});
    EXPECT_EQ(
        state.get_storage(COUNTER, bytes32_t{}),
        0x0000000000000000000000000000000000000000000000000000000000000001_bytes32);
}

// Code cannot approve: there is no instruction for it.
TEST_F(ExecuteFramesTest, verify_frame_for_code)
{
    auto frame = verify_frame(0, COUNTER);
    frame.data = {0x01};
    expect_valid(
        {frame, verify_frame(EXECUTION | PAYMENT)}, {Success, Success});
}

TEST_F(ExecuteFramesTest, verify_frame_fails)
{
    expect_invalid({verify_frame(PAYMENT, COUNTER)});
    // It cannot change state.
    expect_invalid(
        {verify_frame(0, COUNTER), verify_frame(EXECUTION | PAYMENT)});

    auto frame = verify_frame(EXECUTION | PAYMENT);
    frame.execution_gas_limit = 99;
    expect_invalid({frame});
}

TEST_F(ExecuteFramesTest, sender_cannot_pay)
{
    expect_invalid({verify_frame(EXECUTION | PAYMENT)}, {SENDER}, BALANCE + 1);
}

TEST_F(ExecuteFramesTest, gas_limit_overflow)
{
    frame_gas = uint64_t{1} << 63;
    expect_invalid(
        {verify_frame(EXECUTION | PAYMENT)},
        {SENDER},
        GAS_FEE,
        TransactionError::GasLimitOverflow);
}
