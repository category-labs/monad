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
#include <category/core/int.hpp>
#include <category/core/monad_exception.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/native_transfer_log.hpp>
#include <category/execution/ethereum/trace/call_frame.hpp>
#include <category/rpc/simulate_call_tracer.hpp>
#include <category/vm/evm/call_status.hpp>
#include <category/vm/evm/message.hpp>
#include <category/vm/evm/result.hpp>

#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <limits>
#include <vector>

using namespace monad;
using namespace monad::literals;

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
