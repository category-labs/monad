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

#pragma once

#include <category/core/address.hpp>
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/trace/call_frame.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/vm/evm/message.hpp>
#include <category/vm/evm/result.hpp>
#include <monad/test/config.hpp>

#include <cstdint>
#include <span>
#include <utility>
#include <variant>
#include <vector>

MONAD_NAMESPACE_BEGIN

struct Transaction;

MONAD_NAMESPACE_END

MONAD_TEST_NAMESPACE_BEGIN

struct NativeTransfer
{
    Address from;
    Address to;
    uint256_t value;

    friend bool
    operator==(NativeTransfer const &, NativeTransfer const &) = default;
};

using TracedEvent = std::variant<NativeTransfer, Receipt::Log>;

class RecordingCallTracer final : public CallTracerBase
{
    CallTracer call_tracer_;

public:
    std::vector<TracedEvent> events{};

    RecordingCallTracer(Transaction const &tx, std::vector<CallFrame> &frames)
        : call_tracer_{tx, frames}
    {
    }

    void on_enter(vm::Message const &msg) override
    {
        call_tracer_.on_enter(msg);
    }

    void on_exit(vm::Result const &result) override
    {
        call_tracer_.on_exit(result);
    }

    void on_log(Receipt::Log log) override
    {
        events.emplace_back(log);
        call_tracer_.on_log(std::move(log));
    }

    void on_self_destruct(
        Address const &from, Address const &to,
        uint256_t const &transferred_balance) override
    {
        call_tracer_.on_self_destruct(from, to, transferred_balance);
    }

    void on_native_transfer(
        Address const &from, Address const &to, uint256_t const &value) override
    {
        call_tracer_.on_native_transfer(from, to, value);
        events.emplace_back(
            NativeTransfer{.from = from, .to = to, .value = value});
    }

    void on_finish(uint64_t const gas_used) override
    {
        call_tracer_.on_finish(gas_used);
    }

    void reset() override
    {
        call_tracer_.reset();
        events.clear();
    }

    std::span<CallFrame const> get_call_frames() const override
    {
        return call_tracer_.get_call_frames();
    }
};

MONAD_TEST_NAMESPACE_END
