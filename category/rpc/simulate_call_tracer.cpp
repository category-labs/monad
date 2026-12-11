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
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/core/monad_exception.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/native_transfer_log.hpp>
#include <category/execution/ethereum/trace/call_frame.hpp>
#include <category/rpc/simulate_call_tracer.hpp>
#include <category/vm/evm/call_status.hpp>
#include <category/vm/evm/message.hpp>
#include <category/vm/evm/result.hpp>

#include <cstddef>
#include <cstdint>
#include <span>
#include <utility>
#include <vector>

MONAD_NAMESPACE_BEGIN

SimulateCallTracer::SimulateCallTracer(
    Transaction const &tx, std::vector<CallFrame> &frames,
    size_t const max_size)
    : call_tracer_{tx, frames, max_size}
{
}

void SimulateCallTracer::set_trace_transfers(bool const trace_transfers)
{
    trace_transfers_ = trace_transfers;
}

void SimulateCallTracer::on_enter(vm::Message const &msg)
{
    call_tracer_.on_enter(msg);
    checkpoints_.push_back(
        {.transfer_log_count = transfer_logs_.size(),
         .real_log_count = real_log_count_});
}

void SimulateCallTracer::on_exit(vm::Result const &result)
{
    call_tracer_.on_exit(result);
    MONAD_ASSERT_THROW(!checkpoints_.empty(), "on_exit without on_enter");
    Checkpoint const checkpoint = checkpoints_.back();
    checkpoints_.pop_back();
    if (result.status_code != CallStatus::Success) {
        transfer_logs_.resize(checkpoint.transfer_log_count);
        real_log_count_ = checkpoint.real_log_count;
    }
}

void SimulateCallTracer::on_log(Receipt::Log log)
{
    call_tracer_.on_log(std::move(log));
    ++real_log_count_;
}

void SimulateCallTracer::on_self_destruct(
    Address const &from, Address const &to,
    uint256_t const &transferred_balance)
{
    call_tracer_.on_self_destruct(from, to, transferred_balance);
}

void SimulateCallTracer::on_native_transfer(
    Address const &from, Address const &to, uint256_t const &value)
{
    call_tracer_.on_native_transfer(from, to, value);
    // As in EIP-7708 and unlike geth, a self-transfer gets no log.
    if (!trace_transfers_ || from == to) {
        return;
    }
    auto log = make_native_transfer_log(
        SIMULATE_NATIVE_TOKEN_LOG_ADDRESS, from, to, value);
    call_tracer_.on_log(log);
    transfer_logs_.push_back(
        {.real_logs_before = real_log_count_, .log = std::move(log)});
}

void SimulateCallTracer::on_finish(uint64_t const gas_used)
{
    call_tracer_.on_finish(gas_used);
}

void SimulateCallTracer::reset()
{
    call_tracer_.reset();
    transfer_logs_.clear();
    real_log_count_ = 0;
    checkpoints_.clear();
}

std::span<CallFrame const> SimulateCallTracer::get_call_frames() const
{
    return call_tracer_.get_call_frames();
}

void SimulateCallTracer::check_size_limit() const
{
    call_tracer_.check_size_limit();
}

TransferLogs SimulateCallTracer::take_transfer_logs()
{
    MONAD_ASSERT_THROW(checkpoints_.empty(), "call still open");
    return {
        .logs = std::exchange(transfer_logs_, {}),
        .real_log_count = std::exchange(real_log_count_, 0)};
}

MONAD_NAMESPACE_END
