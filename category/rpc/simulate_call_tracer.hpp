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

#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

MONAD_NAMESPACE_BEGIN

struct Transaction;

// ERC-7528
inline constexpr Address SIMULATE_NATIVE_TOKEN_LOG_ADDRESS =
    0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee_address;

// A traceTransfers log and the number of real logs before it in its
// transaction.
struct TransferLog
{
    size_t real_logs_before;
    Receipt::Log log;
};

struct TransferLogs
{
    std::vector<TransferLog> logs;
    size_t real_log_count;
};

// eth_simulateV1's call tracer. Forwards every hook to a CallTracer and turns
// native transfers into traceTransfers logs. It keeps only those logs; the
// real logs stay in the receipt.
class SimulateCallTracer final : public CallTracerBase
{
    // The counts to return to if a call fails, as State drops a failed
    // call's logs.
    struct Checkpoint
    {
        size_t transfer_log_count;
        size_t real_log_count;
    };

    CallTracer call_tracer_;
    bool trace_transfers_{false};
    std::vector<TransferLog> transfer_logs_{};
    size_t real_log_count_{0};
    std::vector<Checkpoint> checkpoints_{};

public:
    SimulateCallTracer(
        Transaction const &, std::vector<CallFrame> &, size_t max_size);

    // reset() keeps the setting.
    void set_trace_transfers(bool);

    void on_enter(vm::Message const &) override;
    void on_exit(vm::Result const &) override;
    void on_log(Receipt::Log) override;
    void on_self_destruct(
        Address const &from, Address const &to,
        uint256_t const &transferred_balance) override;
    void on_native_transfer(
        Address const &from, Address const &to,
        uint256_t const &value) override;
    void on_finish(uint64_t) override;
    void reset() override;
    std::span<CallFrame const> get_call_frames() const override;

    void check_size_limit() const;
    TransferLogs take_transfer_logs();
};

// Calls `f` on a transaction's real and transfer logs in execution order.
template <typename F>
void for_each_simulate_log(
    std::span<Receipt::Log const> const real_logs,
    std::span<TransferLog const> const transfer_logs, F &&f)
{
    auto transfer_log = transfer_logs.begin();
    for (size_t i = 0; i < real_logs.size(); ++i) {
        for (; transfer_log != transfer_logs.end() &&
               transfer_log->real_logs_before <= i;
             ++transfer_log) {
            f(transfer_log->log);
        }
        f(real_logs[i]);
    }
    for (; transfer_log != transfer_logs.end(); ++transfer_log) {
        f(transfer_log->log);
    }
}

MONAD_NAMESPACE_END
