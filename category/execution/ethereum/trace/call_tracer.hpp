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

#pragma once

#include <category/core/address.hpp>
#include <category/core/config.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/trace/call_frame.hpp>
#include <category/vm/evm/message.hpp>
#include <category/vm/evm/result.hpp>

#include <nlohmann/json_fwd.hpp>

#include <optional>
#include <span>
#include <stack>
#include <vector>

MONAD_NAMESPACE_BEGIN

struct Transaction;

struct CallTracerBase
{
    virtual ~CallTracerBase() = default;

    virtual void on_enter(vm::Message const &) = 0;
    virtual void on_exit(vm::Result const &) = 0;
    virtual void on_log(Receipt::Log) = 0;
    virtual void on_self_destruct(
        Address const &from, Address const &to,
        uint256_t const &transferred_balance) = 0;
    // A nonzero native transfer by CALL or CREATE value, SELFDESTRUCT or a
    // staking payout, in every fork, self-transfers included. Gas fees,
    // refunds, block rewards and EIP-4895 withdrawals are not reported.
    virtual void on_native_transfer(
        Address const &from, Address const &to, uint256_t const &value) = 0;
    virtual void on_finish(uint64_t const) = 0;
    virtual void reset() = 0;
    virtual std::span<CallFrame const> get_call_frames() const = 0;
};

struct NoopCallTracer final : public CallTracerBase
{
    virtual void on_enter(vm::Message const &) override;
    virtual void on_exit(vm::Result const &) override;
    virtual void on_log(Receipt::Log) override;
    virtual void on_self_destruct(
        Address const &, Address const &, uint256_t const &) override;
    virtual void on_native_transfer(
        Address const &, Address const &, uint256_t const &) override;
    virtual void on_finish(uint64_t const) override;
    virtual void reset() override;
    virtual std::span<CallFrame const> get_call_frames() const override;
};

class CallTracer final : public CallTracerBase
{
    struct CallFramesStack
    {
        std::vector<CallFrame> &frames_;
        std::stack<size_t> last_{};
        std::stack<size_t> positions_{};

        explicit CallFramesStack(std::vector<CallFrame> &);

        void advance_position();

        CallFrame &top_frame();
        CallFrame &pop_frame();
        CallFrame &push_frame(CallFrame &&);
        CallFrame &push_selfdestruct_frame(CallFrame &&);

        bool has_active_frame() const;
        size_t position() const;

        void reset();
    };

    class BoundedSize
    {
        size_t const max_;
        size_t current_{0};
        bool exceeded_{false};

    public:
        explicit BoundedSize(size_t max);
        explicit operator bool() const noexcept;
        BoundedSize &operator+=(size_t additional_size) noexcept;
        void reset() noexcept;
    };

    std::vector<CallFrame> &frames_;
    CallFramesStack frames_stack_;
    Transaction const &tx_;
    BoundedSize size_;

public:
    CallTracer() = delete;
    CallTracer(CallTracer const &) = delete;
    CallTracer(CallTracer &&) = delete;
    CallTracer(Transaction const &, std::vector<CallFrame> &);
    CallTracer(Transaction const &, std::vector<CallFrame> &, size_t max_size);

    virtual void on_enter(vm::Message const &) override;
    virtual void on_exit(vm::Result const &) override;
    virtual void on_log(Receipt::Log) override;
    virtual void on_self_destruct(
        Address const &from, Address const &to,
        uint256_t const &transferred_balance) override;
    virtual void on_native_transfer(
        Address const &, Address const &, uint256_t const &) override;
    virtual void on_finish(uint64_t const) override;
    virtual void reset() override;
    virtual std::span<CallFrame const> get_call_frames() const override;

    /// Checks if the accumulated call trace size exceeds the maximum allowed
    /// size. Throws a MonadException if the size limit is exceeded.
    ///
    /// This function MUST be called by RPC methods before attempting to access
    /// the call trace.
    void check_size_limit() const;
    nlohmann::json to_json() const;
};

MONAD_NAMESPACE_END
