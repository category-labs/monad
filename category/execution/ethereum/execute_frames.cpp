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
#include <category/core/assert.h>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/core/likely.h>
#include <category/core/result.hpp>
#include <category/execution/ethereum/core/frame.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/execute_frames.hpp>
#include <category/execution/ethereum/execute_message.hpp>
#include <category/execution/ethereum/frame_transaction.hpp>
#include <category/execution/ethereum/precompiles.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/state_host.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/validate_transaction_error.hpp>
#include <category/vm/evm/access_status.hpp>
#include <category/vm/evm/call_status.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/message.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/evm/tx_context.hpp>

#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <ranges>
#include <utility>
#include <vector>

MONAD_ANONYMOUS_NAMESPACE_BEGIN

constexpr int64_t WARM_ACCOUNT_ACCESS_COST = 100;

struct Approvals
{
    bool execution{false};
    bool payment{false};
};

struct FrameResult
{
    bool success;
    uint64_t gas_used;
};

// What a VERIFY frame runs when its target has no code. It grants the
// approvals the frame's flags allow, on the strength of the signature the
// protocol verified: the sender's, over the transaction.
bool default_verify(
    State &state, Transaction const &tx,
    FrameTransactionValidation const &validation, Frame const &frame,
    Address const &target, uint256_t const &gas_fee, Approvals &approvals)
{
    auto const &sender = tx.frame.sender;
    auto const &signatures = tx.frame.signatures;
    MONAD_ASSERT(validation.signers.size() == signatures.size());

    bool const execution = frame.flags & frame_flags::APPROVE_EXECUTION;
    bool const payment = frame.flags & frame_flags::APPROVE_PAYMENT;
    if (!(execution || payment) || target != sender) {
        return false;
    }
    if (signatures.empty() || signatures.front().message.has_value() ||
        validation.signers.front() != sender) {
        return false;
    }
    if (execution && approvals.execution) {
        return false;
    }
    if (payment) {
        // The sender pays, and only once it has approved execution.
        if (approvals.payment || !(execution || approvals.execution)) {
            return false;
        }
        if (state.get_nonce(sender) == std::numeric_limits<uint64_t>::max() ||
            state.get_balance(sender) < gas_fee) {
            return false;
        }
    }

    if (execution) {
        approvals.execution = true;
    }
    if (payment) {
        state.set_nonce(sender, state.get_nonce(sender) + 1);
        state.subtract_from_balance(sender, gas_fee);
        approvals.payment = true;
    }
    return true;
}

// A frame's gas is spent on access to its target and then on the call to it.
// There is no separate state gas dimension, so the frame's state gas limit
// adds to its execution gas limit.
template <Traits traits>
FrameResult execute_frame(
    State &state, StateHost<traits> &host,
    FrameTransactionValidation const &validation, Frame const &frame,
    Address const &caller, uint256_t const &gas_fee, Approvals &approvals)
{
    auto const &tx = host.tx_;
    auto const &target = frame.to.has_value() ? *frame.to : tx.frame.sender;
    auto const budget =
        static_cast<int64_t>(frame.execution_gas_limit + frame.state_gas_limit);
    auto gas = budget;

    // Running out of gas forfeits the whole of it.
    FrameResult const out_of_gas{
        .success = false, .gas_used = static_cast<uint64_t>(budget)};
    auto const access_cost = [&host](Address const &address) -> int64_t {
        return host.access_account(address) == AccessStatus::Cold
                   ? traits::cold_account_cost() + WARM_ACCOUNT_ACCESS_COST
                   : WARM_ACCOUNT_ACCESS_COST;
    };

    gas -= access_cost(target);
    if (gas < 0) {
        return out_of_gas;
    }

    if (frame.mode == FrameMode::Verify && !is_precompile<traits>(target) &&
        state.get_code_hash(target) == NULL_HASH) {
        return {
            .success = default_verify(
                state, tx, validation, frame, target, gas_fee, approvals),
            .gas_used = static_cast<uint64_t>(budget - gas)};
    }

    bool const is_static =
        frame.mode == FrameMode::Verify || frame.mode == FrameMode::Assert;
    auto msg_memory = state.vm().message_memory_ref();
    vm::Message msg{
        .kind = vm::CallKind::Call,
        .flags = is_static ? std::to_underlying(vm::CallFlags::Static) : 0u,
        .depth = 0,
        .gas = 0,
        .recipient = target,
        .sender = caller,
        .input_data = frame.data.data(),
        .input_size = frame.data.size(),
        .value = store_be_as<bytes32_t>(frame.value),
        .create2_salt = {},
        .code_address = target,
        .memory_handle = msg_memory.get(),
        .memory = msg_memory.get(),
        .memory_capacity = state.vm().message_memory_capacity(),
    };
    if constexpr (traits::eip_7702_active()) {
        if (auto const delegate = host.resolve_delegation(target)) {
            msg.code_address = *delegate;
            msg.flags |= std::to_underlying(vm::CallFlags::Delegated);
            gas -= access_cost(*delegate);
            if (gas < 0) {
                return out_of_gas;
            }
        }
    }
    msg.gas = gas;

    auto const result = execute_call_message<traits>(&host, state, msg);
    MONAD_ASSERT(result.gas_left >= 0 && result.gas_left <= gas);
    return {
        .success = result.status_code == CallStatus::Success,
        .gas_used = static_cast<uint64_t>(budget - result.gas_left)};
}

MONAD_ANONYMOUS_NAMESPACE_END

MONAD_NAMESPACE_BEGIN

template <Traits traits>
Result<std::vector<FrameReceipt>> execute_frames(
    State &state, StateHost<traits> &host, vm::TxContext &tx_context,
    FrameTransactionValidation const &validation, uint256_t const &gas_fee)
{
    MONAD_ASSERT(host.get_tx_context() == &tx_context);
    MONAD_ASSERT(host.tx_.type == TransactionType::eip8141);

    auto const &frames = host.tx_.frame.frames;
    auto const &sender = host.tx_.frame.sender;

    // Every frame's gas has to fit a message's.
    if (MONAD_UNLIKELY(
            validation.gas.gas_limit() >
            static_cast<uint64_t>(std::numeric_limits<int64_t>::max()))) {
        return TransactionError::GasLimitOverflow;
    }

    std::vector<FrameReceipt> receipts;
    receipts.reserve(frames.size());
    Approvals approvals{};

    // State snapshots are nested: the transaction, its body, then an atomic
    // batch, then the frame. A batch cannot approve and ASSERT frames come
    // last, so the nesting never has to be broken.
    state.push();
    // The first frame of the body, which is every frame after payment was
    // approved, and of the atomic batch whose snapshot is open.
    std::optional<size_t> body{};
    std::optional<size_t> batch{};
    bool batch_open = false;
    bool skip_batch = false;

    auto const reject = [&state, &host] {
        trace::on_frame_reject(host.state_tracer_, state);
        state.pop_reject();
    };
    // The frames from `first` on keep their status and gas, but everything
    // else they did is gone.
    auto const discard_frames = [&](size_t const first) {
        reject();
        for (auto &receipt : receipts | std::views::drop(first)) {
            receipt.log_count = 0;
        }
    };
    auto const invalidate = [&] {
        if (batch.has_value()) {
            reject();
        }
        if (body.has_value()) {
            reject();
        }
        reject();
    };

    if constexpr (traits::eip_3651_active()) {
        host.access_account(tx_context.block_coinbase);
    }
    state.access_account(sender);

    for (size_t i = 0; i < frames.size(); ++i) {
        auto const &frame = frames[i];
        bool const has_batch_flag = frame.flags & frame_flags::ATOMIC_BATCH;

        if (has_batch_flag && !batch_open) {
            state.push();
            batch = i;
            batch_open = true;
        }

        if (skip_batch) {
            receipts.push_back({.status = FrameStatus::Skipped});
            if (!has_batch_flag) {
                batch_open = false;
                skip_batch = false;
            }
            continue;
        }

        if (frame.mode == FrameMode::Sender && !approvals.execution) {
            invalidate();
            return TransactionError::FrameValidationFailed;
        }

        state.push();
        state.clear_transient_storage();
        tx_context.tx_origin =
            frame.mode == FrameMode::Sender ? sender : FRAME_ENTRY_POINT;
        auto const logs_before = state.logs().size();

        auto const result = execute_frame<traits>(
            state,
            host,
            validation,
            frame,
            tx_context.tx_origin,
            gas_fee,
            approvals);

        FrameReceipt receipt{
            .status =
                result.success ? FrameStatus::Success : FrameStatus::Failure,
            .execution_gas_used = result.gas_used};
        if (result.success) {
            receipt.log_count = state.logs().size() - logs_before;
            state.pop_accept();
        }
        else {
            reject();
        }
        receipts.push_back(receipt);

        if (frame.mode == FrameMode::Verify && !result.success) {
            invalidate();
            return TransactionError::FrameValidationFailed;
        }

        if (frame.mode == FrameMode::Assert && !result.success) {
            // A failed assertion undoes the body and ends the transaction,
            // which stays valid and paid for.
            MONAD_ASSERT(!batch_open);
            if (body.has_value()) {
                discard_frames(*body);
                body.reset();
            }
            receipts.resize(
                frames.size(), FrameReceipt{.status = FrameStatus::Skipped});
            break;
        }

        bool const ends_batch = batch_open && !has_batch_flag;
        if (!result.success && batch_open) {
            discard_frames(*batch);
            batch.reset();
            if (ends_batch) {
                batch_open = false;
            }
            else {
                skip_batch = true;
            }
        }
        else if (ends_batch) {
            state.pop_accept();
            batch.reset();
            batch_open = false;
        }

        if (!body.has_value() && approvals.payment) {
            MONAD_ASSERT(!batch_open);
            state.push();
            body = i + 1;
        }
    }

    if (!approvals.payment) {
        invalidate();
        return TransactionError::FrameValidationFailed;
    }
    MONAD_ASSERT(!batch.has_value());
    if (body.has_value()) {
        state.pop_accept();
    }
    state.pop_accept();
    MONAD_ASSERT(receipts.size() == frames.size());
    return receipts;
}

EXPLICIT_TRAITS(execute_frames);

MONAD_NAMESPACE_END
