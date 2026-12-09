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
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/core/likely.h>
#include <category/core/monad_exception.hpp>
#include <category/core/result.hpp>
#include <category/execution/ethereum/block_hash_buffer.hpp>
#include <category/execution/ethereum/chain/chain.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/event/record_txn_events.hpp>
#include <category/execution/ethereum/execute_frames.hpp>
#include <category/execution/ethereum/frame_transaction.hpp>
#include <category/execution/ethereum/metrics/block_metrics.hpp>
#include <category/execution/ethereum/reserve_balance.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/state_host.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/trace/event_trace.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/tx_context.hpp>
#include <category/execution/ethereum/types/incarnation.hpp>
#include <category/execution/ethereum/validate_transaction_error.hpp>
#include <category/execution/monad/chain/monad_chain.hpp>
#include <category/execution/monad/execute_frame_transaction.hpp>
#include <category/execution/monad/frame_transaction.hpp>
#include <category/execution/monad/staking/priority_fee.hpp>
#include <category/execution/monad/validate_monad_transaction.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/traits.hpp>

#include <boost/fiber/future/future.hpp>
#include <boost/outcome/success_failure.hpp>
#include <boost/outcome/try.hpp>

#include <cstdint>
#include <utility>
#include <vector>

MONAD_NAMESPACE_BEGIN

template <Traits traits>
ExecuteFrameTransaction<traits>::ExecuteFrameTransaction(
    Chain const &chain, uint64_t const i, Transaction const &tx,
    Address const &sender, BlockHeader const &header,
    BlockHashBuffer const &block_hash_buffer, BlockState &block_state,
    BlockMetrics &block_metrics, boost::fibers::future<void> &prev,
    CallTracerBase &call_tracer, trace::StateTracer &state_tracer,
    ChainContext<traits> const &chain_ctx,
    ExecutionEventRecorder *const exec_recorder, bool const trace_transfers)
    : chain_{chain}
    , i_{i}
    , tx_{tx}
    , sender_{sender}
    , header_{header}
    , block_hash_buffer_{block_hash_buffer}
    , block_state_{block_state}
    , block_metrics_{block_metrics}
    , prev_{prev}
    , call_tracer_{call_tracer}
    , state_tracer_{state_tracer}
    , chain_ctx_{chain_ctx}
    , exec_recorder_{exec_recorder}
    , trace_transfers_{trace_transfers}
{
    MONAD_ASSERT(tx.type == TransactionType::eip8141);
    MONAD_ASSERT(sender == tx.frame.sender);
    record_txn_header_events(
        exec_recorder_, static_cast<uint32_t>(i), tx, sender, {});
}

template <Traits traits>
Result<typename ExecuteFrameTransaction<traits>::Validation>
ExecuteFrameTransaction<traits>::static_validate() const
{
    // EIP-155
    if (MONAD_UNLIKELY(tx_.sc.chain_id != chain_.get_chain_id())) {
        return TransactionError::WrongChainId;
    }

    Validation validation{};
    BOOST_OUTCOME_TRY(
        validation.frame, static_validate_frame_transaction<traits>(tx_));
    auto const base_fee_per_gas = header_.base_fee_per_gas.value_or(0);
    BOOST_OUTCOME_TRY(
        validation.gas_price,
        frame_gas_price(tx_, validation.frame.gas, base_fee_per_gas));
    BOOST_OUTCOME_TRY(
        validation.gas_fee,
        frame_gas_fee(tx_, validation.frame.gas, base_fee_per_gas));
    return validation;
}

template <Traits traits>
Result<void> ExecuteFrameTransaction<traits>::validate(
    State &state, Validation const &validation) const
{
    BOOST_OUTCOME_TRY(validate_frame_transaction_admission<traits>(
        tx_, validation.frame, state));
    if (MONAD_UNLIKELY(state.get_nonce(sender_) != tx_.nonce)) {
        return TransactionError::BadNonce;
    }
    if (MONAD_UNLIKELY(state.get_balance(sender_) < validation.gas_fee)) {
        return MonadTransactionError::InsufficientBalanceForFee;
    }
    return outcome::success();
}

template <Traits traits>
Result<std::vector<FrameReceipt>> ExecuteFrameTransaction<traits>::execute(
    State &state, Validation const &validation)
{
    if (auto valid = validate(state, validation); !valid) {
        // RELAXED MERGE
        // if transaction validation fails using current values, require
        // exact match during merge as a precaution
        state.set_validate_exact_balance(sender_);
        return std::move(valid).as_failure();
    }

    auto tx_context = make_tx_context(
        tx_,
        sender_,
        validation.gas_price,
        header_,
        chain_.get_chain_id(),
        chain_.get_blob_schedule(header_.timestamp));
    StateHost<traits> host{
        call_tracer_,
        state_tracer_,
        tx_context,
        block_hash_buffer_,
        state,
        tx_,
        header_.base_fee_per_gas,
        i_,
        chain_ctx_,
        trace_transfers_};

    init_reserve_balance_context<traits>(
        state,
        sender_,
        tx_,
        header_.base_fee_per_gas,
        i_,
        state_tracer_,
        chain_ctx_);

    return execute_frames<traits>(
        state, host, tx_context, validation.frame, validation.gas_fee);
}

template <Traits traits>
Receipt ExecuteFrameTransaction<traits>::execute_final(
    State &state, Validation const &validation,
    std::vector<FrameReceipt> frames)
{
    // The sender paid for the whole gas limit when its VERIFY frame approved
    // payment, and none of that is refunded.
    auto const gas_used = validation.frame.gas.gas_limit();
    uint256_t const reward =
        uint256_t{gas_used} *
        (validation.gas_price - header_.base_fee_per_gas.value_or(0));
    if constexpr (traits::mip_11_active()) {
        staking::collect_priority_fee(state, reward);
    }
    else {
        state.add_to_balance(header_.beneficiary, reward);
    }

    state.destruct_suicides<traits>();
    state.destruct_touched_dead();

    Receipt receipt{
        .status = 1u,
        .gas_used = gas_used,
        .type = tx_.type,
        .payer = sender_,
        .frames = std::move(frames)};
    for (auto const &log : state.logs()) {
        receipt.add_log(log);
    }

    // The call tracer is not finished: that attributes the transaction's gas
    // to its first call, and a frame transaction has a call for each frame
    // that makes one.
    trace::run_tracer<traits>(state_tracer_, state);
    record_txn_output_events(
        exec_recorder_,
        static_cast<uint32_t>(i_),
        receipt,
        call_tracer_.get_call_frames(),
        state);

    return receipt;
}

template <Traits traits>
Result<Receipt> ExecuteFrameTransaction<traits>::operator()()
{
    TRACE_TXN_EVENT(StartTxn);

    auto validation = static_validate();
    if (validation.has_error()) {
        prev_.wait();
        return std::move(validation).as_failure();
    }

    {
        TRACE_TXN_EVENT(StartExecution);

        State state{block_state_, Incarnation{header_.number, i_ + 1}};
        state.set_original_nonce(sender_, tx_.nonce);

        call_tracer_.reset();
        trace::reset(state_tracer_);

        auto result = execute(state, validation.value());

        {
            TRACE_TXN_EVENT(StartStall);
            prev_.wait();
        }

        if (block_state_.can_merge(state)) {
            if (result.has_error()) {
                return std::move(result.error());
            }
            auto const receipt = execute_final(
                state, validation.value(), std::move(result.value()));
            block_state_.merge(state);
            return receipt;
        }
    }
    ++block_metrics_.num_retries;
    {
        TRACE_TXN_EVENT(StartRetry);

        State state{block_state_, Incarnation{header_.number, i_ + 1}};

        call_tracer_.reset();
        trace::reset(state_tracer_);

        auto result = execute(state, validation.value());

        MONAD_ASSERT_THROW(
            block_state_.can_merge(state), "block state cannot be merged");
        if (result.has_error()) {
            return std::move(result.error());
        }
        auto const receipt =
            execute_final(state, validation.value(), std::move(result.value()));
        block_state_.merge(state);
        return receipt;
    }
}

EXPLICIT_MONAD_TRAITS_CLASS(ExecuteFrameTransaction);

MONAD_NAMESPACE_END
