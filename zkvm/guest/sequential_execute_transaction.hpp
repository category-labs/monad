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

#include <category/core/assert.h>
#include <category/core/config.hpp>
#include <category/execution/ethereum/chain/chain.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/execute_transaction.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/trace/event_trace.hpp>
#include <category/execution/ethereum/types/incarnation.hpp>
#include <category/execution/ethereum/validate_transaction.hpp>

#include <utility>

MONAD_NAMESPACE_BEGIN

namespace zkvm
{
    // Execute and merge without waiting, conflict checking or retrying. The
    // guest block executor merges each transaction before the next starts, so
    // no other transaction changes its pre-state in between. Reads may populate
    // BlockState caches, but insert matching original/current values. Debug
    // builds and opt-in Release diagnostics still assert can_merge.
    template <Traits traits>
    class SequentialExecuteTransaction : public ExecuteTransaction<traits>
    {
    public:
        using ExecuteTransaction<traits>::ExecuteTransaction;

        Result<Receipt> execute_sequentially()
        {
            // Only merge conflicts are ruled out. Validate before to_message
            // subtracts intrinsic gas from the unsigned gas limit.
            {
                auto validation_result = static_validate_transaction<traits>(
                    this->tx_,
                    this->header_.base_fee_per_gas,
                    this->header_.excess_blob_gas,
                    this->chain_.get_chain_id(),
                    this->chain_.get_blob_schedule(this->header_.timestamp),
                    this->calldata_tokens_);
                if (validation_result.has_error()) {
                    return std::move(validation_result).as_failure();
                }
            }

            TRACE_TXN_EVENT(StartExecution);

            // Validate the actual nonce. The speculative path overrides it and
            // relies on a merge check and retry, which this path deliberately
            // skips.
            State state{
                this->block_state_,
                Incarnation{this->header_.number, this->i_ + 1}};

            this->call_tracer_.reset();
            trace::reset(this->state_tracer_);

            auto result = this->execute_impl2(state);

            // Check before returning execution errors, as on the speculative
            // path.
#if defined(MONAD_ZKVM_CHECK_SEQUENTIAL_MERGE)
            MONAD_ASSERT(this->block_state_.can_merge(state));
#else
            MONAD_DEBUG_ASSERT(this->block_state_.can_merge(state));
#endif

            if (result.has_error()) {
                return std::move(result.error());
            }
            // Non-const lets return move the receipt into Result<Receipt>.
            auto receipt = this->execute_final(state, result.value());
            this->block_state_.merge(state);
            return receipt;
        }
    };

}

MONAD_NAMESPACE_END
