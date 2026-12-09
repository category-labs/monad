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
#include <category/core/result.hpp>
#include <category/execution/ethereum/chain/chain.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/frame_transaction.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/vm/evm/traits.hpp>

#include <boost/fiber/future/future.hpp>

#include <cstdint>
#include <vector>

MONAD_NAMESPACE_BEGIN

class BlockHashBuffer;
struct BlockHeader;
struct BlockMetrics;
class BlockState;
struct CallTracerBase;
struct Chain;
class ExecutionEventRecorder;
class State;
struct Transaction;

/**
 * Executes an EIP-8141 frame transaction.
 *
 * The transaction is invalid, as one with a bad signature is, unless it is
 * statically valid, Monad admits it, and its sender has its nonce and the
 * balance for its gas fee. An admitted transaction's frames cannot fail to
 * validate it.
 *
 * The sender is charged for the whole gas limit, which is the transaction's
 * intrinsic gas and the gas limits of its frames, whatever the frames use.
 */
template <Traits traits>
class ExecuteFrameTransaction
{
    Chain const &chain_;
    uint64_t i_;
    Transaction const &tx_;
    Address const &sender_;
    BlockHeader const &header_;
    BlockHashBuffer const &block_hash_buffer_;
    BlockState &block_state_;
    BlockMetrics &block_metrics_;
    boost::fibers::future<void> &prev_;
    CallTracerBase &call_tracer_;
    trace::StateTracer &state_tracer_;
    ChainContext<traits> const &chain_ctx_;
    ExecutionEventRecorder *exec_recorder_;
    bool trace_transfers_;

    // Everything about the transaction that does not depend on state.
    struct Validation
    {
        FrameTransactionValidation frame;
        uint256_t gas_price;
        uint256_t gas_fee;
    };

    Result<Validation> static_validate() const;
    Result<void> validate(State &, Validation const &) const;
    Result<std::vector<FrameReceipt>> execute(State &, Validation const &);
    Receipt
    execute_final(State &, Validation const &, std::vector<FrameReceipt>);

public:
    ExecuteFrameTransaction(
        Chain const &, uint64_t i, Transaction const &, Address const &,
        BlockHeader const &, BlockHashBuffer const &, BlockState &,
        BlockMetrics &, boost::fibers::future<void> &prev, CallTracerBase &,
        trace::StateTracer &, ChainContext<traits> const &,
        ExecutionEventRecorder *, bool trace_transfers);
    ExecuteFrameTransaction(
        Chain const &, uint64_t, Transaction const &, Address const &,
        BlockHeader const &, BlockHashBuffer const &, BlockState &,
        BlockMetrics &, boost::fibers::future<void> &, CallTracerBase &,
        trace::StateTracer &, ChainContext<traits> const &&,
        ExecutionEventRecorder *, bool) = delete;

    Result<Receipt> operator()();
};

MONAD_NAMESPACE_END
