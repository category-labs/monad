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

#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/core/result.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/evm/tx_context.hpp>

#include <vector>

MONAD_NAMESPACE_BEGIN

struct FrameTransactionValidation;
class State;
template <Traits traits>
struct StateHost;

/**
 * Runs the frames of the host's EIP-8141 transaction in order and returns a
 * receipt for each. The transaction must have passed static validation, of
 * which `FrameTransactionValidation` is the result.
 *
 * `gas_fee` is what the sender pays for the transaction. It is charged, and
 * the transaction's nonce is spent, when a VERIFY frame approves payment.
 *
 * Fails if the frames do not validate the transaction: a VERIFY frame failed,
 * a SENDER frame came before the sender approved execution, or no frame
 * approved payment. Nothing the frames did remains in that case.
 *
 * `tx_context` must be the object the host serves to the VM: ORIGIN differs
 * from frame to frame.
 */
template <Traits traits>
Result<std::vector<FrameReceipt>> execute_frames(
    State &, StateHost<traits> &, vm::TxContext &tx_context,
    FrameTransactionValidation const &, uint256_t const &gas_fee);

MONAD_NAMESPACE_END
