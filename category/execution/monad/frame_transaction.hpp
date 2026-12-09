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
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/frame_transaction.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/vm/evm/traits.hpp>

MONAD_NAMESPACE_BEGIN

// EIP-8141 lets the code of a transaction's frames decide, as they run,
// whether the transaction is valid and who pays for it. Monad agrees on a
// block before executing it, so it admits only the frame transactions whose
// validation cannot fail at execution: those the sender signed, under a scheme
// the protocol verifies, and that nothing else approves.
//
// The transaction is statically valid, with `validation` the outcome. It is
// admitted if:
// - its first frame is its only VERIFY frame, and that frame approves both
//   execution and payment and has at least the gas the protocol's own
//   verifier needs;
// - no other frame carries an approval flag;
// - it has exactly one signature, over its signing hash, that the protocol
//   verified to be the sender's;
// - the sender has no code, a delegation included.
template <Traits traits>
    requires is_monad_trait_v<traits>
Result<void> validate_frame_transaction_admission(
    Transaction const &, FrameTransactionValidation const &, State &);

// What the sender of a frame transaction is charged for gas: its whole gas
// limit, as Monad charges every transaction, at `frame_gas_price`.
Result<uint256_t> frame_gas_fee(
    Transaction const &, FrameTransactionGas const &,
    uint256_t const &base_fee_per_gas);

MONAD_NAMESPACE_END
