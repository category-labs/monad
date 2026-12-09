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

#include <category/core/assert.h>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/core/likely.h>
#include <category/core/result.hpp>
#include <category/execution/ethereum/core/frame.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/frame_transaction.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/monad/frame_transaction.hpp>
#include <category/execution/monad/validate_monad_transaction.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/traits.hpp>

#include <boost/outcome/success_failure.hpp>
#include <boost/outcome/try.hpp>

#include <cstdint>
#include <ranges>

MONAD_ANONYMOUS_NAMESPACE_BEGIN

constexpr uint8_t APPROVAL_FLAGS =
    frame_flags::APPROVE_PAYMENT | frame_flags::APPROVE_EXECUTION;

// A cold access to the frame's target, which is what EIP-8141 charges a frame
// before its target runs.
template <Traits traits>
constexpr uint64_t MIN_VERIFY_FRAME_GAS =
    static_cast<uint64_t>(traits::cold_account_cost()) + 100;

MONAD_ANONYMOUS_NAMESPACE_END

MONAD_NAMESPACE_BEGIN

template <Traits traits>
    requires is_monad_trait_v<traits>
Result<void> validate_frame_transaction_admission(
    Transaction const &tx, FrameTransactionValidation const &validation,
    State &state)
{
    MONAD_ASSERT(tx.type == TransactionType::eip8141);
    auto const &payload = tx.frame;
    auto const &frames = payload.frames;
    auto const &signatures = payload.signatures;
    MONAD_ASSERT(!frames.empty());
    MONAD_ASSERT(validation.signers.size() == signatures.size());

    // Static validity requires a frame that approves execution to target the
    // sender.
    auto const &verify = frames.front();
    if (MONAD_UNLIKELY(verify.mode != FrameMode::Verify)) {
        return MonadTransactionError::FirstFrameNotVerify;
    }
    if (MONAD_UNLIKELY((verify.flags & APPROVAL_FLAGS) != APPROVAL_FLAGS)) {
        return MonadTransactionError::VerifyFrameMissingApproval;
    }
    if (MONAD_UNLIKELY(
            verify.execution_gas_limit + verify.state_gas_limit <
            MIN_VERIFY_FRAME_GAS<traits>)) {
        return MonadTransactionError::VerifyFrameGasTooLow;
    }
    for (auto const &frame : frames | std::views::drop(1)) {
        if (MONAD_UNLIKELY(frame.mode == FrameMode::Verify)) {
            return MonadTransactionError::MultipleVerifyFrames;
        }
        if (MONAD_UNLIKELY((frame.flags & APPROVAL_FLAGS) != 0)) {
            return MonadTransactionError::ApprovalOutsideVerifyFrame;
        }
    }

    if (MONAD_UNLIKELY(signatures.size() != 1)) {
        return MonadTransactionError::FrameSignatureCountNotOne;
    }
    if (MONAD_UNLIKELY(signatures.front().message.has_value())) {
        return MonadTransactionError::FrameSignatureDigestNotSupported;
    }
    auto const &signer = validation.signers.front();
    if (MONAD_UNLIKELY(!signer.has_value())) {
        return MonadTransactionError::FrameSignatureNotVerified;
    }
    if (MONAD_UNLIKELY(*signer != payload.sender)) {
        return MonadTransactionError::FrameSignerNotSender;
    }

    if (MONAD_UNLIKELY(state.get_code_hash(payload.sender) != NULL_HASH)) {
        return MonadTransactionError::FrameSenderHasCode;
    }
    return outcome::success();
}

EXPLICIT_MONAD_TRAITS(validate_frame_transaction_admission);

Result<uint256_t> frame_gas_fee(
    Transaction const &tx, FrameTransactionGas const &gas,
    uint256_t const &base_fee_per_gas)
{
    BOOST_OUTCOME_TRY(
        auto const price, frame_gas_price(tx, gas, base_fee_per_gas));
    // No more than `max_fee`, which is what bounds the price.
    return uint256_t{gas.gas_limit()} * price;
}

MONAD_NAMESPACE_END
