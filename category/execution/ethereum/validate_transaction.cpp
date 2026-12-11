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

#include <category/core/address.hpp>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/core/likely.h>
#include <category/core/result.hpp>
#include <category/crypto/flex_auth.h>
#include <category/execution/ethereum/chain/blob_schedule.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/execution_modalities.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/transaction_gas.hpp>
#include <category/execution/ethereum/validate_transaction.hpp>
#include <category/execution/ethereum/validate_transaction_error.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/traits.hpp>

#include <boost/outcome/config.hpp>
#include <boost/outcome/success_failure.hpp>
#include <boost/outcome/try.hpp>

#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <span>

MONAD_ANONYMOUS_NAMESPACE_BEGIN

// A FLEX_AUTH scheme active in this revision, with a key and a signature of
// its exact lengths
template <Traits traits>
Result<void> static_validate_flex_auth(FlexAuth const &flex)
{
    size_t pp_length = 0;
    size_t auth_data_length = 0;
    if (MONAD_UNLIKELY(
            flex.scheme_id >= 32 ||
            ((traits::flex_auth_schemes() >> flex.scheme_id) & 1u) == 0 ||
            !monad_flex_auth_lengths(
                flex.scheme_id, &pp_length, &auth_data_length))) {
        return TransactionError::UnknownAuthScheme;
    }
    if (MONAD_UNLIKELY(
            flex.pp.size() != pp_length ||
            flex.auth_data.size() != auth_data_length)) {
        return TransactionError::InvalidAuthLength;
    }
    return BOOST_OUTCOME_V2_NAMESPACE::success();
}

MONAD_ANONYMOUS_NAMESPACE_END

MONAD_NAMESPACE_BEGIN

using BOOST_OUTCOME_V2_NAMESPACE::success;

template <Traits traits>
Result<void> static_validate_transaction(
    Transaction const &tx, std::optional<uint256_t> const &base_fee_per_gas,
    std::optional<uint64_t> const &excess_blob_gas, uint256_t const &chain_id,
    BlobSchedule const &blob_schedule)
{
    static_assert(traits::evm_rev() >= EvmRevision::Berlin);

    if (tx.type == TransactionType::monad) {
        // Report an inactive type before validating fields specific to that
        // type.
        if constexpr (!traits::monad_tx_active()) {
            return TransactionError::TypeNotSupported;
        }
        else {
            if (MONAD_UNLIKELY(!tx.sc.chain_id.has_value())) {
                return TransactionError::WrongChainId;
            }
            constexpr uint256_t max_native_fee = (uint256_t{1} << 128) - 1;
            if (MONAD_UNLIKELY(
                    *tx.sc.chain_id > std::numeric_limits<uint64_t>::max() ||
                    tx.max_fee_per_gas > max_native_fee ||
                    tx.max_priority_fee_per_gas > max_native_fee)) {
                return TransactionError::NativeQuantityOverflow;
            }
            if constexpr (!traits::flex_auth_active()) {
                if (MONAD_UNLIKELY(
                        tx.has_declared_sender() || tx.has_flex_auth())) {
                    return TransactionError::FeatureNotActive;
                }
            }
            if (tx.has_flex_auth()) {
                BOOST_OUTCOME_TRY(
                    static_validate_flex_auth<traits>(*tx.flex_auth));
            }
        }
    }

    // EIP-155
    if (MONAD_LIKELY(tx.sc.chain_id.has_value())) {
        if (MONAD_UNLIKELY(tx.sc.chain_id.value() != chain_id)) {
            return TransactionError::WrongChainId;
        }
    }

    // EIP-2718
    bool const type_supported =
        tx.type == TransactionType::legacy ||
        tx.type == TransactionType::eip2930 ||
        (tx.type == TransactionType::eip1559 &&
         traits::eip_1559_header_active()) ||
        (tx.type == TransactionType::eip4844 && traits::eip_4844_active()) ||
        (tx.type == TransactionType::eip7702 && traits::eip_7702_active()) ||
        (tx.type == TransactionType::monad && traits::monad_tx_active());
    if (MONAD_UNLIKELY(!type_supported)) {
        return TransactionError::TypeNotSupported;
    }

    // EIP-1559
    if (MONAD_UNLIKELY(tx.max_fee_per_gas < base_fee_per_gas.value_or(0))) {
        return TransactionError::MaxFeeLessThanBase;
    }

    // EIP-1559
    if (MONAD_UNLIKELY(tx.max_priority_fee_per_gas > tx.max_fee_per_gas)) {
        return TransactionError::PriorityFeeGreaterThanMax;
    }

    if constexpr (traits::eip_3860_active()) {
        // In `MONAD_TWO`, the maximum code size for contracts was increased
        // without explicitly changing every corresponding check on initcode
        // size. This meant that in some places, the maximum initcode size was
        // twice the maximum code size, but in others it differed.
        //
        // We introduced the trait parameter `max_initcode_size` to handle the
        // case where the effective max initcode size differed from twice the
        // max code size. At this call site, however, the effective max initcode
        // size has always been twice the max code size, and so it's not
        // appropriate to use `traits::max_initcode_size()` instead.
        if (MONAD_UNLIKELY(
                !tx.to.has_value() &&
                tx.data.size() > 2 * traits::max_code_size())) {
            return TransactionError::InitCodeLimitExceeded;
        }
    }

    // YP eq. 62
    if (MONAD_UNLIKELY(intrinsic_gas<traits>(tx) > tx.gas_limit)) {
        return TransactionError::IntrinsicGasGreaterThanLimit;
    }

    if constexpr (traits::eip_7623_active()) {
        if (MONAD_UNLIKELY(floor_data_gas<traits>(tx) > tx.gas_limit)) {
            return TransactionError::IntrinsicGasGreaterThanLimit;
        }
    }

    if constexpr (traits::eip_7702_active()) {
        if (tx.type == TransactionType::eip7702) {
            if (MONAD_UNLIKELY(tx.authorization_list.empty())) {
                return TransactionError::EmptyAuthorizationList;
            }
        }
    }

    // EIP-2681
    if (MONAD_UNLIKELY(tx.nonce >= std::numeric_limits<uint64_t>::max())) {
        return TransactionError::NonceExceedsMax;
    }

    // EIP-1559: check gas_limit * max_fee_per_gas doesn't overflow uint256
    if (MONAD_UNLIKELY(!max_gas_cost(tx.gas_limit, tx.max_fee_per_gas))) {
        return TransactionError::GasLimitOverflow;
    }

    // EIP-2. FLEX_AUTH replaces the ECDSA signature.
    if (MONAD_UNLIKELY(!tx.has_flex_auth() && !tx.sc.signature.is_valid())) {
        return TransactionError::InvalidSignature;
    }

    if constexpr (traits::eip_4844_active()) {
        if (tx.type == TransactionType::eip4844) {
            if (MONAD_UNLIKELY(tx.blob_versioned_hashes.empty())) {
                return TransactionError::InvalidBlobHash;
            }

            constexpr uint8_t VERSIONED_HASH_VERSION_KZG = 0x01;
            for (auto const &h : tx.blob_versioned_hashes) {
                if (MONAD_UNLIKELY(h.bytes[0] != VERSIONED_HASH_VERSION_KZG)) {
                    return TransactionError::InvalidBlobHash;
                }
            }

            if (MONAD_UNLIKELY(
                    tx.max_fee_per_blob_gas <
                    get_base_fee_per_blob_gas(
                        excess_blob_gas.value_or(0), blob_schedule))) {
                return TransactionError::GasLimitOverflow;
            }
        }
    }

    return success();
}

EXPLICIT_TRAITS(static_validate_transaction);

template <Traits traits>
Result<void> validate_transaction(
    Transaction const &tx, Address const &sender, State &state,
    uint256_t const & /*base_fee_per_gas*/,
    std::span<std::optional<Address> const> const /*authorities*/,
    trace::StateTracer &state_tracer, ExecutionMode const &mode)
{
    static_assert(is_evm_trait_v<traits>);
    if (!sender_nonce_check(mode)) {
        BOOST_OUTCOME_TRY(validate_simulation_sender_nonce(sender, state));
    }
    return validate_ethereum_transaction<traits>(
        tx, sender, state, state_tracer, mode);
}

EXPLICIT_EVM_TRAITS(validate_transaction);

MONAD_NAMESPACE_END
