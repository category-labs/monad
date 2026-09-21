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

#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/checked_math.hpp>
#include <category/core/config.hpp>
#include <category/core/keccak.hpp>
#include <category/core/likely.h>
#include <category/core/result.hpp>
#include <category/execution/ethereum/chain/chain.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/rlp/block_rlp.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/transaction_gas.hpp>
#include <category/execution/ethereum/validate_block.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/switch_traits.hpp>
#include <category/vm/evm/traits.hpp>

#include <boost/outcome/config.hpp>
// TODO unstable paths between versions
#if __has_include(<boost/outcome/experimental/status-code/status-code/config.hpp>)
    #include <boost/outcome/experimental/status-code/status-code/config.hpp>
    #include <boost/outcome/experimental/status-code/status-code/generic_code.hpp>
#else
    #include <boost/outcome/experimental/status-code/config.hpp>
    #include <boost/outcome/experimental/status-code/generic_code.hpp>
#endif
#include <boost/outcome/success_failure.hpp>
#include <boost/outcome/try.hpp>

#include <cstdint>
#include <initializer_list>
#include <limits>
#include <utility>
#include <vector>

MONAD_NAMESPACE_BEGIN

using BOOST_OUTCOME_V2_NAMESPACE::success;

Receipt::Bloom compute_bloom(std::vector<Receipt> const &receipts)
{
    Receipt::Bloom bloom{};
    for (auto const &receipt : receipts) {
        for (unsigned i = 0; i < bloom.size(); ++i) {
            bloom[i] |= receipt.bloom[i];
        }
    }
    return bloom;
}

bytes32_t compute_ommers_hash(std::vector<BlockHeader> const &ommers)
{
    if (ommers.empty()) {
        return NULL_LIST_HASH;
    }
    return to_bytes(keccak256(rlp::encode_ommers(ommers)));
}

template <Traits traits>
Result<void> static_validate_header(BlockHeader const &header)
{
    static_assert(traits::evm_rev() >= EvmRevision::TangerineWhistle);

    // YP eq. 56
    if (MONAD_UNLIKELY(header.gas_limit < 5000)) {
        return BlockError::InvalidGasLimit;
    }

    // EIP-1985
    if (MONAD_UNLIKELY(
            header.gas_limit > std::numeric_limits<int64_t>::max())) {
        return BlockError::InvalidGasLimit;
    }

    // YP eq. 56: also checked here for guests and ommers, which skip
    // validate_output_header.
    if (MONAD_UNLIKELY(header.gas_used > header.gas_limit)) {
        return BlockError::GasAboveLimit;
    }

    // YP eq. 56
    if (MONAD_UNLIKELY(header.extra_data.length() > 32)) {
        return BlockError::ExtraDataTooLong;
    }

    if constexpr (!traits::eip_1559_header_active()) {
        if (MONAD_UNLIKELY(header.base_fee_per_gas.has_value())) {
            return BlockError::FieldBeforeFork;
        }
    }
    else if (MONAD_UNLIKELY(!header.base_fee_per_gas.has_value())) {
        return BlockError::MissingField;
    }

    if constexpr (!traits::eip_7685_header_active()) {
        if (MONAD_UNLIKELY(header.requests_hash.has_value())) {
            return BlockError::FieldBeforeFork;
        }
    }
    else if (MONAD_UNLIKELY(!header.requests_hash.has_value())) {
        return BlockError::MissingField;
    }

    if constexpr (!traits::eip_4844_header_active()) {
        if (MONAD_UNLIKELY(
                header.blob_gas_used.has_value() ||
                header.excess_blob_gas.has_value())) {
            return BlockError::FieldBeforeFork;
        }
    }
    else if (MONAD_UNLIKELY(
                 !header.blob_gas_used.has_value() ||
                 !header.excess_blob_gas.has_value())) {
        return BlockError::MissingField;
    }

    if constexpr (!traits::eip_4788_active()) {
        if (MONAD_UNLIKELY(header.parent_beacon_block_root.has_value())) {
            return BlockError::FieldBeforeFork;
        }
    }
    else if (MONAD_UNLIKELY(!header.parent_beacon_block_root.has_value())) {
        return BlockError::MissingField;
    }

    if constexpr (!traits::eip_4895_active()) {
        if (MONAD_UNLIKELY(header.withdrawals_root.has_value())) {
            return BlockError::FieldBeforeFork;
        }
    }
    else if (MONAD_UNLIKELY(!header.withdrawals_root.has_value())) {
        return BlockError::MissingField;
    }

    if constexpr (traits::eip_3675_active()) {
        if (MONAD_UNLIKELY(header.difficulty != 0)) {
            return BlockError::PowBlockAfterMerge;
        }

        constexpr byte_string_fixed<8> empty_nonce{
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00};
        if (MONAD_UNLIKELY(header.nonce != empty_nonce)) {
            return BlockError::InvalidNonce;
        }

        if (MONAD_UNLIKELY(header.ommers_hash != NULL_LIST_HASH)) {
            return BlockError::WrongOmmersHash;
        }
    }

    // EIP-7843 (requires EIP-7928)
    if constexpr (!traits::eip_7843_active()) {
        if (MONAD_UNLIKELY(
                header.block_access_list_hash.has_value() ||
                header.slot_number.has_value())) {
            return BlockError::FieldBeforeFork;
        }
    }
    else {
        if (MONAD_UNLIKELY(
                !header.block_access_list_hash.has_value() ||
                !header.slot_number.has_value())) {
            return BlockError::MissingField;
        }
    }

    return success();
}

EXPLICIT_TRAITS(static_validate_header);

template <Traits traits>
Result<void> static_validate_ommers(Chain const &chain, Block const &block)
{
    // YP eq. 33
    if (compute_ommers_hash(block.ommers) != block.header.ommers_hash) {
        return BlockError::WrongOmmersHash;
    }

    if constexpr (traits::eip_3675_active()) {
        if (MONAD_UNLIKELY(!block.ommers.empty())) {
            return BlockError::TooManyOmmers;
        }
    }

    // YP eq. 167
    if (MONAD_UNLIKELY(block.ommers.size() > 2)) {
        return BlockError::TooManyOmmers;
    }

    // Verified in go-ethereum
    if (MONAD_UNLIKELY(
            block.ommers.size() == 2 && block.ommers[0] == block.ommers[1])) {
        return BlockError::DuplicateOmmers;
    }

    // YP eq. 167
    for (auto const &ommer : block.ommers) {
        EvmRevision const rev =
            chain.get_revision(ommer.number, ommer.timestamp);
        BOOST_OUTCOME_TRY([&] {
            SWITCH_EVM_TRAITS(static_validate_header, ommer);
            MONAD_ABORT_PRINTF(
                "unhandled ommer rev switch case: %d", std::to_underlying(rev));
        }());
    }

    return success();
}

template <Traits traits>
Result<void> static_validate_4844(Chain const &chain, Block const &block)
{
    if constexpr (traits::eip_4844_header_active()) {
        uint64_t blob_gas_used = 0;
        for (auto const &tx : block.transactions) {
            if (tx.type == TransactionType::eip4844) {
                blob_gas_used += get_total_blob_gas(tx);
            }
        }
        auto const blob_schedule =
            chain.get_blob_schedule(block.header.timestamp);
        if (MONAD_UNLIKELY(
                blob_gas_used > max_blob_gas_per_block(blob_schedule))) {
            return BlockError::GasAboveLimit;
        }
        if (MONAD_UNLIKELY(
                block.header.blob_gas_used.value() != blob_gas_used)) {
            return BlockError::InvalidGasUsed;
        }
    }
    return success();
}

template <Traits traits>
Result<void> static_validate_4844_parent(
    Chain const &chain, Block const &block, BlockHeader const &parent_header)
{
    if constexpr (traits::eip_4844_active()) {
        auto const blob_schedule =
            chain.get_blob_schedule(block.header.timestamp);
        uint64_t const expected_excess_blob_gas =
            calc_excess_blob_gas<traits>(parent_header, blob_schedule);
        if (MONAD_UNLIKELY(
                block.header.excess_blob_gas.value() !=
                expected_excess_blob_gas)) {
            return BlockError::InvalidExcessBlobGas;
        }
    }
    return success();
}

template <Traits traits>
Result<void> static_validate_body(Chain const &chain, Block const &block)
{
    if constexpr (!traits::eip_4895_active()) {
        if (MONAD_UNLIKELY(block.withdrawals.has_value())) {
            return BlockError::FieldBeforeFork;
        }
    }
    else {
        if (MONAD_UNLIKELY(!block.withdrawals.has_value())) {
            return BlockError::MissingField;
        }
    }

    BOOST_OUTCOME_TRY(static_validate_ommers<traits>(chain, block));
    BOOST_OUTCOME_TRY(static_validate_4844<traits>(chain, block));

    return success();
}

template <Traits traits>
Result<void> static_validate_block(Chain const &chain, Block const &block)
{
    BOOST_OUTCOME_TRY(static_validate_header<traits>(block.header));

    BOOST_OUTCOME_TRY(static_validate_body<traits>(chain, block));

    return success();
}

EXPLICIT_TRAITS(static_validate_block);

template <Traits traits>
    requires is_evm_trait_v<traits>
Result<void> static_validate_ethereum_header_with_parent(
    BlockHeader const &header, BlockHeader const &parent)
{
    // EIP-1559 constants.
    constexpr uint64_t GAS_LIMIT_BOUND_DIVISOR = 1024;
    constexpr uint64_t ELASTICITY_MULTIPLIER = 2;
    constexpr uint64_t BASE_FEE_MAX_CHANGE_DENOMINATOR = 8;
    constexpr uint64_t INITIAL_BASE_FEE = 1'000'000'000;

    // YP eq. 53: timestamp must strictly increase.
    if (MONAD_UNLIKELY(header.timestamp <= parent.timestamp)) {
        return BlockError::InvalidTimestamp;
    }

    // EIP-1559: at London activation the block gas limit doubles, so the
    // delta below is measured against twice the parent's.
    uint64_t parent_gas_limit = parent.gas_limit;
    if constexpr (traits::evm_rev() >= EvmRevision::London) {
        if (!parent.base_fee_per_gas.has_value()) {
            if (MONAD_UNLIKELY(
                    parent_gas_limit > std::numeric_limits<uint64_t>::max() /
                                           ELASTICITY_MULTIPLIER)) {
                return BlockError::InvalidGasLimit;
            }
            parent_gas_limit *= ELASTICITY_MULTIPLIER;
        }
    }

    // YP eq. 47-48: gas limit delta must be strictly less than the bound.
    uint64_t const bound = parent_gas_limit / GAS_LIMIT_BOUND_DIVISOR;
    uint64_t const delta = header.gas_limit > parent_gas_limit
                               ? header.gas_limit - parent_gas_limit
                               : parent_gas_limit - header.gas_limit;
    if (MONAD_UNLIKELY(delta >= bound)) {
        return BlockError::InvalidGasLimit;
    }

    if constexpr (traits::evm_rev() >= EvmRevision::London) {
        if (MONAD_UNLIKELY(!header.base_fee_per_gas.has_value())) {
            return BlockError::MissingField;
        }

        uint256_t expected;
        if (!parent.base_fee_per_gas.has_value()) {
            // EIP-1559 sets a fixed initial base fee at London activation.
            expected = uint256_t{INITIAL_BASE_FEE};
        }
        else {
            uint256_t const parent_base_fee = parent.base_fee_per_gas.value();
            uint64_t const target = parent.gas_limit / ELASTICITY_MULTIPLIER;
            // The parent is not validated here; guard against division by zero.
            if (MONAD_UNLIKELY(target == 0)) {
                return BlockError::InvalidGasLimit;
            }
            if (parent.gas_used == target) {
                expected = parent_base_fee;
            }
            else {
                bool const increasing = parent.gas_used > target;
                uint64_t const gas_delta = increasing
                                               ? parent.gas_used - target
                                               : target - parent.gas_used;
                // Combining the divisors preserves rounding.
                auto const divisor = uint256_t{target} *
                                     uint256_t{BASE_FEE_MAX_CHANGE_DENOMINATOR};
                auto const delta = checked_wide_mul_div(
                    parent_base_fee, uint256_t{gas_delta}, divisor);
                if (MONAD_UNLIKELY(delta.has_error())) {
                    return BlockError::InvalidBaseFeePerGas;
                }
                uint256_t const d = delta.value();
                if (increasing) {
                    // EIP-1559 requires an increase of at least one wei.
                    auto const fee =
                        checked_add(parent_base_fee, d == 0 ? uint256_t{1} : d);
                    if (MONAD_UNLIKELY(fee.has_error())) {
                        return BlockError::InvalidBaseFeePerGas;
                    }
                    expected = fee.value();
                }
                else {
                    expected = parent_base_fee - d;
                }
            }
        }
        if (MONAD_UNLIKELY(header.base_fee_per_gas.value() != expected)) {
            return BlockError::InvalidBaseFeePerGas;
        }
    }

    return success();
}

EXPLICIT_EVM_TRAITS(static_validate_ethereum_header_with_parent);

template <Traits traits>
    requires is_evm_trait_v<traits>
Result<void> static_validate_block_with_parent(
    Chain const &chain, Block const &block, BlockHeader const &parent_header)
{
    BOOST_OUTCOME_TRY(static_validate_block<traits>(chain, block));
    BOOST_OUTCOME_TRY(static_validate_ethereum_header_with_parent<traits>(
        block.header, parent_header));
    BOOST_OUTCOME_TRY(
        static_validate_4844_parent<traits>(chain, block, parent_header));

    return success();
}

EXPLICIT_EVM_TRAITS(static_validate_block_with_parent);

template <Traits traits>
    requires is_monad_trait_v<traits>
Result<void> static_validate_block_with_parent(
    Chain const &chain, Block const &block, BlockHeader const &parent_header)
{
    BOOST_OUTCOME_TRY(static_validate_block<traits>(chain, block));
    BOOST_OUTCOME_TRY(
        static_validate_4844_parent<traits>(chain, block, parent_header));

    return success();
}

EXPLICIT_MONAD_TRAITS(static_validate_block_with_parent);

Result<void>
validate_output_header(BlockHeader const &input, BlockHeader const &output)
{
    // First, validate execution inputs.
    if (MONAD_UNLIKELY(input.ommers_hash != output.ommers_hash)) {
        return BlockError::WrongOmmersHash;
    }
    if (MONAD_UNLIKELY(input.transactions_root != output.transactions_root)) {
        return BlockError::WrongMerkleRoot;
    }
    if (MONAD_UNLIKELY(input.withdrawals_root != output.withdrawals_root)) {
        return BlockError::WrongMerkleRoot;
    }

    // Second, validate execution outputs known before commit.

    // YP eq. 170
    if (MONAD_UNLIKELY(input.gas_used != output.gas_used)) {
        return BlockError::InvalidGasUsed;
    }

    // YP eq. 56
    if (MONAD_UNLIKELY(output.gas_used > output.gas_limit)) {
        return BlockError::GasAboveLimit;
    }

    // YP eq. 33
    if (MONAD_UNLIKELY(input.logs_bloom != output.logs_bloom)) {
        return BlockError::WrongLogsBloom;
    }

    if (MONAD_UNLIKELY(input.parent_hash != output.parent_hash)) {
        return BlockError::WrongParentHash;
    }

    // Lastly, validate execution outputs only known after commit.
    if (MONAD_UNLIKELY(input.state_root != output.state_root)) {
        return BlockError::WrongMerkleRoot;
    }
    if (MONAD_UNLIKELY(input.receipts_root != output.receipts_root)) {
        return BlockError::WrongMerkleRoot;
    }

    return success();
}

MONAD_NAMESPACE_END

BOOST_OUTCOME_SYSTEM_ERROR2_NAMESPACE_BEGIN

std::initializer_list<
    quick_status_code_from_enum<monad::BlockError>::mapping> const &
quick_status_code_from_enum<monad::BlockError>::value_mappings()
{
    using monad::BlockError;

    static std::initializer_list<mapping> const v = {
        {BlockError::Success, "success", {errc::success}},
        {BlockError::GasAboveLimit, "gas above limit", {}},
        {BlockError::InvalidGasLimit, "invalid gas limit", {}},
        {BlockError::ExtraDataTooLong, "extra data too long", {}},
        {BlockError::WrongOmmersHash, "wrong ommers hash", {}},
        {BlockError::WrongParentHash, "wrong parent hash", {}},
        {BlockError::FieldBeforeFork, "field before fork", {}},
        {BlockError::MissingField, "missing field", {}},
        {BlockError::PowBlockAfterMerge, "pow block after merge", {}},
        {BlockError::InvalidNonce, "invalid nonce", {}},
        {BlockError::TooManyOmmers, "too many ommers", {}},
        {BlockError::DuplicateOmmers, "duplicate ommers", {}},
        {BlockError::InvalidOmmerHeader, "invalid ommer header", {}},
        {BlockError::WrongLogsBloom, "wrong logs bloom", {}},
        {BlockError::InvalidGasUsed, "invalid gas used", {}},
        {BlockError::InvalidExcessBlobGas, "invalid excess blob gas", {}},
        {BlockError::WrongMerkleRoot, "wrong merkle root", {}},
        {BlockError::SystemCallMissingCode,
         "system call target has no code",
         {}},
        {BlockError::SystemCallFailed, "system call failed", {}},
        {BlockError::InvalidRequestsHash, "invalid requests hash", {}},
        {BlockError::InvalidDepositLog, "invalid deposit log", {}},
        {BlockError::InvalidBaseFeePerGas, "invalid base fee per gas", {}},
        {BlockError::InvalidTimestamp, "invalid timestamp", {}}};

    return v;
}

BOOST_OUTCOME_SYSTEM_ERROR2_NAMESPACE_END
