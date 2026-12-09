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
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/core/result.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/vm/evm/traits.hpp>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <vector>

MONAD_NAMESPACE_BEGIN

// EIP-8141: everything that can be decided from a frame transaction alone.

inline constexpr size_t MAX_FRAMES_PER_TX = 64;

inline constexpr Address EXPIRY_VERIFIER =
    0x81413f0cf12e9b6a49b1d0439e081c577d57ffff_address;

// The caller, and ORIGIN, of every frame that does not run as the sender.
inline constexpr Address FRAME_ENTRY_POINT =
    0x00000000000000000000000000000000000000aa_address;

// A frame transaction has no gas limit field: its limit is derived from its
// intrinsic cost and the limits of its frames.
struct FrameTransactionGas
{
    uint64_t intrinsic{};
    uint64_t floor{};
    // The execution and state gas limits of every frame. There is no separate
    // state gas dimension, so a frame's state limit adds to its execution
    // limit.
    uint64_t frame_gas{};

    constexpr uint64_t gas_limit() const noexcept
    {
        return std::max(intrinsic + frame_gas, floor);
    }
};

// Does not look at the validity of the transaction, its signatures included.
// Fails if the gas limit overflows.
template <Traits traits>
Result<FrameTransactionGas> frame_transaction_gas(Transaction const &);

// What a frame transaction pays per gas. It has no fee cap per gas: `max_fee`
// is its budget for the whole gas limit, so its cap is that budget spread
// over the limit. The base fee comes out of the cap first and the priority
// fee takes what is left of it, as in EIP-1559.
Result<uint256_t> frame_gas_price(
    Transaction const &, FrameTransactionGas const &,
    uint256_t const &base_fee_per_gas);

struct FrameTransactionValidation
{
    FrameTransactionGas gas{};
    bytes32_t signature_hash{};
    // The signer each signature entry was verified against. Empty for a
    // scheme the protocol does not verify.
    std::vector<std::optional<Address>> signers{};
};

// Structural validity of a frame transaction, including verification of the
// signatures the protocol verifies.
template <Traits traits>
Result<FrameTransactionValidation>
static_validate_frame_transaction(Transaction const &);

MONAD_NAMESPACE_END
