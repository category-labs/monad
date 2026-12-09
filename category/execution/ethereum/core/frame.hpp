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

#include <category/core/address.hpp>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/int.hpp>

#include <cstdint>
#include <optional>
#include <vector>

MONAD_NAMESPACE_BEGIN

// EIP-8141

enum class FrameMode : uint8_t
{
    Default = 0,
    Verify = 1,
    Sender = 2,
    Assert = 3, // EIP-7906
};

namespace frame_flags
{
    inline constexpr uint8_t APPROVE_PAYMENT = 1;
    inline constexpr uint8_t APPROVE_EXECUTION = 2;
    inline constexpr uint8_t ATOMIC_BATCH = 4;

    inline constexpr uint8_t ALL =
        APPROVE_PAYMENT | APPROVE_EXECUTION | ATOMIC_BATCH;
}

enum class FrameStatus : uint8_t
{
    Failure = 0,
    Success = 1,
    // The frame never ran: an earlier frame of its atomic batch failed, or
    // an earlier ASSERT frame did.
    Skipped = 2,
};

struct Frame
{
    FrameMode mode{};
    uint8_t flags{};
    std::optional<Address> to{}; // empty selects the transaction's sender
    uint64_t execution_gas_limit{};
    uint64_t state_gas_limit{};
    uint256_t value{};
    byte_string data{};

    friend bool operator==(Frame const &, Frame const &) = default;
};

static_assert(sizeof(Frame) == 104);
static_assert(alignof(Frame) == 8);

enum class FrameSignatureScheme : uint8_t
{
    Arbitrary = 0,
    Secp256k1 = 1,
    P256 = 2,
};

struct FrameSignature
{
    FrameSignatureScheme scheme{};
    byte_string signer{};
    // An explicit digest; empty selects the transaction's signing hash.
    std::optional<bytes32_t> message{};
    byte_string signature{};

    friend bool
    operator==(FrameSignature const &, FrameSignature const &) = default;
};

static_assert(sizeof(FrameSignature) == 112);
static_assert(alignof(FrameSignature) == 8);

// The fields of a type-6 transaction that no other transaction type has. The
// rest of its payload is held in `Transaction`: `sc.chain_id`, `nonce` (the
// nonce sequence), `max_priority_fee_per_gas` and `blob_versioned_hashes`.
struct FramePayload
{
    std::vector<uint256_t> nonce_keys{}; // EIP-8250
    Address sender{};
    std::vector<Frame> frames{};
    std::vector<FrameSignature> signatures{};
    uint256_t max_fee{}; // total fee budget in wei, not a price per gas

    friend bool
    operator==(FramePayload const &, FramePayload const &) = default;
};

static_assert(sizeof(FramePayload) == 128);
static_assert(alignof(FramePayload) == 8);

MONAD_NAMESPACE_END
