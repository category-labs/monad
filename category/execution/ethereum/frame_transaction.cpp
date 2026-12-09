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
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/core/keccak.hpp>
#include <category/core/likely.h>
#include <category/core/result.hpp>
#include <category/execution/ethereum/core/ecrecover/impl.hpp>
#include <category/execution/ethereum/core/frame.hpp>
#include <category/execution/ethereum/core/rlp/int_rlp.hpp>
#include <category/execution/ethereum/core/rlp/transaction_rlp.hpp>
#include <category/execution/ethereum/core/signature.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/frame_transaction.hpp>
#include <category/execution/ethereum/precompiles.hpp>
#include <category/execution/ethereum/rlp/encode2.hpp>
#include <category/execution/ethereum/validate_transaction_error.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/traits.hpp>

#include <boost/outcome/try.hpp>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <optional>
#include <span>
#include <utility>

MONAD_ANONYMOUS_NAMESPACE_BEGIN

using namespace monad::literals;

constexpr size_t EXPIRY_DATA_LENGTH = 8;

constexpr uint256_t P256_ORDER =
    0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551_u256;

// The signature is the recovery id, then r, then s.
std::optional<Address>
recover_secp256k1(byte_string_view const signature, bytes32_t const &message)
{
    if (signature.size() != 65) {
        return std::nullopt;
    }
    Secp256k1Signature const sig{
        .r = load_be_unsafe<uint256_t>(signature.data() + 1),
        .s = load_be_unsafe<uint256_t>(signature.data() + 33),
        .y_parity = signature[0]};
    if (!sig.is_valid()) {
        return std::nullopt;
    }
    Address signer;
    if (!recover_address(
            signer.bytes,
            message.bytes,
            std::span<uint8_t const, 64>{signature.data() + 1, 64},
            sig.y_parity)) {
        return std::nullopt;
    }
    return signer;
}

// The signature is r, then s, then the coordinates of the public key.
std::optional<Address>
recover_p256(byte_string_view const signature, bytes32_t const &message)
{
    if (signature.size() != 128) {
        return std::nullopt;
    }
    // The precompile accepts either s of a signature.
    if (load_be_unsafe<uint256_t>(signature.data() + 32) > P256_ORDER / 2) {
        return std::nullopt;
    }
    uint8_t input[160];
    std::memcpy(input, message.bytes, 32);
    std::memcpy(input + 32, signature.data(), 128);
    auto const result = p256_verify_execute(to_byte_string_view(input));
    bool const verified = result.output_size == 32;
    std::free(result.obuf);
    if (!verified) {
        return std::nullopt;
    }
    auto const key_hash = keccak256(signature.substr(64));
    Address signer;
    std::memcpy(signer.bytes, key_hash.bytes + 12, sizeof(Address));
    return signer;
}

struct SignatureScheme
{
    FrameSignatureScheme tag;
    uint64_t gas;
    // The address `signature` authenticates over `message`, if it is valid.
    // Null for a scheme the protocol does not verify.
    std::optional<Address> (*recover)(
        byte_string_view signature, bytes32_t const &message);
};

struct FrameGasCosts
{
    uint64_t intrinsic;
    uint64_t per_frame;
    uint64_t value_transfer;
    uint64_t data_token;
    uint64_t data_floor_token;
};

// The gas figures are those EIP-8141 specifies for Ethereum.
template <Traits traits>
constexpr SignatureScheme SIGNATURE_SCHEMES[] = {
    {FrameSignatureScheme::Arbitrary, 100, nullptr},
    {FrameSignatureScheme::Secp256k1, 2'800, recover_secp256k1},
    {FrameSignatureScheme::P256, 6'700, recover_p256},
};

template <Traits traits>
constexpr FrameGasCosts FRAME_GAS_COSTS{
    .intrinsic = 12'000,
    .per_frame = 475,
    .value_transfer = 6'000,
    .data_token = 4,
    .data_floor_token = 10, // EIP-7623
};

template <Traits traits>
SignatureScheme const *find_signature_scheme(FrameSignatureScheme const tag)
{
    for (auto const &scheme : SIGNATURE_SCHEMES<traits>) {
        if (scheme.tag == tag) {
            return &scheme;
        }
    }
    return nullptr;
}

// EIP-7623
uint64_t count_tokens(byte_string_view const data)
{
    auto const zeros =
        static_cast<uint64_t>(std::ranges::count(data, uint8_t{0}));
    return zeros + (data.size() - zeros) * 4;
}

bool has_flags(Frame const &frame, uint8_t const flags)
{
    return (frame.flags & flags) != 0;
}

Result<std::optional<Address>> validate_signature(
    SignatureScheme const &scheme, FrameSignature const &entry,
    Address const &sender, bytes32_t const &signature_hash)
{
    // The zero digest is how a contract sees an entry with no digest.
    if (MONAD_UNLIKELY(
            entry.message.has_value() && *entry.message == bytes32_t{})) {
        return TransactionError::InvalidFrame;
    }
    if (scheme.recover == nullptr) {
        if (MONAD_UNLIKELY(!entry.signer.empty())) {
            return TransactionError::InvalidFrame;
        }
        return std::optional<Address>{};
    }

    Address signer = sender;
    if (!entry.signer.empty()) {
        if (MONAD_UNLIKELY(entry.signer.size() != sizeof(Address))) {
            return TransactionError::InvalidFrame;
        }
        std::memcpy(signer.bytes, entry.signer.data(), sizeof(Address));
    }

    auto const recovered =
        scheme.recover(entry.signature, entry.message.value_or(signature_hash));
    if (MONAD_UNLIKELY(!recovered.has_value())) {
        return TransactionError::InvalidSignature;
    }
    if (MONAD_UNLIKELY(*recovered != signer)) {
        return TransactionError::InvalidFrame;
    }
    return recovered;
}

MONAD_ANONYMOUS_NAMESPACE_END

MONAD_NAMESPACE_BEGIN

template <Traits traits>
Result<FrameTransactionGas> frame_transaction_gas(Transaction const &tx)
{
    auto const &costs = FRAME_GAS_COSTS<traits>;
    auto const &payload = tx.frame;

    byte_string nonce_keys;
    for (auto const &key : payload.nonce_keys) {
        nonce_keys += rlp::encode_unsigned(key);
    }
    uint64_t tokens = count_tokens(rlp::encode_list2(nonce_keys)) +
                      count_tokens(rlp::encode_unsigned(tx.nonce));
    uint64_t base = costs.intrinsic + payload.frames.size() * costs.per_frame;
    uint64_t frame_gas = 0;

    for (auto const &frame : payload.frames) {
        tokens += count_tokens(frame.data);
        if (frame.value > 0 && frame.to.has_value() &&
            *frame.to != payload.sender) {
            base += costs.value_transfer;
        }
        if (MONAD_UNLIKELY(
                __builtin_add_overflow(
                    frame_gas, frame.execution_gas_limit, &frame_gas) ||
                __builtin_add_overflow(
                    frame_gas, frame.state_gas_limit, &frame_gas))) {
            return TransactionError::GasLimitOverflow;
        }
    }

    for (auto const &signature : payload.signatures) {
        auto const *const scheme =
            find_signature_scheme<traits>(signature.scheme);
        if (MONAD_UNLIKELY(scheme == nullptr)) {
            return TransactionError::InvalidFrame;
        }
        base += scheme->gas;
        tokens += count_tokens(signature.signer);
        if (signature.message.has_value()) {
            tokens +=
                count_tokens(to_byte_string_view(signature.message->bytes)) +
                count_tokens(signature.signature);
        }
        else {
            // The signing hash commits only to the length of this signature,
            // so its bytes could be ground for zeros: price them all as
            // non-zero.
            tokens += signature.signature.size() * 4;
        }
    }

    FrameTransactionGas const gas{
        .intrinsic = base + tokens * costs.data_token,
        .floor = base + tokens * costs.data_floor_token,
        .frame_gas = frame_gas};
    uint64_t limit;
    if (MONAD_UNLIKELY(
            __builtin_add_overflow(gas.intrinsic, gas.frame_gas, &limit))) {
        return TransactionError::GasLimitOverflow;
    }
    return gas;
}

EXPLICIT_TRAITS(frame_transaction_gas);

Result<uint256_t> frame_gas_price(
    Transaction const &tx, FrameTransactionGas const &gas,
    uint256_t const &base_fee_per_gas)
{
    MONAD_ASSERT(tx.type == TransactionType::eip8141);
    MONAD_ASSERT(gas.gas_limit() > 0);

    uint256_t const fee_cap_per_gas = tx.frame.max_fee / gas.gas_limit();
    if (MONAD_UNLIKELY(fee_cap_per_gas < base_fee_per_gas)) {
        return TransactionError::MaxFeeLessThanBase;
    }
    return base_fee_per_gas +
           std::min(
               tx.max_priority_fee_per_gas, fee_cap_per_gas - base_fee_per_gas);
}

template <Traits traits>
Result<FrameTransactionValidation>
static_validate_frame_transaction(Transaction const &tx)
{
    MONAD_ASSERT(tx.type == TransactionType::eip8141);
    auto const &payload = tx.frame;

    // EIP-8250
    if (MONAD_UNLIKELY(!payload.nonce_keys.empty())) {
        return TransactionError::NonceKeysNotSupported;
    }

    // EIP-2681
    if (MONAD_UNLIKELY(tx.nonce >= std::numeric_limits<uint64_t>::max())) {
        return TransactionError::NonceExceedsMax;
    }

    if (MONAD_UNLIKELY(!tx.blob_versioned_hashes.empty())) {
        return TransactionError::BlobsNotSupported;
    }

    auto const &frames = payload.frames;
    if (MONAD_UNLIKELY(frames.empty() || frames.size() > MAX_FRAMES_PER_TX)) {
        return TransactionError::InvalidFrame;
    }

    FrameTransactionValidation validation{};
    validation.signature_hash =
        to_bytes(keccak256(rlp::encode_transaction_for_signing(tx)));
    validation.signers.reserve(payload.signatures.size());
    for (auto const &signature : payload.signatures) {
        auto const *const scheme =
            find_signature_scheme<traits>(signature.scheme);
        if (MONAD_UNLIKELY(scheme == nullptr)) {
            return TransactionError::InvalidFrame;
        }
        BOOST_OUTCOME_TRY(
            auto signer,
            validate_signature(
                *scheme, signature, payload.sender, validation.signature_hash));
        validation.signers.push_back(std::move(signer));
    }

    bool has_expiry_frame = false;
    bool has_assert_frame = false;
    for (size_t i = 0; i < frames.size(); ++i) {
        auto const &frame = frames[i];
        bool const batch = has_flags(frame, frame_flags::ATOMIC_BATCH);

        if (MONAD_UNLIKELY(
                frame.mode > FrameMode::Assert ||
                (frame.flags | frame_flags::ALL) != frame_flags::ALL)) {
            return TransactionError::InvalidFrame;
        }
        if (MONAD_UNLIKELY(
                frame.mode != FrameMode::Sender && frame.value != 0)) {
            return TransactionError::InvalidFrame;
        }
        // EIP-7906: assert frames come last, so that what they observe is
        // the outcome of the transaction.
        if (frame.mode == FrameMode::Assert) {
            has_assert_frame = true;
        }
        else if (MONAD_UNLIKELY(has_assert_frame)) {
            return TransactionError::InvalidFrame;
        }
        if (MONAD_UNLIKELY(
                has_flags(frame, frame_flags::APPROVE_EXECUTION) &&
                frame.to.has_value() && *frame.to != payload.sender)) {
            return TransactionError::InvalidFrame;
        }
        if (batch) {
            auto const excluded = [](FrameMode const mode) {
                return mode == FrameMode::Verify || mode == FrameMode::Assert;
            };
            if (MONAD_UNLIKELY(
                    excluded(frame.mode) || i + 1 == frames.size() ||
                    excluded(frames[i + 1].mode))) {
                return TransactionError::InvalidFrame;
            }
        }
        // A frame is in a batch if it or its predecessor has the flag. No
        // frame of a batch approves, so that undoing a batch cannot withdraw
        // an approval.
        bool const in_batch =
            batch ||
            (i > 0 && has_flags(frames[i - 1], frame_flags::ATOMIC_BATCH));
        if (MONAD_UNLIKELY(
                in_batch && has_flags(
                                frame,
                                frame_flags::APPROVE_PAYMENT |
                                    frame_flags::APPROVE_EXECUTION))) {
            return TransactionError::InvalidFrame;
        }
        if (frame.mode == FrameMode::Verify && frame.to == EXPIRY_VERIFIER) {
            if (MONAD_UNLIKELY(
                    has_expiry_frame || frame.flags != 0 ||
                    frame.state_gas_limit != 0 ||
                    frame.data.size() != EXPIRY_DATA_LENGTH)) {
                return TransactionError::InvalidFrame;
            }
            has_expiry_frame = true;
        }
    }

    BOOST_OUTCOME_TRY(validation.gas, frame_transaction_gas<traits>(tx));
    return validation;
}

EXPLICIT_TRAITS(static_validate_frame_transaction);

MONAD_NAMESPACE_END
