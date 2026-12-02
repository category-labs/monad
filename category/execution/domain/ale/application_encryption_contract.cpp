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
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/core/keccak.hpp>
#include <category/core/result.hpp>
#include <category/execution/domain/ale/application_encryption_context.hpp>
#include <category/execution/domain/ale/application_encryption_contract.hpp>
#include <category/execution/domain/ale/application_encryption_error.hpp>
#include <category/execution/domain/hpke.hpp>
#include <category/execution/ethereum/core/contract/abi_decode.hpp>
#include <category/execution/ethereum/core/contract/abi_decode_error.hpp>
#include <category/execution/ethereum/core/contract/abi_encode.hpp>
#include <category/execution/ethereum/core/contract/abi_signatures.hpp>
#include <category/execution/ethereum/core/contract/big_endian.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/traits.hpp>

#include <boost/outcome/try.hpp>

#include <algorithm>
#include <cstdint>
#include <string_view>
#include <utility>

MONAD_ANONYMOUS_NAMESPACE_BEGIN

constexpr std::string_view SEALED_BLOB_AD_LABEL = "monad-sealed-blob-v1";
constexpr std::string_view SEALED_BLOB_RANDOMNESS_LABEL =
    "monad-precompile-randomness-v1";
constexpr std::string_view SEALED_MESSAGE_AD_LABEL =
    "monad-cross-domain-encryption-v1";
constexpr std::string_view SEALED_MESSAGE_RANDOMNESS_LABEL =
    "monad-cross-domain-randomness-v1";
constexpr std::string_view SALT_PRF_LABEL = "monad-precompile-salt-v1";

struct PrecompileSelector
{
    static constexpr uint32_t SEAL_MESSAGE =
        abi_encode_selector("sealMessage(uint64,uint256,bytes)");
    static constexpr uint32_t SEAL_BLOB =
        abi_encode_selector("seal(bytes,uint64,address,bytes)");
    static constexpr uint32_t UNSEAL_BLOB =
        abi_encode_selector("unseal(bytes,bytes)");
    static constexpr uint32_t SALT = abi_encode_selector("salt()");
};

static_assert(PrecompileSelector::SEAL_MESSAGE == 0x5760b04f);
static_assert(PrecompileSelector::SEAL_BLOB == 0x607c42c9);
static_assert(PrecompileSelector::UNSEAL_BLOB == 0x8f5b97f5);
static_assert(PrecompileSelector::SALT == 0xbfa0b133);

// TODO: Benchmark and agree the final gas schedule.
// Sealing includes a cold spoke account lookup and one cold storage read.
constexpr uint64_t SEAL_MESSAGE_OP_COST = 8'000 + 10'100 + 8'100;
constexpr uint64_t SEAL_BLOB_OP_COST = 8'000 + 10'100 + 8'100;
constexpr uint64_t UNSEAL_BLOB_OP_COST = 4'500;
// Provisional fixed cost for Salt's 320-byte HMAC input; no storage lookup.
constexpr uint64_t SALT_OP_COST = 500;
constexpr uint64_t SEAL_WORD_COST = 16;
constexpr uint64_t UNSEAL_WORD_COST = 6;
constexpr uint64_t FALLBACK_COST = 100;

uint64_t input_gas_cost(
    byte_string_view const input, uint64_t const op_cost,
    uint64_t const word_cost)
{
    auto const words = input.size() / 32 + (input.size() % 32 != 0);
    return op_cost + word_cost * words;
}

uint64_t seal_message_gas_cost(byte_string_view const input)
{
    return input_gas_cost(input, SEAL_MESSAGE_OP_COST, SEAL_WORD_COST);
}

uint64_t seal_blob_gas_cost(byte_string_view const input)
{
    return input_gas_cost(input, SEAL_BLOB_OP_COST, SEAL_WORD_COST);
}

uint64_t unseal_blob_gas_cost(byte_string_view const input)
{
    return input_gas_cost(input, UNSEAL_BLOB_OP_COST, UNSEAL_WORD_COST);
}

Result<byte_string> unseal_blob(
    ApplicationEncryptionContext const &context, Address const &to,
    byte_string_view input)
{
    auto const input_size = input.size();
    BOOST_OUTCOME_TRY(auto const blob_offset, abi_decode_fixed<u256_be>(input));
    BOOST_OUTCOME_TRY(
        auto const app_ctx_offset, abi_decode_fixed<u256_be>(input));

    // Require offsets to match the tails consumed in argument order.
    if (blob_offset.native() != input_size - input.size()) {
        return AbiDecodeError::InvalidEncoding;
    }
    BOOST_OUTCOME_TRY(
        byte_string_view const sealed_blob,
        abi_decode_dynamic_bytes_tail(input));
    if (app_ctx_offset.native() != input_size - input.size()) {
        return AbiDecodeError::InvalidEncoding;
    }
    BOOST_OUTCOME_TRY(
        byte_string_view const app_ctx, abi_decode_dynamic_bytes_tail(input));
    if (!input.empty()) {
        return AbiDecodeError::InputTooLong;
    }

    return context.key.open(
        sealed_blob, sealed_blob_ad(context.domain_chain_id, to, app_ctx));
}

MONAD_ANONYMOUS_NAMESPACE_END

MONAD_NAMESPACE_BEGIN

byte_string sealed_blob_ad(
    uint64_t const dest_domain, Address const &to,
    byte_string_view const app_ctx)
{
    AbiEncoder encoder;
    encoder.add_string(SEALED_BLOB_AD_LABEL);
    encoder.add_uint(u64_be{dest_domain});
    encoder.add_address(to);
    encoder.add_bytes(app_ctx);
    return encoder.encode_final();
}

byte_string sealed_blob_randomness_input(
    Address const &tx_origin, uint64_t const tx_nonce,
    uint64_t const call_sequence, Address const &caller,
    bytes32_t const &destination_key, byte_string_view const ad,
    byte_string_view const blob, bytes32_t const &mode_seed)
{
    AbiEncoder encoder;
    encoder.add_string(SEALED_BLOB_RANDOMNESS_LABEL);
    encoder.add_address(tx_origin);
    encoder.add_uint(u64_be{tx_nonce});
    encoder.add_uint(u64_be{call_sequence});
    encoder.add_address(caller);
    encoder.add_bytes({destination_key.bytes, sizeof(destination_key.bytes)});
    encoder.add_bytes(ad);
    encoder.add_bytes(blob);
    encoder.add_bytes(mode_seed);
    return encoder.encode_final();
}

byte_string sealed_message_ad(
    uint64_t const source_domain, uint64_t const destination_domain,
    uint256_t const &sequence_number)
{
    AbiEncoder encoder;
    encoder.add_string(SEALED_MESSAGE_AD_LABEL);
    encoder.add_uint(u64_be{source_domain});
    encoder.add_uint(u64_be{destination_domain});
    encoder.add_uint(u256_be{sequence_number});
    return encoder.encode_final();
}

byte_string sealed_message_randomness_input(
    uint256_t const &sequence_number, Address const &from,
    Address const &tx_origin, uint64_t const tx_nonce,
    uint64_t const call_sequence, bytes32_t const &destination_key,
    byte_string_view const ad, byte_string_view const plaintext,
    bytes32_t const &mode_seed)
{
    AbiEncoder encoder;
    encoder.add_string(SEALED_MESSAGE_RANDOMNESS_LABEL);
    encoder.add_uint(u256_be{sequence_number});
    encoder.add_address(from);
    encoder.add_address(tx_origin);
    encoder.add_uint(u64_be{tx_nonce});
    encoder.add_uint(u64_be{call_sequence});
    encoder.add_bytes({destination_key.bytes, sizeof(destination_key.bytes)});
    encoder.add_bytes(ad);
    encoder.add_bytes(plaintext);
    encoder.add_bytes(mode_seed);
    return encoder.encode_final();
}

byte_string salt_prf_input(
    uint64_t const source_domain, Address const &tx_origin,
    uint64_t const tx_nonce, uint64_t const call_sequence,
    bytes32_t const &mode_seed)
{
    AbiEncoder encoder;
    encoder.add_string(SALT_PRF_LABEL);
    encoder.add_uint(u64_be{source_domain});
    encoder.add_address(tx_origin);
    encoder.add_uint(u64_be{tx_nonce});
    encoder.add_uint(u64_be{call_sequence});
    encoder.add_bytes(mode_seed);
    return encoder.encode_final();
}

Result<bytes32_t> read_destination_key(
    State &state, Address const &spoke, uint256_t const &mapping_slot,
    uint64_t destination_domain)
{
    if (!state.account_exists(spoke)) {
        return ApplicationEncryptionError::SpokeNotFound;
    }

    AbiEncoder encoder;
    encoder.add_uint(u64_be{destination_domain});
    encoder.add_uint(u256_be{mapping_slot});
    auto const storage_key = to_bytes(keccak256(encoder.encode_final()));
    auto const public_key = state.get_storage(spoke, storage_key);

    if (public_key == bytes32_t{}) {
        return ApplicationEncryptionError::DestinationKeyNotFound;
    }

    return public_key;
}

ApplicationEncryptionContract::ApplicationEncryptionContract(
    State &state, CallTracerBase &tracer,
    ApplicationEncryptionContext const &encryption_context,
    Address const &tx_origin, uint64_t const tx_nonce,
    uint64_t const call_sequence, bytes32_t const &mode_seed,
    bool const log_native_transfers)
    : state_{state}
    , call_tracer_{tracer}
    , log_native_transfers_{log_native_transfers}
    , encryption_context_{encryption_context}
    , tx_origin_{tx_origin}
    , tx_nonce_{tx_nonce}
    , call_sequence_{call_sequence}
    , mode_seed_{mode_seed}
{
}

template <Traits traits>
std::pair<ApplicationEncryptionContract::PrecompileFunc, uint64_t>
ApplicationEncryptionContract::precompile_dispatch(byte_string_view &input)
{
    if (input.size() < 4) {
        return {
            &ApplicationEncryptionContract::precompile_fallback, FALLBACK_COST};
    }

    auto const selector = load_be_unsafe<uint32_t>(input.data());
    input.remove_prefix(4);

    switch (selector) {
    // The handler receives input with the four-byte selector removed.
    case PrecompileSelector::SEAL_MESSAGE:
        return {
            &ApplicationEncryptionContract::precompile_seal_message,
            seal_message_gas_cost(input)};
    case PrecompileSelector::SEAL_BLOB:
        return {
            &ApplicationEncryptionContract::precompile_seal,
            seal_blob_gas_cost(input)};
    case PrecompileSelector::UNSEAL_BLOB:
        return {
            &ApplicationEncryptionContract::precompile_unseal,
            unseal_blob_gas_cost(input)};
    case PrecompileSelector::SALT:
        return {&ApplicationEncryptionContract::precompile_salt, SALT_OP_COST};
    default:
        return {
            &ApplicationEncryptionContract::precompile_fallback, FALLBACK_COST};
    }
}

EXPLICIT_MONAD_TRAITS(ApplicationEncryptionContract::precompile_dispatch);

Result<byte_string> ApplicationEncryptionContract::precompile_seal_message(
    byte_string_view input, Address const &msg_sender,
    uint256_be_t const &msg_value)
{
    if (std::ranges::any_of(
            msg_value.bytes, [](uint8_t const byte) { return byte != 0; })) {
        return ApplicationEncryptionError::ValueNonZero;
    }

    if (msg_sender != encryption_context_.spoke) {
        return ApplicationEncryptionError::UnauthorizedCaller;
    }

    BOOST_OUTCOME_TRY(
        auto const destination_domain, abi_decode_fixed<u64_be>(input));
    BOOST_OUTCOME_TRY(
        auto const sequence_number, abi_decode_fixed<u256_be>(input));

    BOOST_OUTCOME_TRY(
        auto const plaintext_offset, abi_decode_fixed<u256_be>(input));
    if (plaintext_offset.native() != uint256_t{3 * sizeof(u256_be)}) {
        return AbiDecodeError::InvalidEncoding;
    }
    BOOST_OUTCOME_TRY(
        byte_string_view const plaintext, abi_decode_dynamic_bytes_tail(input));
    if (!input.empty()) {
        return AbiDecodeError::InputTooLong;
    }

    // The spoke encodes its own msg.sender as the first plaintext word.
    byte_string_view plaintext_fields = plaintext;
    BOOST_OUTCOME_TRY(
        auto const from, abi_decode_fixed<Address>(plaintext_fields));

    BOOST_OUTCOME_TRY(
        auto const destination_key,
        read_destination_key(
            state_,
            encryption_context_.spoke,
            SPOKE_VIEWING_KEYS_SLOT,
            destination_domain.native()));

    auto const sequence = sequence_number.native();
    auto const ad = sealed_message_ad(
        encryption_context_.domain_chain_id,
        destination_domain.native(),
        sequence);
    auto const randomness_input = sealed_message_randomness_input(
        sequence,
        from,
        tx_origin_,
        tx_nonce_,
        call_sequence_,
        destination_key,
        ad,
        plaintext,
        mode_seed_);

    auto const ciphertext = encryption_context_.key.seal(
        plaintext, destination_key, ad, randomness_input);
    if (ciphertext.has_error()) {
        return ApplicationEncryptionError::SealFailed;
    }
    AbiEncoder encoder;
    encoder.add_bytes(ciphertext.value());
    return encoder.encode_final();
}

Result<byte_string> ApplicationEncryptionContract::precompile_seal(
    byte_string_view input, Address const &msg_sender,
    uint256_be_t const &msg_value)
{
    if (std::ranges::any_of(
            msg_value.bytes, [](uint8_t const byte) { return byte != 0; })) {
        return ApplicationEncryptionError::ValueNonZero;
    }

    auto const input_size = input.size();
    BOOST_OUTCOME_TRY(auto const blob_offset, abi_decode_fixed<u256_be>(input));

    BOOST_OUTCOME_TRY(auto const dest_domain, abi_decode_fixed<u64_be>(input));
    BOOST_OUTCOME_TRY(auto const to_addr, abi_decode_fixed<Address>(input));

    BOOST_OUTCOME_TRY(
        auto const app_ctx_offset, abi_decode_fixed<u256_be>(input));

    // Require offsets to match the tails consumed in argument order.
    if (blob_offset.native() != input_size - input.size()) {
        return AbiDecodeError::InvalidEncoding;
    }
    BOOST_OUTCOME_TRY(
        byte_string_view const blob, abi_decode_dynamic_bytes_tail(input));
    if (app_ctx_offset.native() != input_size - input.size()) {
        return AbiDecodeError::InvalidEncoding;
    }
    BOOST_OUTCOME_TRY(
        byte_string_view const app_ctx, abi_decode_dynamic_bytes_tail(input));

    if (!input.empty()) {
        return AbiDecodeError::InputTooLong;
    }

    // Associated data binds the sealed blob to an intended recipient
    // context.
    auto const ad = sealed_blob_ad(dest_domain.native(), to_addr, app_ctx);

    BOOST_OUTCOME_TRY(
        auto const destination_key,
        read_destination_key(
            state_,
            encryption_context_.spoke,
            SPOKE_VIEWING_KEYS_SLOT,
            dest_domain.native()));
    auto const randomness_input = sealed_blob_randomness_input(
        tx_origin_,
        tx_nonce_,
        call_sequence_,
        msg_sender,
        destination_key,
        ad,
        blob,
        mode_seed_);

    auto const ciphertext = encryption_context_.key.seal(
        blob, destination_key, ad, randomness_input);
    if (ciphertext.has_error()) {
        return ApplicationEncryptionError::SealFailed;
    }
    AbiEncoder encoder;
    encoder.add_bytes(ciphertext.value());
    return encoder.encode_final();
}

Result<byte_string> ApplicationEncryptionContract::precompile_unseal(
    byte_string_view const input, Address const &msg_sender,
    uint256_be_t const &msg_value)
{
    if (std::ranges::any_of(
            msg_value.bytes, [](uint8_t const byte) { return byte != 0; })) {
        return ApplicationEncryptionError::UnsealFailed;
    }

    auto const blob = unseal_blob(encryption_context_, msg_sender, input);
    if (blob.has_error()) {
        return ApplicationEncryptionError::UnsealFailed;
    }
    AbiEncoder encoder;
    encoder.add_bytes(blob.value());
    return encoder.encode_final();
}

Result<byte_string> ApplicationEncryptionContract::precompile_salt(
    byte_string_view const input, Address const &msg_sender,
    uint256_be_t const &msg_value)
{
    if (std::ranges::any_of(
            msg_value.bytes, [](uint8_t const byte) { return byte != 0; })) {
        return ApplicationEncryptionError::ValueNonZero;
    }
    if (msg_sender != encryption_context_.spoke) {
        return ApplicationEncryptionError::UnauthorizedCaller;
    }

    if (!input.empty()) {
        return AbiDecodeError::InputTooLong;
    }

    bytes32_t salt{};
    auto const result = encryption_context_.key.salt_prf(
        salt_prf_input(
            encryption_context_.domain_chain_id,
            tx_origin_,
            tx_nonce_,
            call_sequence_,
            mode_seed_),
        salt);
    if (result.has_error()) {
        return ApplicationEncryptionError::SaltFailed;
    }
    // A bytes32 result occupies one ABI word, without an offset or length.
    return byte_string{salt.bytes, sizeof(salt.bytes)};
}

Result<byte_string> ApplicationEncryptionContract::precompile_fallback(
    byte_string_view, Address const &, uint256_be_t const &)
{
    return ApplicationEncryptionError::MethodNotSupported;
}

MONAD_NAMESPACE_END
