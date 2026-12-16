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

#include <category/execution/domain/system_transaction.hpp>

#include <category/core/address.hpp>
#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/int.hpp>
#include <category/core/keccak.hpp>
#include <category/core/runtime/uint256.hpp>
#include <category/execution/domain/config.hpp>
#include <category/execution/ethereum/core/contract/abi_encode.hpp>
#include <category/execution/ethereum/core/contract/abi_signatures.hpp>
#include <category/execution/ethereum/core/rlp/transaction_rlp.hpp>
#include <category/execution/ethereum/core/signature.hpp>
#include <category/execution/ethereum/core/transaction.hpp>

#include <secp256k1.h>
#include <secp256k1_recovery.h>

#include <cstdint>
#include <memory>

MONAD_DOMAIN_ANONYMOUS_NAMESPACE_BEGIN

constexpr uint32_t RELAY_L1_MESSAGE_SELECTOR = abi_encode_selector(
    "relayL1Message((uint64,uint64,address,address,bytes,uint256))");
static_assert(RELAY_L1_MESSAGE_SELECTOR == 0x085c18b5);

// Private key of SYSTEM_SENDER. It is public by design: monad-bft signs L1
// system transactions with the same key.
constexpr bytes32_t SYSTEM_SENDER_KEY =
    0xb0358e6d701a955d9926676f227e40172763296b317ff554e49cdf2c2c35f8a7_bytes32;

Secp256k1Signature sign_as_system_sender(Transaction const &tx)
{
    thread_local std::unique_ptr<
        secp256k1_context,
        decltype(&secp256k1_context_destroy)> const
        context(
            secp256k1_context_create(SECP256K1_CONTEXT_SIGN),
            &secp256k1_context_destroy);
    auto const hash = keccak256(rlp::encode_transaction_for_signing(tx));
    secp256k1_ecdsa_recoverable_signature signature;
    MONAD_ASSERT(
        secp256k1_ecdsa_sign_recoverable(
            context.get(),
            &signature,
            hash.bytes,
            SYSTEM_SENDER_KEY.bytes,
            secp256k1_nonce_function_rfc6979,
            nullptr) == 1);
    uint8_t compact[64];
    int recovery_id = 0;
    secp256k1_ecdsa_recoverable_signature_serialize_compact(
        context.get(), compact, &recovery_id, &signature);
    return Secp256k1Signature{
        .r = load_be_unsafe<uint256_t>(compact),
        .s = load_be_unsafe<uint256_t>(compact + 32),
        .y_parity = static_cast<uint8_t>(recovery_id)};
}

MONAD_DOMAIN_ANONYMOUS_NAMESPACE_END

MONAD_DOMAIN_NAMESPACE_BEGIN

byte_string encode_relay_l1_message(
    uint64_t const source_chain_id, uint64_t const destination_chain_id,
    Address const &from, Address const &to, byte_string_view const data,
    uint64_t const message_nonce)
{
    byte_string calldata{
        static_cast<uint8_t>(RELAY_L1_MESSAGE_SELECTOR >> 24),
        static_cast<uint8_t>(RELAY_L1_MESSAGE_SELECTOR >> 16),
        static_cast<uint8_t>(RELAY_L1_MESSAGE_SELECTOR >> 8),
        static_cast<uint8_t>(RELAY_L1_MESSAGE_SELECTOR)};
    AbiEncoder message;
    message.add_uint(u64_be{source_chain_id});
    message.add_uint(u64_be{destination_chain_id});
    message.add_address(from);
    message.add_address(to);
    message.add_bytes(data);
    message.add_uint(u256_be{uint256_t{message_nonce}});
    // The message is a dynamic tuple, so the head holds its offset.
    calldata += abi_encode_uint(u256_be{uint256_t{sizeof(bytes32_t)}});
    calldata += message.encode_final();
    return calldata;
}

Transaction make_domain_system_transaction(
    uint64_t const domain_chain_id, Address const &spoke,
    uint256_t const &base_fee_per_gas, uint64_t const gas_limit,
    uint64_t const source_chain_id, Address const &from, Address const &to,
    byte_string_view const data, uint64_t const message_nonce)
{
    Transaction tx{
        .sc = {.chain_id = uint256_t{domain_chain_id}},
        .nonce = message_nonce,
        .max_fee_per_gas = base_fee_per_gas,
        .gas_limit = gas_limit,
        .value = 0,
        .to = spoke,
        .type = TransactionType::legacy,
        .data = encode_relay_l1_message(
            source_chain_id, domain_chain_id, from, to, data, message_nonce)};
    tx.sc.signature = sign_as_system_sender(tx);
    return tx;
}

MONAD_DOMAIN_NAMESPACE_END
