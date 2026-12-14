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
#include <category/core/byte_string.hpp>
#include <category/core/config.hpp>
#include <category/core/keccak.hpp>
#include <category/crypto/flex_auth.h>
#include <category/execution/ethereum/core/ecrecover.hpp>
#include <category/execution/ethereum/core/rlp/transaction_rlp.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/trace/event_trace.hpp>

#include <cstddef>
#include <cstdint>
#include <cstring>
#include <optional>

MONAD_ANONYMOUS_NAMESPACE_BEGIN

std::optional<Address>
authenticate_flex(Transaction const &tx, byte_string_view const signing)
{
    FlexAuth const &flex = *tx.flex_auth;
    size_t pp_length = 0;
    size_t auth_data_length = 0;
    if (!tx.declared_sender.has_value() ||
        !monad_flex_auth_lengths(
            flex.scheme_id, &pp_length, &auth_data_length) ||
        flex.pp.size() != pp_length ||
        flex.auth_data.size() != auth_data_length) {
        return std::nullopt;
    }
    if (flex_auth_address(flex.scheme_id, flex.pp) != *tx.declared_sender) {
        return std::nullopt;
    }
    auto const digest = keccak256(signing);
    if (monad_flex_auth_verify(
            flex.scheme_id,
            flex.pp.data(),
            flex.pp.size(),
            digest.bytes,
            flex.auth_data.data(),
            flex.auth_data.size()) != MONAD_FLEX_AUTH_VALID) {
        return std::nullopt;
    }
    return tx.declared_sender;
}

MONAD_ANONYMOUS_NAMESPACE_END

MONAD_NAMESPACE_BEGIN

Address flex_auth_address(uint8_t const scheme_id, byte_string_view const pp)
{
    byte_string preimage(1, scheme_id);
    preimage += pp;
    auto const hash = keccak256(preimage);
    Address address;
    std::memcpy(address.bytes, hash.bytes + 12, sizeof(address.bytes));
    return address;
}

std::optional<Address> recover_authority(AuthorizationEntry const &auth_entry)
{
    byte_string const auth_encoding =
        rlp::encode_authorization_entry_for_signing(auth_entry);
    return recover_address(auth_entry.sc.signature, auth_encoding);
}

std::optional<Address> recover_sender(Transaction const &tx)
{
    TRACE_TXN_EVENT(StartSenderRecovery);
    byte_string const tx_encoding = rlp::encode_transaction_for_signing(tx);
    if (tx.has_flex_auth()) {
        return authenticate_flex(tx, tx_encoding);
    }
    auto const sender = recover_address(tx.sc.signature, tx_encoding);
    // A SENDER feature next to the ECDSA signature must name the signer.
    if (tx.has_declared_sender() && sender != tx.declared_sender) {
        return std::nullopt;
    }
    return sender;
}

MONAD_NAMESPACE_END
