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

// Guest shadow of category/execution/ethereum/state3/backend_operations.hpp,
// for the guest state backend in this directory.

#include <category/core/address.hpp>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/vm/code.hpp>
#include <category/vm/evm/traits.hpp>

MONAD_NAMESPACE_BEGIN

// The receipt takes over the transaction's logs instead of copying them; only
// the bloom filter is computed here.
inline void add_logs_to_receipt(State &state, Receipt &receipt)
{
    receipt.logs = state.take_logs();
    for (auto const &log : receipt.logs) {
        populate_bloom(receipt.bloom, log);
    }
}

// The account's code hash and the code to execute, both borrowed: the code
// comes from the cache in the account's block entry (State::account_code).
struct AccountCode
{
    bytes32_t const &hash;
    vm::SharedVarcode const &code;
};

inline AccountCode account_code(State &state, Address const &address)
{
    auto const [hash, code] = state.account_code(address);
    // A missing account runs the empty code of its NULL_HASH.
    return {hash, code ? *code : state.read_code_ref(hash)};
}

// Debit a message's value from its sender and credit it to its recipient.
template <Traits traits>
inline void transfer_value(
    State &state, Address const &from, Address const &to,
    uint256_t const &value)
{
    if constexpr (!is_monad_trait_v<traits>) {
        // The sender has code or a nonce. Only a recipient without code can
        // need creation or a touch for EIP-161 cleanup.
        if (value == 0) {
            if (!state.has_code(to)) {
                state.add_to_balance(to, value);
            }
            return;
        }
    }
    state.subtract_from_balance(from, value);
    state.add_to_balance(to, value);
}

MONAD_NAMESPACE_END
