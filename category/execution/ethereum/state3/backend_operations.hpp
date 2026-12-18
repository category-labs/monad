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
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/vm/code.hpp>
#include <category/vm/evm/traits.hpp>

MONAD_NAMESPACE_BEGIN

// Execution steps whose best implementation depends on the state backend.
// These are the host backend's; the zkVM guest's state backend shadows this
// header.

// Add the transaction's logs to its receipt and its bloom filter.
inline void add_logs_to_receipt(State &state, Receipt &receipt)
{
    for (auto const &log : state.logs()) {
        receipt.add_log(log);
    }
}

// An account's code hash and the code to execute. Callers bind the result with
// a structured binding.
struct AccountCode
{
    bytes32_t hash;
    vm::SharedVarcode code;
};

inline AccountCode account_code(State &state, Address const &address)
{
    auto const hash = state.get_code_hash(address);
    return {hash, state.read_code(hash)};
}

// Debit a message's value from its sender and credit it to its recipient.
template <Traits traits>
inline void transfer_value(
    State &state, Address const &from, Address const &to,
    uint256_t const &value)
{
    state.subtract_from_balance(from, value);
    state.add_to_balance(to, value);
}

MONAD_NAMESPACE_END
