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

// Execution steps whose best implementation depends on the state backend.
// These are the host backend's; the zkVM guest shadows this header
// (zkvm/guest/shadow/category/execution/ethereum/state3/).

#include <category/core/address.hpp>
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/vm/evm/traits.hpp>

MONAD_NAMESPACE_BEGIN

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
