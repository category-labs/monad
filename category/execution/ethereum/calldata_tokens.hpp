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
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/transaction_gas.hpp>

#include <algorithm>
#include <cstdint>
#include <iterator>

// The guest's shadow of this header, zkvm/category/execution/ethereum/
// calldata_tokens.hpp, counts whole words with Zbb's orc.b.
MONAD_NAMESPACE_BEGIN

namespace detail
{
    inline CalldataTokens count_calldata_tokens(Transaction const &tx) noexcept
    {
        auto const zeros = static_cast<uint64_t>(std::count_if(
            std::cbegin(tx.data), std::cend(tx.data), [](unsigned char c) {
                return c == 0x00;
            }));
        auto const nonzeros = tx.data.size() - zeros;
        return CalldataTokens{zeros, nonzeros};
    }
}

MONAD_NAMESPACE_END
