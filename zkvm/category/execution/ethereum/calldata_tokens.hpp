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

#include <cstddef>
#include <cstdint>
#include <cstring>

// Guest shadow of category/execution/ethereum/calldata_tokens.hpp.
MONAD_NAMESPACE_BEGIN

namespace detail
{
    inline CalldataTokens
    count_calldata_tokens(byte_string_view const data) noexcept
    {
        // Count aligned words between byte-wise head and tail scans, summing
        // nonzero bits first and converting them to a byte count once.
        auto const *cursor = data.data();
        size_t remaining_bytes = data.size();
        uint64_t zeros = 0;
        while (remaining_bytes != 0 &&
               (reinterpret_cast<uintptr_t>(cursor) & 7) != 0) {
            zeros += (*cursor == 0x00);
            ++cursor;
            --remaining_bytes;
        }
        size_t const word_count = remaining_bytes >> 3;
        uint64_t nonzero_bits = 0;
        for (; remaining_bytes >= 8; cursor += 8, remaining_bytes -= 8) {
            uint64_t word;
            std::memcpy(
                &word, __builtin_assume_aligned(cursor, 8), sizeof(word));
            // orc.b sets each nonzero byte of the word to 0xff.
            nonzero_bits += static_cast<uint64_t>(
                __builtin_popcountll(__builtin_riscv_orc_b_64(word)));
        }
        zeros += (word_count * 8u) - (nonzero_bits >> 3);
        for (; remaining_bytes != 0; ++cursor, --remaining_bytes) {
            zeros += (*cursor == 0x00);
        }
        auto const nonzeros = data.size() - zeros;
        return CalldataTokens{zeros, nonzeros};
    }

    inline CalldataTokens count_calldata_tokens(Transaction const &tx) noexcept
    {
        return count_calldata_tokens(byte_string_view{tx.data});
    }
}

MONAD_NAMESPACE_END
