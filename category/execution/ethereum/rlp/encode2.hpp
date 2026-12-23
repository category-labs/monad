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

#pragma once

#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/int.hpp>
#include <category/core/rlp/config.hpp>
#include <category/core/rlp/encode.hpp>

#include <algorithm>
#include <concepts>
#include <cstddef>

MONAD_RLP_NAMESPACE_BEGIN

inline byte_string const EMPTY_STRING = {0x80};

inline byte_string_view zeroless_view(byte_string_view const string_view)
{
    auto const *b = string_view.begin();
    auto const *e = string_view.end();
    while (b < e && *b == 0) {
        ++b;
    }
    return {b, e};
}

inline byte_string to_big_compact(unsigned_integral auto n)
{
    n = bswap(n);
    return byte_string(
        zeroless_view({reinterpret_cast<unsigned char *>(&n), sizeof(n)}));
}

// Size the result up front and write it through the span encoders of
// category/core/rlp/encode.hpp, so each encoding allocates once.
inline byte_string encode_string2(byte_string_view const string_view)
{
    byte_string result;
    result.resize_and_overwrite(
        string_length(string_view),
        [string_view](unsigned char *const buffer, size_t const size) {
            auto const rest = encode_string({buffer, size}, string_view);
            MONAD_ASSERT(rest.empty());
            return size;
        });
    return result;
}

template <std::convertible_to<byte_string>... Args>
byte_string encode_list2(Args const &...args)
{
    size_t const payload = (args.size() + ... + size_t{0});
    byte_string result;
    result.resize_and_overwrite(
        list_length(payload),
        [&](unsigned char *const buffer, size_t const size) {
            unsigned char *out =
                encode_list_prefix({buffer, size}, payload).data();
            ((out = std::copy_n(args.data(), args.size(), out)), ...);
            MONAD_ASSERT(out == buffer + size);
            return size;
        });
    return result;
}

MONAD_RLP_NAMESPACE_END
