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
#include <bit>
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

// Big-endian bytes of `value` without leading zeros, written into `buffer`.
// Count leading zero bytes directly instead of scanning them.
inline byte_string_view big_compact_view(
    uint64_t const value, unsigned char (&buffer)[sizeof(uint64_t)])
{
    store_be(buffer, value);
    unsigned const zero_bytes =
        static_cast<unsigned>(std::countl_zero(value)) >> 3;
    return {buffer + zero_bytes, sizeof(buffer) - zero_bytes};
}

// Byte-swap only the significant words, then keep the significant bytes.
inline byte_string_view big_compact_view(
    uint256_t const &value, unsigned char (&buffer)[sizeof(uint256_t)])
{
    size_t const size = count_significant_bytes(value);
    if (size == 0) {
        return {}; // RLP of zero is the empty string
    }
    for (size_t i = 0; i < (size + 7) / 8; ++i) {
        store_be(buffer + sizeof(buffer) - 8 * (i + 1), value[i]);
    }
    return {buffer + sizeof(buffer) - size, size};
}

inline byte_string to_big_compact(uint64_t const value)
{
    unsigned char buffer[sizeof(uint64_t)];
    return byte_string{big_compact_view(value, buffer)};
}

inline byte_string to_big_compact(uint256_t const &value)
{
    unsigned char buffer[sizeof(uint256_t)];
    return byte_string{big_compact_view(value, buffer)};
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

template <typename T>
concept encoded_list_payload = requires(T const &payload) {
    { payload.data() } -> std::convertible_to<unsigned char const *>;
    { payload.size() } -> std::convertible_to<size_t>;
};

template <encoded_list_payload... Args>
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
