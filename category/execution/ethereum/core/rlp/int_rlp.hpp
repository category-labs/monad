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

#include <category/core/byte_string.hpp>
#include <category/core/int.hpp>
#include <category/core/likely.h>
#include <category/core/result.hpp>
#include <category/core/rlp/config.hpp>
#include <category/core/rlp/decode_error.hpp>
#include <category/core/rlp/encode.hpp>
#include <category/execution/ethereum/rlp/decode.hpp>
#include <category/execution/ethereum/rlp/encode2.hpp>

#include <boost/outcome/try.hpp>

#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <span>

MONAD_RLP_NAMESPACE_BEGIN

inline byte_string encode_unsigned(unsigned_integral auto const &n)
{
    return encode_string2(to_big_compact(n));
}

// Encode into the start of dest and return the unused tail. At most
// 1 + sizeof(n) bytes are written; no temporary byte_string is constructed.
inline std::span<unsigned char>
encode_unsigned(std::span<unsigned char> dest, unsigned_integral auto const &n)
{
    auto const big_endian = bswap(n);
    return encode_string(
        dest, zeroless_view({as_bytes(big_endian), sizeof(big_endian)}));
}

// Count leading zero bytes directly instead of scanning them.
inline std::span<unsigned char>
encode_unsigned(std::span<unsigned char> dest, uint64_t const value)
{
    uint64_t const big_endian = bswap(value);
    unsigned const zero_bytes =
        static_cast<unsigned>(std::countl_zero(value)) >> 3;
    return encode_string(
        dest, {as_bytes(big_endian) + zero_bytes, 8u - zero_bytes});
}

// Append the integer directly, without allocating a temporary RLP string.
inline void append_unsigned(byte_string &out, uint256_t const &value)
{
    size_t significant_words = uint256_t::num_words;
    while (significant_words != 0 && value[significant_words - 1] == 0) {
        --significant_words;
    }
    if (significant_words == 0) {
        out.push_back(static_cast<unsigned char>(
            0x80)); // RLP of zero is the empty string
        return;
    }
    // Count significant bytes in the highest nonzero word.
    unsigned const top_word_bytes =
        8u - static_cast<unsigned>(
                 std::countl_zero(value[significant_words - 1]) >> 3);
    // Include all lower words.
    size_t const byte_count = (significant_words - 1) * 8 + top_word_bytes;
    alignas(8) unsigned char big_endian[uint256_t::num_bytes];
    for (size_t i = 0; i < significant_words; ++i) {
        uint64_t const big_endian_word = bswap(value[i]);
        std::memcpy(
            big_endian + (significant_words - 1 - i) * 8,
            &big_endian_word,
            sizeof(big_endian_word));
    }
    unsigned char const *const significant_bytes =
        big_endian + (significant_words * 8 - byte_count);
    // Values fit in 32 bytes: use either the single-byte form or a short
    // string with a one-byte prefix.
    if (byte_count == 1 && significant_bytes[0] <= 0x7f) {
        out.push_back(significant_bytes[0]);
        return;
    }
    out.push_back(static_cast<unsigned char>(0x80 + byte_count));
    out.append(significant_bytes, byte_count);
}

template <unsigned_integral T>
inline Result<T> decode_unsigned(byte_string_view &enc)
{
    BOOST_OUTCOME_TRY(auto const payload, parse_string_metadata(enc));
    return decode_raw_num<T>(payload);
}

inline Result<bool> decode_bool(byte_string_view &enc)
{
    BOOST_OUTCOME_TRY(auto const i, decode_unsigned<uint64_t>(enc));

    if (MONAD_UNLIKELY(i > 1)) {
        return DecodeError::Overflow;
    }

    return i;
}

MONAD_RLP_NAMESPACE_END
