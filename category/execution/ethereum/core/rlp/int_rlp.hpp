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

#include <algorithm>
#include <cstddef>
#include <cstdint>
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

inline std::span<unsigned char>
encode_unsigned(std::span<unsigned char> dest, uint64_t const value)
{
    unsigned char buffer[sizeof(uint64_t)];
    return encode_string(dest, big_compact_view(value, buffer));
}

// Append the integer directly, without allocating a temporary RLP string.
inline void append_unsigned(byte_string &out, uint256_t const &value)
{
    unsigned char buffer[sizeof(uint256_t)];
    byte_string_view const bytes = big_compact_view(value, buffer);
    size_t const at = out.size();
    out.resize_and_overwrite(
        at + string_length(bytes),
        [at, bytes](unsigned char *const data, size_t const size) {
            unsigned char *cursor = data + at;
            // An integer needs at most one prefix byte. Writing it here costs
            // less in the guest than calling encode_string.
            if (size - at != bytes.size()) {
                *cursor++ = static_cast<unsigned char>(0x80 + bytes.size());
            }
            std::copy_n(bytes.data(), bytes.size(), cursor);
            return size;
        });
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
