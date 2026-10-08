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
#include <category/core/keccak.hpp>
#include <category/core/likely.h>

#include <cstdint>

// Guest shadow of category/execution/ethereum/core/bloom_chunks.hpp. The
// guest runs on one thread, so recent results live in global direct-mapped
// tables. An entry keeps its whole key: a collision replaces the entry and
// never changes a bloom. Zero chunks mark an empty entry.
MONAD_NAMESPACE_BEGIN

namespace detail
{
    // 64 bytes, so that indexing uses a shift.
    struct BloomMemo
    {
        uint64_t key[4]; // the topic, or the address in the first 20 bytes
        uint64_t chunks;
        uint64_t pad[3];
    };

    constinit inline BloomMemo address_bloom_memo[256]{};
    constinit inline BloomMemo topic_bloom_memo[512]{};
}

// The first eight bytes of keccak256(x), big-endian: bits 48.., 32.. and 16..
// hold the three 11-bit bloom indices of YP Eqn 29.
inline uint64_t bloom_chunks(Address const &a)
{
    uint64_t const a0 = load_le_unsafe<uint64_t>(a.bytes);
    uint64_t const a1 = load_le_unsafe<uint64_t>(a.bytes + 8);
    uint64_t const a2 = load_le_unsafe<uint32_t>(a.bytes + 16);
    detail::BloomMemo &e = detail::address_bloom_memo[(a1 ^ a2) & 255u];
    uint64_t chunks = e.chunks;
    if (MONAD_UNLIKELY(
            e.key[0] != a0 || e.key[1] != a1 || e.key[2] != a2 ||
            chunks == 0)) {
        e.key[0] = a0;
        e.key[1] = a1;
        e.key[2] = a2;
        chunks = load_be_unsafe<uint64_t>(keccak256(a.bytes).bytes);
        e.chunks = chunks;
    }
    return chunks;
}

inline uint64_t bloom_chunks(bytes32_t const &t)
{
    uint64_t const t0 = load_le_unsafe<uint64_t>(t.bytes);
    uint64_t const t1 = load_le_unsafe<uint64_t>(t.bytes + 8);
    uint64_t const t2 = load_le_unsafe<uint64_t>(t.bytes + 16);
    uint64_t const t3 = load_le_unsafe<uint64_t>(t.bytes + 24);
    detail::BloomMemo &e = detail::topic_bloom_memo[(t3 ^ bswap(t3)) & 511u];
    uint64_t chunks = e.chunks;
    if (MONAD_UNLIKELY(
            e.key[3] != t3 || e.key[0] != t0 || e.key[1] != t1 ||
            e.key[2] != t2 || chunks == 0)) {
        e.key[0] = t0;
        e.key[1] = t1;
        e.key[2] = t2;
        e.key[3] = t3;
        chunks = load_be_unsafe<uint64_t>(keccak256(t.bytes).bytes);
        e.chunks = chunks;
    }
    return chunks;
}

MONAD_NAMESPACE_END
