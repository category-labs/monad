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

#include <cstdint>

// The guest's shadow of this header,
// zkvm/category/execution/ethereum/core/bloom_chunks.hpp, keeps recent
// results in tables.
MONAD_NAMESPACE_BEGIN

// The first eight bytes of keccak256(x), big-endian: bits 48.., 32.. and 16..
// hold the three 11-bit bloom indices of YP Eqn 29.
inline uint64_t bloom_chunks(Address const &a)
{
    return load_be_unsafe<uint64_t>(keccak256(a.bytes).bytes);
}

inline uint64_t bloom_chunks(bytes32_t const &t)
{
    return load_be_unsafe<uint64_t>(keccak256(t.bytes).bytes);
}

MONAD_NAMESPACE_END
