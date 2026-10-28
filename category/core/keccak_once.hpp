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
#include <category/crypto/keccak.h>

#include <cstddef>
#include <cstdint>

// The guest's shadow of this header, zkvm/category/core/keccak_once.hpp,
// skips its Keccak-f memo.
MONAD_NAMESPACE_BEGIN

// Keccak-256 of an input unlikely to be hashed again in this block, such as
// a trie leaf or a signing payload.
inline void keccak256_once(
    void const *const in, size_t const len, uint8_t out[KECCAK256_SIZE])
{
    monad_keccak256(in, len, out);
}

MONAD_NAMESPACE_END
