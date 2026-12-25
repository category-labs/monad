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

#include <category/core/int.hpp>
#include <category/core/keccak.hpp>
#include <category/core/runtime/uint256.hpp>

#include <cstddef>
#include <cstdint>

// The hash behind EVM SHA3. The guest's shadow of this header,
// zkvm/category/vm/runtime/keccak/intrinsics.hpp, reuses the results of
// 64-byte inputs.

namespace monad::vm::runtime
{
    // EVM SHA3 of [data, data + size) as a stack word. Callers expand memory
    // and charge gas first.
    [[gnu::always_inline]] inline uint256_t
    sha3_word(uint8_t const *const data, size_t const size)
    {
        auto const hash = keccak256({data, size});
        return load_be<uint256_t>(hash);
    }
}
