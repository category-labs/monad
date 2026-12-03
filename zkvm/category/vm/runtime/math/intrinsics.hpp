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

// Guest EVM MUL: ZisK's arith256 precompile rather than the hand-rolled x86
// assembly.

#pragma once

#include <category/core/runtime/uint256.hpp>
#include <category/core/runtime/uint256/intrinsics.hpp>

namespace monad::vm::runtime
{
    inline void
    mul(uint256_t *result_ptr, uint256_t const *a_ptr,
        uint256_t const *b_ptr) noexcept
    {
        // a * b + 0 = high * 2^256 + low; MUL keeps the low half. Only EVM MUL
        // takes this path: operator* stays in software, which is cheaper for
        // the small operands of general-purpose multiplication.
        //
        // One parameter block is reused, with only a, b and low changing per
        // call: the guest is single-threaded and the precompile cannot
        // reenter mul. Constant initialization avoids a guard on each call.
        alignas(8) static uint64_t high[4];
        static constinit uint256::intrinsics::Arith256Params params{
            nullptr, nullptr, uint256::intrinsics::zero_limbs, nullptr, high};
        params.a = a_ptr->as_words().data();
        params.b = b_ptr->as_words().data();
        // The result may alias a or b.
        params.low = result_ptr->as_words().data();
        uint256::intrinsics::arith256(params);
    }
}
