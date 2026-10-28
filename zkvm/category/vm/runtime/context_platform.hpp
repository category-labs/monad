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

// Guest shadow of category/vm/runtime/context_platform.hpp.

#include <category/core/runtime/uint256.hpp>

#include <cstddef>
#include <cstdint>

namespace monad::vm::runtime
{
    struct ContextPlatformFields
    {
        // Shared temporary for SWAP1-16: no nested SWAP runs between saving
        // and restoring it.
        uint256_t swap_scratch;

        // One-past stack limit, cached by interpreter::execute.
        uint256_t const *stack_limit = nullptr;

        // interpreter::execute initializes code metadata here; handlers pass
        // the stack limit. Bias the code pointer by one so jumps can skip
        // JUMPDEST with one add.
        uint8_t const *landing_base = nullptr;
        size_t code_bound = 0;
        uint64_t const *jumpdest_words = nullptr;

        // Saved by core_loop so handlers can reload their biased lower bound
        // after runtime calls, alongside stack_limit.
        uint256_t const *frame_stack_lower_bound = nullptr;
    };

    // SWAP1 copies through the slot above the top, even on a full stack. The
    // extra slot does not raise the EVM stack limit.
    inline constexpr std::size_t evm_stack_spare_slots = 1;
}
