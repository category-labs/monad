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

#include <cstdint>
#include <span>

namespace monad::vm::compiler::native
{
    struct VerifierBlock
    {
        uint32_t native_offset;
        uint32_t evm_offset;
    };

    struct VerifierCall
    {
        uint32_t native_offset;
        uint64_t target;
    };

    struct VerifierInput
    {
        // Finalized instructions, from the entry point up to the jump table.
        std::span<uint8_t const> code;
        // Sorted by native offset. The last block ends at `blocks_end`.
        std::span<VerifierBlock const> blocks;
        uint32_t blocks_end;
        // Every call the emitter emitted, sorted by native offset.
        std::span<VerifierCall const> calls{};
        // asmjit's table of call targets out of rel32 reach.
        std::span<uint64_t const> address_table{};
    };

    // Decodes every instruction in `input.code` and aborts with a report on
    // the first one that fails a check. Calls must match the records in
    // `input.calls` one for one.
    void verify_native_code(VerifierInput const &input);
}
