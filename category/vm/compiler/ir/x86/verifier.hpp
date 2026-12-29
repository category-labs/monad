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
#include <optional>
#include <span>

namespace monad::vm::compiler::native
{
    struct VerifierBlock
    {
        uint32_t native_offset;
        uint32_t evm_offset;
        bool is_jump_dest{false};
        // The charge at the start of the block, unset if the block can't be
        // entered. If no block has it set, the gas check is skipped.
        std::optional<int64_t> static_gas{};
    };

    struct VerifierCall
    {
        uint32_t native_offset;
        uint64_t target;
    };

    // Out-of-line code that a block jumps to and that jumps back into the
    // same block: `jump` is the offset of the `jmp` back, `resume` its target.
    struct VerifierHandler
    {
        uint32_t entry;
        uint32_t jump;
        uint32_t resume;
    };

    // An indirect jump through the jump table: `start` is the offset of the
    // sequence's first instruction, `jump` the offset of its `jmp rax`.
    struct VerifierIndirectJump
    {
        uint32_t start;
        uint32_t jump;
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
        // Exits that any branch may target.
        std::optional<uint32_t> error_label{};
        std::optional<uint32_t> epilogue{};
        // In code order, not overlapping.
        std::span<VerifierHandler const> handlers{};
        // In code order, not overlapping.
        std::span<VerifierIndirectJump const> indirect_jumps{};
        // Entry `b` is the target of a jump to bytecode offset `b`, relative to
        // the table's own address.
        std::span<int32_t const> jump_table{};
    };

    // Decodes every instruction in `input.code` and aborts with a report on
    // the first one that fails a check:
    // - calls, handler jumps and indirect jumps match their records one for one
    // - direct branches enter a block only at its start
    // - only stack bound checks come before a block's gas check
    // - indirect jumps go through the jump table
    void verify_native_code(VerifierInput const &input);
}
