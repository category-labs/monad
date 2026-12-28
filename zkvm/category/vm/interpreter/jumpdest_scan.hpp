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

// zkVM mirror: the guest builds the JUMPDEST bitmap with ZisK's JUMPDEST
// precompile instead of walking every opcode. The host's jumpdest_scan.cpp
// is dropped from the guest build; find_jumpdests_scalar is defined inline
// here.

#pragma once

#include <cstddef>
#include <cstdint>

namespace monad::vm::interpreter::detail
{
    // 1024 words cover 2^16 code bytes, every PUSH2 destination: the
    // interpreter tests a static destination's bit without comparing it with
    // the code size. Bits beyond the code stay zero.
    inline constexpr size_t jumpdest_min_words = 1024;

    // Sets a bit in `bits` for each JUMPDEST. `bits` must hold
    // jumpdest_word_count(code_size) words.
    //
    // The precompile reads and writes whole aligned 64-bit words, so `code`
    // and `bits` must be 8-byte aligned and `code` readable up to the next
    // 8-byte boundary past code_size; ziskemu asserts on an unaligned call.
    // Intercode's buffers always qualify: the guest allocator aligns to 16
    // bytes, the code starts 32 bytes into its allocation and is followed by
    // more than seven bytes of padding, and the bitmap is a vector of
    // uint64_t.
    [[gnu::always_inline]] inline void find_jumpdests_scalar(
        uint8_t const *const code, size_t const code_size, uint64_t *const bits)
    {
        // The precompile cannot prove an empty call.
        if (code_size != 0) {
            // SYSCALL_JUMP_DEST_ID (CSR 0x81c) takes the source; the
            // instruction after it supplies the destination and the size.
            asm volatile("csrs 0x81c, %0\n\t"
                         "add x0, %1, %2"
                         :
                         : "r"(code), "r"(bits), "r"(code_size)
                         : "memory");
        }
    }
}
