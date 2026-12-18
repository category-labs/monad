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

// Bit reads of the guest's interpreter. The host interpreter has no such
// header.

// Bit I % 64 of WORD, extracted by Zbs's bext in one instruction. asm, because
// GCC misses the pattern with a masked shift count, and dropping the mask in
// C++ would make shifts by 64 or more undefined.
#define MONAD_VM_TEST_BIT(WORD, I)                                             \
    ({                                                                         \
        uint64_t const monad_vm_word = (WORD);                                 \
        uint64_t monad_vm_bit;                                                 \
        asm(".option push\n\t"                                                 \
            ".option arch, +zbs\n\t"                                           \
            "bext %0, %1, %2\n\t"                                              \
            ".option pop"                                                      \
            : "=r"(monad_vm_bit)                                               \
            : "r"(monad_vm_word), "r"(I));                                     \
        monad_vm_bit != 0;                                                     \
    })
