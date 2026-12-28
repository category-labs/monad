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

// The ZisK guest's Keccak-256 entry points. Inline CSR instructions avoid a
// call and return around each backend function.

#include <category/core/config.hpp>
#include <category/crypto/keccak.h>
#include <zkvm/guest/keccak_accel.hpp>

#include <cstddef>
#include <cstdint>

MONAD_ANONYMOUS_NAMESPACE_BEGIN

struct ZiskKeccakBackend
{
    // Keccak-f[1600] on `state`, in place (CSR 0x800). The memory clobber
    // tells the compiler that the instruction reads and writes memory.
    [[gnu::always_inline]] static void keccakf(uint64_t state[25]) noexcept
    {
        asm volatile("csrs 0x800, %0" : : "r"(state) : "memory");
    }
};

MONAD_ANONYMOUS_NAMESPACE_END

// ZisK deduplicates Keccak-f permutations itself, so the guest keeps no memo
// table.
void monad_keccak256(
    void const *const input, size_t const input_length, uint8_t output[32])
{
    monad::keccak256_nomemo<monad::ZiskKeccakBackend>(
        input, input_length, output);
}

void monad_keccak256_nomemo(
    void const *const input, size_t const input_length, uint8_t output[32])
{
    monad::keccak256_nomemo<monad::ZiskKeccakBackend>(
        input, input_length, output);
}
