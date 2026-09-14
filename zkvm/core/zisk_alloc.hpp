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

#include <zkvm/core/zkvm_halt.h>

#include <cstddef>

// The guest heap is one bump region that nothing ever frees. ziskos owns its
// two words (ziskos/entrypoint/src/alloc/alloc.rs): the next free address and
// the end of the heap, set by init_sys_alloc before static constructors run.
// Rust's global allocator and sys_alloc_aligned advance the same position, so
// allocating here needs no region of its own.
//
// Guest code relies on an allocation never having been written before:
// ANKERL_UNORDERED_DENSE_ZERO_INITIALIZED_BUCKETS (zkvm/guest/CMakeLists.txt)
// skips clearing fresh bucket arrays, and non_temporal_bzero_fresh skips
// zeroing fresh memory-pool buffers. Reusing freed memory, here or in free
// and operator delete, would break both without any visible failure.
//
// This requires ziskos's default bump allocator: its embedded allocators leave
// both words zero, which halts every nonzero request.
extern "C"
{
extern std::size_t ZISK_BUMP_HEAP_POS;
extern std::size_t ZISK_BUMP_HEAP_TOP;
}

// Inlining these next to a call to operator new, malloc, calloc or
// aligned_alloc is sound only because zkvm/guest/CMakeLists.txt stops GCC
// from assuming that such calls leave globals alone.

// Allocate size bytes aligned to 16, halting when the heap is exhausted.
// A zero-byte request returns the address the next allocation also receives.
[[gnu::always_inline]] inline void *zisk_alloc(std::size_t const size)
{
    // Rust allocations can leave the position at any alignment. The heap end
    // is a multiple of 16 (zkvm/zisk/align.ld asserts it) and the position
    // never passes it, so neither the rounding nor the subtraction can wrap.
    std::size_t const start = (ZISK_BUMP_HEAP_POS + 15) & ~std::size_t{15};
    if (size > ZISK_BUMP_HEAP_TOP - start) {
        zkvm_halt(1);
    }
    // size fits what is left here, so the addition cannot wrap.
    ZISK_BUMP_HEAP_POS = start + size;
    return reinterpret_cast<void *>(start);
}

// Allocate size bytes aligned to align, which must be a power of two.
[[gnu::always_inline]] inline void *
zisk_alloc_aligned(std::size_t const size, std::size_t const align)
{
    // A multiple of 16 is a multiple of every smaller power of two.
    if (align <= 16) {
        return zisk_alloc(size);
    }
    std::size_t const pos = ZISK_BUMP_HEAP_POS;
    std::size_t const top = ZISK_BUMP_HEAP_TOP;
    std::size_t const start = (pos + (align - 1)) & ~(align - 1);
    // Rounding to a large alignment can wrap or pass the heap end.
    if (start < pos || start > top || size > top - start) {
        zkvm_halt(1);
    }
    ZISK_BUMP_HEAP_POS = start + size;
    return reinterpret_cast<void *>(start);
}
