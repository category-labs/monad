// Copyright (C) 2026 Category Labs, Inc.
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

#include "category/execution/monad/graph_eval/types.hpp"
#include <category/execution/monad/graph_eval/config.hpp>

#include <cstddef>
#include <cstdint>

MONAD_GRAPH_EVAL_NAMESPACE_BEGIN

// Each tensor's data in the arena starts at a multiple of this: a cache line,
// so that 64-byte vector loads from its start never straddle two
constexpr uint64_t TENSOR_DATA_ALIGNMENT = 64;

// Memory for the tensors a graph evaluation computes; an evaluation that needs
// more fails with OutOfMemory
constexpr uint64_t ARENA_SIZE = uint64_t{64} * 1024 * 1024;

constexpr std::size_t MAX_GRAPH_INPUTS = 8;
constexpr std::size_t MAX_GRAPH_OUTPUTS = 8;
// Bounds the graph's top-level ops and every LOOP's body ops together
constexpr std::size_t MAX_GRAPH_OPS = 16 * 1024; /* Arbitrary. */

// A LOOP's carried inputs, each of which takes two regions of the arena, so
// that a LOOP's regions fit in a uint32_t mask
constexpr std::size_t MAX_LOOP_INPUTS = 16;

constexpr std::size_t MAX_CONCAT_INPUTS = 16;

constexpr std::size_t MAX_SCALAR_INPUTS = 8;
constexpr std::size_t MAX_SCALAR_REGISTERS = 14;
constexpr std::size_t MAX_SCALAR_FNS = 255;

// Elements processed per scalar block
// TODO: revisit the block size. Each block pays fn dispatch once per fn,
// which with the AVX-512 kernels may be comparable to a cheap fn's work at
// 256 elements. Larger blocks spread that over more elements, but the
// registers (MAX_SCALAR_REGISTERS x SCALAR_BLOCK_BYTE_SIZE) outgrow Zen 4's
// L1 above 256 and its L2 above about 8192. Measure by sweeping this (and the
// Interpreter's SCALAR_CHUNK) over the bench battery's addfns and newton
// families, at sizes on both sides of those limits
constexpr std::size_t SCALAR_BLOCK_SIZE = 256;
constexpr std::size_t SCALAR_BLOCK_BYTE_SIZE = SCALAR_BLOCK_SIZE * dtype_size(Dtype::uint64);

constexpr std::size_t MAX_RANK = 8;

// The bytes 0xef 0x7f, read as a little-endian uint16
constexpr uint16_t GRAPH_MAGIC = 0x7fef;

MONAD_GRAPH_EVAL_NAMESPACE_END
