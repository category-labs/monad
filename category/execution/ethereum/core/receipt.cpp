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

#include <category/core/byte_string.hpp>
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/core/keccak.hpp>
#include <category/execution/ethereum/core/bloom_chunks.hpp>
#include <category/execution/ethereum/core/receipt.hpp>

#include <cstdint>

MONAD_NAMESPACE_BEGIN

namespace
{
    [[gnu::always_inline]] inline void
    set_3_bits_in(Receipt::Bloom &bloom, uint64_t const chunks)
    {
        for (unsigned i = 0; i < 3; ++i) {
            uint64_t const bit = (chunks >> (48 - 16 * i)) & 2047u;
            bloom[255u - bit / 8u] |=
                static_cast<unsigned char>(1u << (bit & 7u));
        }
    }
}

void set_3_bits(Receipt::Bloom &bloom, byte_string_view const bytes)
{
    // YP Eqn 29
    auto const hash = keccak256(bytes);
    // Load 64 bits once to extract the three 16-bit big-endian chunks.
    set_3_bits_in(bloom, load_be_unsafe<uint64_t>(hash.bytes));
}

void populate_bloom(Receipt::Bloom &bloom, Receipt::Log const &log)
{
    // YP Eqn 28
    set_3_bits_in(bloom, bloom_chunks(log.address));
    for (auto const &i : log.topics) {
        set_3_bits_in(bloom, bloom_chunks(i));
    }
}

void Receipt::add_log(Receipt::Log const &log)
{
    logs.push_back(log);
    populate_bloom(bloom, log);
}

MONAD_NAMESPACE_END
