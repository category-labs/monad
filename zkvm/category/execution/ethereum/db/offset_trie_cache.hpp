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

#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/likely.h>
#include <category/core/zeroed_arena.hpp>
#include <category/mpt/config.hpp>

#include <cstddef>
#include <cstdint>

MONAD_MPT_NAMESPACE_BEGIN

// Guest shadow of category/execution/ethereum/db/offset_trie_cache.hpp: direct
// tables cost less than map probes. Blob ids must be validated beforehand.
template <class Entry, uint64_t FRESH_BASE>
class OffsetTrieCache
{
    static constexpr size_t FRESH_SLOTS = size_t{1} << 20;

    // Blob nodes occupy at least six bytes, so id / 4 slots cannot collide.
    Entry **blob_entries_{nullptr};
    byte_string **blob_nodes_{nullptr};
    Entry **fresh_entries_{nullptr};
    byte_string **fresh_nodes_{nullptr};

    template <class T>
    [[gnu::always_inline]] static T *&
    slot(T **const blob, T **const fresh, uint64_t const id)
    {
        if (MONAD_LIKELY(id < FRESH_BASE)) {
            return blob[id >> 2];
        }
        MONAD_ASSERT(id - FRESH_BASE < FRESH_SLOTS);
        return fresh[id - FRESH_BASE];
    }

public:
    void initialize(ZeroedArena &arena, size_t const blob_size)
    {
        auto const table = [&]<class T>(T **&slots, size_t const count) {
            slots = static_cast<T **>(arena.allocate(count * sizeof(T *)));
        };
        table(blob_entries_, blob_size / 4 + 1);
        table(blob_nodes_, blob_size / 4 + 1);
        table(fresh_entries_, FRESH_SLOTS);
        table(fresh_nodes_, FRESH_SLOTS);
    }

    void check_fresh(uint64_t const id) const
    {
        MONAD_ASSERT(id - FRESH_BASE < FRESH_SLOTS);
    }

    void set_blob_entry(uint64_t const id, Entry *const entry)
    {
        blob_entries_[id >> 2] = entry;
    }

    // Null if absent.
    Entry *entry(uint64_t const id) const
    {
        return slot(blob_entries_, fresh_entries_, id);
    }

    byte_string *node(uint64_t const id) const
    {
        return slot(blob_nodes_, fresh_nodes_, id);
    }

    // Only for validated blob node ids.
    Entry *blob_entry(uint64_t const id) const
    {
        return blob_entries_[id >> 2];
    }

    byte_string *blob_node(uint64_t const id) const
    {
        return blob_nodes_[id >> 2];
    }

    Entry *&entry_slot(uint64_t const id)
    {
        return slot(blob_entries_, fresh_entries_, id);
    }

    byte_string *&node_slot(uint64_t const id)
    {
        return slot(blob_nodes_, fresh_nodes_, id);
    }
};

MONAD_MPT_NAMESPACE_END
