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

#include <category/core/byte_string.hpp>
#include <category/core/zeroed_arena.hpp>
#include <category/mpt/config.hpp>

#include <ankerl/unordered_dense.h>

#include <cstddef>
#include <cstdint>

MONAD_MPT_NAMESPACE_BEGIN

// Finds a node's cache entry and its rewritten bytes by node id. Ids from
// FRESH_BASE up name fresh nodes, the others blob offsets. The zkVM guest
// shadows this header with direct tables.
template <class Entry, uint64_t FRESH_BASE>
class OffsetTrieCache
{
    ankerl::unordered_dense::map<uint64_t, Entry *> entries_;
    ankerl::unordered_dense::map<uint64_t, byte_string *> nodes_;

    template <class T>
    static T *
    find(ankerl::unordered_dense::map<uint64_t, T *> const &map, uint64_t id)
    {
        auto const it = map.find(id);
        return it == map.end() ? nullptr : it->second;
    }

public:
    void initialize(ZeroedArena &, size_t /*blob_size*/) {}

    void check_fresh(uint64_t /*id*/) const {}

    void set_blob_entry(uint64_t const id, Entry *const entry)
    {
        entries_[id] = entry;
    }

    // Null if absent.
    Entry *entry(uint64_t const id) const
    {
        return find(entries_, id);
    }

    byte_string *node(uint64_t const id) const
    {
        return find(nodes_, id);
    }

    // Only for validated blob node ids.
    Entry *blob_entry(uint64_t const id) const
    {
        return entry(id);
    }

    byte_string *blob_node(uint64_t const id) const
    {
        return node(id);
    }

    // Null if new. The reference is valid until the next insertion.
    Entry *&entry_slot(uint64_t const id)
    {
        return entries_[id];
    }

    byte_string *&node_slot(uint64_t const id)
    {
        return nodes_[id];
    }
};

MONAD_MPT_NAMESPACE_END
