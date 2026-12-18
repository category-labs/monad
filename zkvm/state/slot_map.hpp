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

// Slot key to entry, for one account. Entries are append-only. Scanned linearly
// while small; from SLOT_INDEX_FROM entries, indexed by the seeded hash of the
// full key, since a contract chooses its own slot keys.

#include <category/core/assert.h>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/seeded_fast_hash.hpp>

#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <vector>

MONAD_NAMESPACE_BEGIN

namespace zkvm
{
    [[nodiscard]] [[gnu::always_inline]] inline uint64_t
    key_tail(bytes32_t const &k) noexcept
    {
        uint64_t w;
        std::memcpy(&w, k.bytes + 24, 8);
        return w;
    }

    // `tail` must be key_tail(k).
    [[nodiscard]] [[gnu::always_inline]] inline bool
    key_equals(bytes32_t const &k, uint64_t const tail, bytes32_t const &e)
    {
        return key_tail(e) == tail && std::memcmp(k.bytes, e.bytes, 24) == 0;
    }

    inline constexpr size_t SLOT_INDEX_FROM = 16;

    // The guest's arena never frees, so growth leaks the old buffer.
    inline constexpr size_t SLOT_RESERVE = 16;

    // Entries must expose a `key` member and be default constructible.
    template <class Entry>
    class SlotMap
    {
        std::vector<Entry> entries_;
        // Position + 1 of each entry, 0 if empty. Capacity is a power of two at
        // least twice the entry count.
        std::vector<uint32_t> table_;
        uint64_t mask_{0};
        unsigned shift_{0};

        [[nodiscard]] bool indexed() const noexcept
        {
            return !table_.empty();
        }

        [[gnu::always_inline]] inline void index_insert(size_t const pos)
        {
            uint64_t h = seeded_fast_hash(entries_[pos].key.bytes) >> shift_;
            while (table_[h] != 0) {
                h = (h + 1) & mask_;
            }
            table_[h] = static_cast<uint32_t>(pos + 1);
        }

        void index_rebuild()
        {
            size_t cap = 2 * SLOT_INDEX_FROM;
            while (cap < 2 * entries_.size()) {
                cap *= 2;
            }
            table_.assign(cap, 0);
            mask_ = cap - 1;
            shift_ = static_cast<unsigned>(std::countl_zero(mask_));
            for (size_t i = 0; i < entries_.size(); ++i) {
                index_insert(i);
            }
        }

        [[nodiscard]] [[gnu::always_inline]] inline Entry const *
        find_impl(bytes32_t const &key) const
        {
            uint64_t const tail = key_tail(key);
            if (indexed()) {
                uint64_t h = seeded_fast_hash(key.bytes) >> shift_;
                for (;;) {
                    uint32_t const p = table_[h];
                    if (p == 0) {
                        return nullptr;
                    }
                    if (key_equals(key, tail, entries_[p - 1].key)) {
                        return &entries_[p - 1];
                    }
                    h = (h + 1) & mask_;
                }
            }
            for (Entry const &e : entries_) {
                if (key_equals(key, tail, e.key)) {
                    return &e;
                }
            }
            return nullptr;
        }

    public:
        [[nodiscard]] [[gnu::always_inline]] inline Entry *
        find(bytes32_t const &key)
        {
            return const_cast<Entry *>(find_impl(key));
        }

        [[nodiscard]] [[gnu::always_inline]] inline Entry const *
        find(bytes32_t const &key) const
        {
            return find_impl(key);
        }

        // `key` must be absent. May invalidate pointers to entries, never
        // positions.
        Entry &emplace(bytes32_t const &key)
        {
            MONAD_DEBUG_ASSERT(find(key) == nullptr);
            if (entries_.capacity() == 0) {
                entries_.reserve(SLOT_RESERVE);
            }
            Entry &e = entries_.emplace_back();
            e.key = key;
            size_t const size = entries_.size();
            if (indexed()) {
                if (table_.size() < 2 * size) {
                    index_rebuild();
                }
                else {
                    index_insert(size - 1);
                }
            }
            else if (size >= SLOT_INDEX_FROM) {
                index_rebuild();
            }
            return e;
        }

        [[nodiscard]] size_t index_of(Entry const &e) const noexcept
        {
            return static_cast<size_t>(&e - entries_.data());
        }

        [[nodiscard]] Entry &at(size_t const pos) noexcept
        {
            MONAD_DEBUG_ASSERT(pos < entries_.size());
            return entries_[pos];
        }

        void clear() noexcept
        {
            entries_.clear();
            table_.clear();
        }

        [[nodiscard]] size_t size() const noexcept
        {
            return entries_.size();
        }

        [[nodiscard]] bool empty() const noexcept
        {
            return entries_.empty();
        }

        [[nodiscard]] auto begin() noexcept
        {
            return entries_.begin();
        }

        [[nodiscard]] auto end() noexcept
        {
            return entries_.end();
        }

        [[nodiscard]] auto begin() const noexcept
        {
            return entries_.begin();
        }

        [[nodiscard]] auto end() const noexcept
        {
            return entries_.end();
        }
    };
}

MONAD_NAMESPACE_END
