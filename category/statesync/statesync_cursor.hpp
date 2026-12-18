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
#include <category/core/config.hpp>
#include <category/core/nibble.h>
#include <category/mpt/nibbles_view.hpp>
#include <category/mpt/util.hpp>
#include <category/statesync/statesync_messages.h>

#include <compare>
#include <cstdint>
#include <tuple>

MONAD_NAMESPACE_BEGIN

inline bool is_well_formed(monad_sync_cursor const &cursor)
{
    switch (cursor.phase) {
    case SYNC_CURSOR_START:
    case SYNC_CURSOR_DELETIONS:
        return true;
    case SYNC_CURSOR_TRIE:
        return cursor.path_nibbles <= MONAD_SYNC_CURSOR_MAX_NIBBLES;
    }
    return false;
}

inline bool sends_deletions(monad_sync_request const &rq)
{
    return rq.old_target != mpt::INVALID_BLOCK_NUM &&
           rq.old_target != rq.target;
}

// Whether a well-formed cursor can lie in the pass `rq`, as far as can be
// told without the pass's data.
inline bool
lies_in_pass(monad_sync_request const &rq, monad_sync_cursor const &cursor)
{
    return cursor.phase != SYNC_CURSOR_DELETIONS ||
           (sends_deletions(rq) && cursor.block > rq.old_target &&
            cursor.block <= rq.target);
}

inline monad_sync_cursor start_cursor()
{
    monad_sync_cursor cursor{};
    cursor.phase = SYNC_CURSOR_START;
    return cursor;
}

inline monad_sync_cursor
deletions_cursor(uint64_t const block, uint64_t const index)
{
    monad_sync_cursor cursor{};
    cursor.block = block;
    cursor.index = index;
    cursor.phase = SYNC_CURSOR_DELETIONS;
    return cursor;
}

inline monad_sync_cursor trie_cursor(mpt::NibblesView const path)
{
    MONAD_ASSERT(path.nibble_size() <= MONAD_SYNC_CURSOR_MAX_NIBBLES);
    monad_sync_cursor cursor{};
    cursor.phase = SYNC_CURSOR_TRIE;
    cursor.path_nibbles = static_cast<uint8_t>(path.nibble_size());
    for (unsigned i = 0; i < path.nibble_size(); ++i) {
        set_nibble(cursor.path, i, path.get(i));
    }
    return cursor;
}

inline mpt::NibblesView trie_path(monad_sync_cursor const &cursor)
{
    MONAD_ASSERT(cursor.phase == SYNC_CURSOR_TRIE);
    MONAD_ASSERT(cursor.path_nibbles <= MONAD_SYNC_CURSOR_MAX_NIBBLES);
    return mpt::NibblesView{0, cursor.path_nibbles, cursor.path};
}

// Both cursors must be well formed.
inline std::strong_ordering
compare(monad_sync_cursor const &a, monad_sync_cursor const &b)
{
    if (a.phase != b.phase) {
        return a.phase <=> b.phase;
    }
    switch (a.phase) {
    case SYNC_CURSOR_START:
        return std::strong_ordering::equal;
    case SYNC_CURSOR_DELETIONS:
        return std::tie(a.block, a.index) <=> std::tie(b.block, b.index);
    case SYNC_CURSOR_TRIE:
        return trie_path(a) <=> trie_path(b);
    }
    MONAD_ABORT("cursor is not well formed");
}

MONAD_NAMESPACE_END
