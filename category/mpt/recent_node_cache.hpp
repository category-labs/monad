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

#include <category/mpt/config.hpp>

#include <cstddef>
#include <cstdint>
#include <deque>
#include <limits>

MONAD_MPT_NAMESPACE_BEGIN

class Node;
struct StateMachine;

struct RecentNodeCacheConfig
{
    // Versions a node stays in memory after an upsert writes it at a
    // StateMachine::cache_recent() position, or a find from a version's root
    // reaches it. 0 disables retention.
    uint64_t window_versions{0};
    // Bound on the bytes of nodes kept or attached in the window; over it, the
    // oldest versions leave the window early, and the current version's
    // upserts keep no more.
    uint64_t max_bytes{std::numeric_limits<uint64_t>::max()};
};

// Keeps nodes upsert writes at cache_recent() positions outside cache() in
// memory for a window of versions, and holds nodes a find attaches outside
// cache() for the same window.
//
// Each node records the last version it was touched at (Node::touched()), and
// each parent a lower bound on what its children's subtries hold
// (Node::child_min_touched()). After each upsert, a sweep from the root
// descends only into children whose bound is below the window, frees the
// nodes touched before it, and tightens the bounds on its way back up.
class RecentNodeCache
{
    struct Charged
    {
        int64_t version{0};
        uint64_t bytes{0};
    };

    RecentNodeCacheConfig config_{};
    // Of the latest upsert; finds touch at it.
    int64_t version_{0};
    // Bytes kept or attached at each version in the window, oldest first.
    std::deque<Charged> charged_{};
    uint64_t charged_bytes_{0};

    Charged &current();
    void sweep(Node &root, StateMachine const &sm, int64_t cutoff);

public:
    void configure(RecentNodeCacheConfig const &, uint64_t latest_version);

    bool enabled() const noexcept
    {
        return config_.window_versions != 0;
    }

    int64_t version() const noexcept
    {
        return version_;
    }

    // Before an upsert.
    void begin_upsert(uint64_t version);

    // Whether a node touched at `touched` is still in the window.
    bool in_window(int64_t touched) const noexcept;

    // Whether the current version's upsert keeps a node of `bytes` outside
    // cache().
    bool keep(size_t bytes);

    // A find attached a node of `bytes` at the current version.
    void charge(size_t bytes);

    // Must run on the thread that owns the trie, with no upsert in flight.
    // `sm` must be at the root position.
    void after_upsert(Node &root, StateMachine const &sm, uint64_t version);
};

MONAD_MPT_NAMESPACE_END
