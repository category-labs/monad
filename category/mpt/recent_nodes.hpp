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
#include <memory>
#include <optional>

MONAD_MPT_NAMESPACE_BEGIN

class Node;
struct StateMachine;

struct RecentNodesConfig
{
    // Versions a node stays in memory after an upsert writes it at a
    // StateMachine::cache_recent() position, or a find reaches it. 0 disables
    // retention.
    uint64_t window_versions{0};
    // Bound on the bytes of the nodes in the window; over it when an upsert
    // starts, the oldest versions leave the window early, and the current
    // version's upserts keep no more. What one upsert keeps can therefore go
    // over it until the next upsert.
    uint64_t max_bytes{std::numeric_limits<uint64_t>::max()};
};

// Which nodes outside StateMachine::cache() one trie holds in memory, and for
// how long. The owner of the trie's root owns this, and passes it with the
// root to every Db::upsert() and Db::find() on that trie; a trie without one
// keeps no written node outside cache() and never frees what its finds
// attach.
//
// A tracked node records the last version it was touched at
// (Node::touched()), and each parent a lower bound on what its children's
// subtries hold (Node::child_min_touched()). The bytes of a tracked node
// count at the version it was last touched at. An upsert trims as it goes:
// in each node it rewrites, it descends into the children it leaves as they
// are whose bound is below the window, frees the nodes touched before it,
// and tightens the bounds on its way back up. The root is always rewritten,
// so every node that left the window is reached.
//
// A tracked node that leaves memory any other way, such as below an erased
// node, stays counted until its version leaves the window.
//
// Db calls everything but the constructor, reset() and the const members, on
// the thread that owns the trie. The owner may call those only while no find
// or upsert that was passed this object is in flight.
class RecentNodes
{
    struct Bucket
    {
        int64_t version{0};
        uint64_t bytes{0};
    };

    RecentNodesConfig config_{};
    // Of the latest upsert; finds touch at it.
    int64_t version_{0};
    // Bytes of the tracked nodes last touched at each version in the window,
    // oldest first.
    std::deque<Bucket> buckets_{};
    uint64_t bytes_{0};

    // Nodes touched before it left the window. Set by begin_upsert(), and
    // never lowered while versions advance, so that what a byte bound pushed
    // out stays out.
    int64_t cutoff_{0};
    // Of the upsert in flight.
    uint64_t visited_{0};
    uint64_t freed_{0};

    Bucket *bucket(int64_t version) noexcept;
    Bucket &current();
    void charge(Node &);
    void discharge(Node const &) noexcept;
    int64_t sweep_below(Node &, StateMachine &);
    std::optional<int64_t> sweep_child(
        Node &child, unsigned char branch, StateMachine &, bool only_child);

public:
    // `latest_version`: of the trie's root; finds touch at it until the
    // first upsert.
    explicit RecentNodes(
        RecentNodesConfig const &, uint64_t latest_version = 0);

    bool enabled() const noexcept
    {
        return config_.window_versions != 0;
    }

    int64_t version() const noexcept
    {
        return version_;
    }

    // Of the tracked nodes, as counted.
    uint64_t bytes() const noexcept
    {
        return bytes_;
    }

    // The owner replaced the trie with one that shares no tracked node with
    // it, whose root is at `latest_version`.
    void reset(uint64_t latest_version);

    // Moves the window to `version`: versions before it, and the oldest
    // ones while the bytes are over the bound, leave.
    void begin_upsert(uint64_t version);

    // Whether the upsert keeps `node`, which it wrote outside cache(), in
    // memory. Tracks it if so, with its only child: upsert keeps that in
    // memory whatever its position.
    [[nodiscard]] bool keep(Node &node);

    // Whether the upsert keeps `node` in memory: a copy of a node it moved
    // below a new branch, outside cache(), with the original's touched().
    // It stays for what is left of the original's window.
    [[nodiscard]] bool keep_moved(Node &node);

    // The upsert replaced `node`, which it may still copy.
    void replaced(Node const &node) noexcept
    {
        discharge(node);
    }

    // `node` is at a cache() position, where it stays whatever its version.
    void untrack(Node &node) noexcept;

    // A find loaded `node` and attaches it.
    void attached(Node &node)
    {
        charge(node);
    }

    // A find passed `node`, which was in memory.
    void reached(Node &node);

    // The upsert leaves `child` as it is, in a node it rewrites: `bound` is
    // that node's child_min_touched() for it, `sm` is at the end of that
    // node's path, and `only_child` says whether the node has no other
    // child. Frees `child` if it left the window, and otherwise what left
    // the window below it. Returns the new bound.
    [[nodiscard]] int64_t trim_child(
        std::shared_ptr<Node> &child, int64_t bound, unsigned char branch,
        StateMachine &sm, bool only_child);

    // Frees what left the window below `node`, which the upsert keeps. `sm`
    // is at the end of its path.
    void trim_below(Node &node, StateMachine &sm);

    void end_upsert();
};

MONAD_MPT_NAMESPACE_END
