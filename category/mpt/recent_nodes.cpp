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

#include <category/mpt/recent_nodes.hpp>

#include <category/core/assert.h>
#include <category/core/log.hpp>
#include <category/mpt/config.hpp>
#include <category/mpt/nibbles_view.hpp>
#include <category/mpt/node.hpp>
#include <category/mpt/state_machine.hpp>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <memory>
#include <optional>

MONAD_MPT_NAMESPACE_BEGIN

namespace
{
    int64_t to_version(uint64_t const version)
    {
        MONAD_ASSERT(
            version <=
            static_cast<uint64_t>(std::numeric_limits<int64_t>::max()));
        return static_cast<int64_t>(version);
    }

    // Upsert keeps a node's only child in memory whatever its position, so
    // the child stays for as long as the node does.
    Node *only_child_in_memory(Node &node)
    {
        return node.number_of_children() == 1 ? node.next(0).get() : nullptr;
    }
}

RecentNodes::RecentNodes(
    RecentNodesConfig const &config, uint64_t const latest_version)
    : config_{config}
    , version_{to_version(latest_version)}
{
}

void RecentNodes::reset(uint64_t const latest_version)
{
    version_ = to_version(latest_version);
    buckets_.clear();
    bytes_ = 0;
    cutoff_ = 0;
}

RecentNodes::Bucket *RecentNodes::bucket(int64_t const version) noexcept
{
    auto const it = std::ranges::lower_bound(
        buckets_, version, std::less{}, &Bucket::version);
    return it != buckets_.end() && it->version == version ? &*it : nullptr;
}

RecentNodes::Bucket &RecentNodes::current()
{
    if (buckets_.empty() || buckets_.back().version != version_) {
        buckets_.push_back({.version = version_, .bytes = 0});
    }
    return buckets_.back();
}

void RecentNodes::charge(Node &node)
{
    size_t const bytes = node.get_mem_size();
    node.set_touched(version_);
    current().bytes += bytes;
    bytes_ += bytes;
}

// A copy inherits touched() from a node of another size, so what a version
// holds may be less than what is taken from it.
void RecentNodes::discharge(Node const &node) noexcept
{
    if (node.touched() == Node::untracked) {
        return;
    }
    if (Bucket *const b = bucket(node.touched()); b != nullptr) {
        uint64_t const bytes =
            std::min<uint64_t>(b->bytes, node.get_mem_size());
        b->bytes -= bytes;
        bytes_ -= bytes;
    }
}

void RecentNodes::untrack(Node &node) noexcept
{
    discharge(node);
    node.set_touched(Node::untracked);
}

void RecentNodes::begin_upsert(uint64_t const version)
{
    int64_t const v = to_version(version);
    if (v < version_) {
        // The owner moved to an older version without reset(). Nodes touched
        // after it stay until it catches up with them.
        buckets_.clear();
        bytes_ = 0;
        cutoff_ = 0;
    }
    version_ = v;
    visited_ = 0;
    freed_ = 0;
    if (!enabled()) {
        return;
    }
    // A node touched at version w serves the upserts of the next
    // window_versions versions.
    cutoff_ = std::max(
        cutoff_,
        version_ -
            static_cast<int64_t>(std::min<uint64_t>(
                config_.window_versions - 1, static_cast<uint64_t>(version_))));
    auto const leave = [&] {
        bytes_ -= buckets_.front().bytes;
        buckets_.pop_front();
    };
    while (!buckets_.empty() && buckets_.front().version < cutoff_) {
        leave();
    }
    while (bytes_ > config_.max_bytes && !buckets_.empty() &&
           buckets_.front().version < version_) {
        cutoff_ = buckets_.front().version + 1;
        leave();
    }
}

bool RecentNodes::keep(Node &node)
{
    // A node that merged with its only child has that child's touched().
    discharge(node);
    Node *const only_child = only_child_in_memory(node);
    if (only_child != nullptr) {
        discharge(*only_child);
    }
    size_t const bytes =
        node.get_mem_size() + (only_child ? only_child->get_mem_size() : 0);
    if (!enabled() || current().bytes + bytes > config_.max_bytes) {
        node.set_touched(Node::untracked);
        if (only_child != nullptr) {
            only_child->set_touched(Node::untracked);
        }
        return false;
    }
    charge(node);
    if (only_child != nullptr) {
        charge(*only_child);
    }
    return true;
}

bool RecentNodes::keep_moved(Node &node)
{
    // replaced() took the original out of its version.
    Bucket *const b =
        node.touched() == Node::untracked ? nullptr : bucket(node.touched());
    if (b == nullptr) {
        node.set_touched(Node::untracked);
        return false;
    }
    size_t bytes = node.get_mem_size();
    if (Node *const only_child = only_child_in_memory(node);
        only_child != nullptr && only_child->touched() == Node::untracked) {
        only_child->set_touched(node.touched());
        bytes += only_child->get_mem_size();
    }
    b->bytes += bytes;
    bytes_ += bytes;
    return true;
}

void RecentNodes::reached(Node &node)
{
    if (node.touched() != Node::untracked && node.touched() < version_) {
        discharge(node);
        charge(node);
    }
}

// Frees the nodes below `node` touched before the cutoff and returns the new
// min_child_touched() of `node`. `sm` is at the end of `node`'s path.
int64_t RecentNodes::sweep_below(Node &node, StateMachine &sm)
{
    bool const only_child = node.number_of_children() == 1;
    int64_t min = Node::never_touched;
    for (auto const [index, branch] : NodeChildrenRange(node.mask)) {
        int64_t bound = node.child_min_touched(index);
        if (bound < cutoff_) {
            std::optional<int64_t> const kept =
                node.next(index) != nullptr
                    ? sweep_child(*node.next(index), branch, sm, only_child)
                    : std::nullopt; // lowered by a find that did not attach
            if (!kept.has_value() && node.next(index) != nullptr) {
                node.move_next(index).reset();
                ++freed_;
            }
            bound = kept.value_or(Node::never_touched);
            node.set_child_min_touched(index, bound);
        }
        min = std::min(min, bound);
    }
    return min;
}

// Returns the bound of `child` as a child, after freeing what left the
// window below it, or nullopt if `child` itself left the window. `sm` is at
// the end of its parent's path.
std::optional<int64_t> RecentNodes::sweep_child(
    Node &child, unsigned char const branch, StateMachine &sm,
    bool const only_child)
{
    ++visited_;
    size_t const depth = 1 + child.path_nibbles_len();
    sm.down(branch);
    sm.down(child.path_nibble_view());
    bool const cached = sm.cache();
    std::optional<int64_t> bound;
    // Otherwise its version, and those of the nodes below it, left the
    // window.
    if (cached || child.touched() >= cutoff_ || only_child) {
        if (cached) {
            // Attached by a find, which cannot tell the position.
            untrack(child);
        }
        else if (child.touched() < cutoff_) {
            // An only child leaves with its parent, and until then counts
            // as touched now.
            discharge(child);
            charge(child);
        }
        int64_t const sub = sweep_below(child, sm);
        bound = cached ? sub : std::min(child.touched(), sub);
    }
    sm.up(depth);
    return bound;
}

int64_t RecentNodes::trim_child(
    Node::SharedPtr &child, int64_t const bound, unsigned char const branch,
    StateMachine &sm, bool const only_child)
{
    if (bound >= cutoff_) {
        return bound;
    }
    if (child == nullptr) {
        // Lowered by a find that did not attach.
        return Node::never_touched;
    }
    std::optional<int64_t> const kept =
        sweep_child(*child, branch, sm, only_child);
    if (!kept.has_value()) {
        child.reset();
        ++freed_;
    }
    return kept.value_or(Node::never_touched);
}

void RecentNodes::trim_below(Node &node, StateMachine &sm)
{
    sweep_below(node, sm);
}

void RecentNodes::end_upsert()
{
    LOG_DEBUG(
        "recent nodes trim version={} cutoff={} bytes={} visited={} freed={}",
        version_,
        cutoff_,
        bytes_,
        visited_,
        freed_);
}

MONAD_MPT_NAMESPACE_END
