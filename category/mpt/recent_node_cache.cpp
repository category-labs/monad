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

#include <category/mpt/recent_node_cache.hpp>

#include <category/core/assert.h>
#include <category/core/log.hpp>
#include <category/core/util/stopwatch.hpp>
#include <category/mpt/config.hpp>
#include <category/mpt/nibbles_view.hpp>
#include <category/mpt/node.hpp>
#include <category/mpt/state_machine.hpp>

#include <algorithm>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <memory>
#include <vector>

MONAD_MPT_NAMESPACE_BEGIN

namespace
{
    class Sweep
    {
        StateMachine &sm_;
        int64_t const cutoff_;
        int64_t const version_;
        std::vector<Node::SharedPtr> &freed_;

    public:
        uint64_t visited{0};

        Sweep(
            StateMachine &sm, int64_t const cutoff, int64_t const version,
            std::vector<Node::SharedPtr> &freed)
            : sm_{sm}
            , cutoff_{cutoff}
            , version_{version}
            , freed_{freed}
        {
        }

        // Frees the nodes below `node` touched before the cutoff and returns
        // the new min_child_touched() of `node`. sm_ is at the end of
        // `node`'s path.
        int64_t below(Node &node)
        {
            int64_t min = Node::never_touched;
            bool const only_child = node.number_of_children() == 1;
            for (auto const [index, branch] : NodeChildrenRange(node.mask)) {
                int64_t bound = node.child_min_touched(index);
                if (bound < cutoff_) {
                    Node *const child = node.next(index).get();
                    if (child != nullptr) {
                        bound = visit(node, index, branch, *child, only_child);
                    }
                    else {
                        // Lowered by a find that did not attach.
                        bound = Node::never_touched;
                        node.set_child_min_touched(index, bound);
                    }
                }
                min = std::min(min, bound);
            }
            return min;
        }

    private:
        int64_t visit(
            Node &parent, unsigned const index, unsigned char const branch,
            Node &child, bool const only_child)
        {
            ++visited;
            size_t const depth = 1 + child.path_nibbles_len();
            sm_.down(branch);
            sm_.down(child.path_nibble_view());
            bool const cached = sm_.cache();
            int64_t bound = Node::never_touched;
            if (!cached && child.touched() < cutoff_ && !only_child) {
                freed_.push_back(parent.move_next(index));
            }
            else {
                // Upsert keeps an only child whatever its position: it leaves
                // with its parent, and until then counts as touched now.
                if (!cached && child.touched() < cutoff_) {
                    child.set_touched(version_);
                }
                int64_t const sub = below(child);
                bound = cached ? sub : std::min(child.touched(), sub);
                parent.set_child_min_touched(index, bound);
            }
            sm_.up(depth);
            return bound;
        }
    };
}

void RecentNodeCache::configure(
    RecentNodeCacheConfig const &config, uint64_t const latest_version)
{
    MONAD_ASSERT(
        latest_version <=
        static_cast<uint64_t>(std::numeric_limits<int64_t>::max()));
    config_ = config;
    version_ = static_cast<int64_t>(latest_version);
    charged_.clear();
    charged_bytes_ = 0;
}

void RecentNodeCache::begin_upsert(uint64_t const version)
{
    if (!enabled()) {
        return;
    }
    MONAD_ASSERT(
        version <= static_cast<uint64_t>(std::numeric_limits<int64_t>::max()));
    version_ = static_cast<int64_t>(version);
}

RecentNodeCache::Charged &RecentNodeCache::current()
{
    if (charged_.empty() || charged_.back().version != version_) {
        charged_.push_back({.version = version_, .bytes = 0});
    }
    return charged_.back();
}

bool RecentNodeCache::in_window(int64_t const touched) const noexcept
{
    return touched > version_ - static_cast<int64_t>(std::min<uint64_t>(
                                    config_.window_versions,
                                    static_cast<uint64_t>(version_)));
}

bool RecentNodeCache::keep(size_t const bytes)
{
    if (!enabled() || current().bytes + bytes > config_.max_bytes) {
        return false;
    }
    charge(bytes);
    return true;
}

void RecentNodeCache::charge(size_t const bytes)
{
    current().bytes += bytes;
    charged_bytes_ += bytes;
}

void RecentNodeCache::sweep(
    Node &root, StateMachine const &sm, int64_t const cutoff)
{
    Stopwatch<std::chrono::microseconds> const timer;
    std::vector<Node::SharedPtr> freed;
    std::unique_ptr<StateMachine> const walker_sm = sm.clone();
    Sweep sweep{*walker_sm, cutoff, version_, freed};
    NibblesView const path = root.path_nibble_view();
    walker_sm->down(path);
    sweep.below(root);
    walker_sm->up(path.nibble_size());
    size_t const evicted = freed.size();
    freed.clear();
    LOG_DEBUG(
        "recent nodes sweep version={} cutoff={} visited={} freed={} us={}",
        version_,
        cutoff,
        sweep.visited,
        evicted,
        timer.elapsed().count());
}

void RecentNodeCache::after_upsert(
    Node &root, StateMachine const &sm, uint64_t const version)
{
    if (!enabled()) {
        return;
    }
    MONAD_ASSERT(static_cast<int64_t>(version) == version_);
    // A node touched at version w serves the upserts of the next
    // window_versions versions.
    int64_t cutoff = version_ - static_cast<int64_t>(std::min<uint64_t>(
                                    config_.window_versions - 1,
                                    static_cast<uint64_t>(version_)));
    auto const leave = [&] {
        charged_bytes_ -= charged_.front().bytes;
        charged_.pop_front();
    };
    while (!charged_.empty() && charged_.front().version < cutoff) {
        leave();
    }
    while (charged_bytes_ > config_.max_bytes && !charged_.empty() &&
           charged_.front().version < version_) {
        cutoff = std::max(cutoff, charged_.front().version + 1);
        leave();
    }
    sweep(root, sm, cutoff);
}

MONAD_MPT_NAMESPACE_END
