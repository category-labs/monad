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
#include <category/mpt/node.hpp>
#include <category/mpt/recent_nodes.hpp>
#include <category/mpt/util.hpp>

#include <cstdint>
#include <memory>
#include <utility>

MONAD_MPT_NAMESPACE_BEGIN

// The root of a trie its owner keeps in memory, with the RecentNodes of that
// trie if the owner wants recently touched nodes kept. Db::find and
// Db::upsert take the two together, so that nodes are never tracked by the
// RecentNodes of another trie.
struct TrieRoot
{
    Node::SharedPtr root;
    // nullptr: the trie keeps no recent nodes. Behind a pointer so that it
    // stays in place when the TrieRoot moves, and so that a find, which does
    // not change the trie, can still record what it touched.
    std::unique_ptr<RecentNodes> recent_nodes;

    TrieRoot() = default;

    // `version`: of `root`, INVALID_BLOCK_NUM for the root of an empty db.
    explicit TrieRoot(
        Node::SharedPtr root_, RecentNodesConfig const &config = {},
        uint64_t const version = INVALID_BLOCK_NUM)
        : root{std::move(root_)}
        , recent_nodes{
              config.window_versions != 0
                  ? std::make_unique<RecentNodes>(
                        config, recent_nodes_version(version))
                  : nullptr}
    {
    }

    // Replaces the trie with one that shares no tracked node with it, such
    // as a root loaded from disk. `version` as for the constructor.
    void reset(Node::SharedPtr new_root, uint64_t const version)
    {
        root = std::move(new_root);
        if (recent_nodes) {
            recent_nodes->reset(recent_nodes_version(version));
        }
    }

private:
    static constexpr uint64_t
    recent_nodes_version(uint64_t const version) noexcept
    {
        return version == INVALID_BLOCK_NUM ? 0 : version;
    }
};

MONAD_MPT_NAMESPACE_END
