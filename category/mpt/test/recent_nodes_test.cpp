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

#include "test_fixtures_base.hpp"
#include "test_fixtures_gtest.hpp"

#include <category/async/detail/scope_polyfill.hpp>
#include <category/core/byte_string.hpp>
#include <category/core/hex.hpp>
#include <category/core/test_util/gtest_signal_stacktrace_printer.hpp> // NOLINT
#include <category/mpt/db.hpp>
#include <category/mpt/nibbles_view.hpp>
#include <category/mpt/node.hpp>
#include <category/mpt/ondisk_db_config.hpp>
#include <category/mpt/recent_nodes.hpp>
#include <category/mpt/state_machine.hpp>
#include <category/mpt/trie_root.hpp>
#include <category/mpt/update.hpp>

#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <initializer_list>
#include <memory>
#include <utility>
#include <vector>

using namespace ::monad;
using namespace ::monad::mpt;
using namespace ::monad::test;

namespace
{
    // The first prefix_len nibbles are in cache() and name a section, like
    // the proposal and finalized prefixes; everything below is a
    // cache_recent() position.
    class RecentMachine final : public StateMachine
    {
        size_t prefix_len_;
        size_t depth_{0};

    public:
        explicit RecentMachine(size_t const prefix_len)
            : prefix_len_{prefix_len}
        {
        }

        std::unique_ptr<StateMachine> clone() const override
        {
            return std::make_unique<RecentMachine>(*this);
        }

        void down(unsigned char) override
        {
            ++depth_;
        }

        void up(size_t const n) override
        {
            depth_ -= n;
        }

        Compute &get_compute() const override
        {
            static MerkleCompute compute{};
            return compute;
        }

        bool cache() const override
        {
            return depth_ <= prefix_len_;
        }

        bool cache_recent() const override
        {
            return depth_ > prefix_len_;
        }

        bool compact() const override
        {
            return true;
        }

        bool is_variable_length() const override
        {
            return false;
        }
    };

    auto const k1 = 0x10000000_bytes;
    auto const k2 = 0x20000000_bytes;
    auto const k3 = 0x30000000_bytes;
    auto const k11 = 0x11000000_bytes;
    auto const k12 = 0x12000000_bytes;

    // A trie with the TrieRoot its owner keeps for it.
    struct RecentDb
    {
        Db db;
        TrieRoot trie;
        Node::SharedPtr &root{trie.root};

        explicit RecentDb(
            RecentNodesConfig const &config, size_t const prefix_len = 0)
            : db{std::make_unique<RecentMachine>(prefix_len),
                 OnDiskDbConfig{
                     .fixed_history_length = MPT_TEST_HISTORY_LENGTH}}
            , trie{nullptr, config, 0}
        {
        }

        RecentDb(Db &&other, RecentNodesConfig const &config)
            : db{std::move(other)}
            , trie{nullptr, config, 0}
        {
        }

        void upsert(UpdateList &&updates, uint64_t const version)
        {
            db.upsert(trie, std::move(updates), version);
        }

        Result<NodeCursor> find(byte_string const &key, uint64_t const version)
        {
            return db.find(trie, key, version);
        }

        // The keys must outlive the call: the updates point into them.
        void write(
            uint64_t const version,
            std::initializer_list<byte_string const *> const keys)
        {
            std::vector<byte_string> values;
            std::vector<Update> storage;
            values.reserve(keys.size());
            storage.reserve(keys.size());
            UpdateList updates;
            for (byte_string const *const key : keys) {
                values.push_back(
                    *key + byte_string(1, static_cast<unsigned char>(version)));
                storage.push_back(make_update(
                    *key, values.back(), false, UpdateList{}, version));
                updates.push_front(storage.back());
            }
            upsert(std::move(updates), version);
        }

        void erase(uint64_t const version, byte_string const &key)
        {
            UpdateList updates;
            Update e = make_erase(key);
            updates.push_front(e);
            upsert(std::move(updates), version);
        }

        // Whether every node down to `key` is in memory.
        bool resident(byte_string const &key) const
        {
            NibblesView const path{key};
            Node const *node = root.get();
            unsigned i = node->path_nibbles_len();
            while (i < path.nibble_size()) {
                unsigned char const branch = path.get(i);
                if ((node->mask & (1u << branch)) == 0) {
                    return false;
                }
                Node const *const child =
                    node->next(node->to_child_index(branch)).get();
                if (child == nullptr) {
                    return false;
                }
                i += 1 + child->path_nibbles_len();
                node = child;
            }
            return true;
        }

        bool reads_back(byte_string const &key, uint64_t const version)
        {
            // The first byte may name the section the value was written in.
            auto const res = find(key, version);
            return res.has_value() && res.value().node->value().substr(
                                          1, key.size() - 1) == key.substr(1);
        }
    };

    // At version 1: `account` with one storage slot, k1, then `other` and
    // k3. `account` and `other` share their first nibble, 1. The slot's value
    // makes the storage node larger than the account's node.
    void write_accounts(
        RecentDb &t, byte_string const &account, byte_string const &other)
    {
        auto const value = 0xaa_bytes;
        byte_string const slot_value(256, 0xaa);
        UpdateList storage;
        Update s1 = make_update(k1, slot_value, false, UpdateList{}, 1);
        storage.push_front(s1);
        UpdateList updates;
        Update u1 = make_update(account, value, false, std::move(storage), 1);
        Update u2 = make_update(other, value, false, UpdateList{}, 1);
        Update u3 = make_update(k3, value, false, UpdateList{}, 1);
        updates.push_front(u1);
        updates.push_front(u2);
        updates.push_front(u3);
        t.upsert(std::move(updates), 1);
    }

    // Of the account's node and of its storage node, as write_accounts
    // writes them; `account` continues with nibble 0.
    std::pair<size_t, size_t>
    account_bytes(byte_string const &account, byte_string const &other)
    {
        RecentDb probe{{.window_versions = 100}, 1};
        write_accounts(probe, account, other);
        Node const &branch = *probe.root->next(probe.root->to_child_index(1));
        Node const &leaf = *branch.next(branch.to_child_index(0));
        return {leaf.get_mem_size(), leaf.next(0)->get_mem_size()};
    }

    void write_slot(
        RecentDb &t, uint64_t const version, byte_string const &account,
        byte_string const &slot)
    {
        auto const value = 0xaa_bytes;
        UpdateList storage;
        Update s = make_update(slot, value, false, UpdateList{}, version);
        storage.push_front(s);
        UpdateList updates;
        Update a =
            make_update(account, value, false, std::move(storage), version);
        updates.push_front(a);
        t.upsert(std::move(updates), version);
    }

    // Of a leaf the tests write; all of them are the same size.
    size_t leaf_bytes()
    {
        RecentDb probe{{.window_versions = 100}};
        probe.write(1, {&k1, &k2});
        return probe.root->next(probe.root->to_child_index(1))->get_mem_size();
    }
}

TEST(RecentNodes, disabled_frees_written_nodes)
{
    RecentDb t{{}};
    t.write(1, {&k1, &k2});
    EXPECT_FALSE(t.resident(k1));
    EXPECT_FALSE(t.resident(k2));
}

TEST(RecentNodes, keeps_written_nodes_for_the_window)
{
    RecentDb t{{.window_versions = 4}};
    t.write(1, {&k1, &k2});
    for (uint64_t v = 2; v <= 4; ++v) {
        t.write(v, {&k3});
    }
    EXPECT_TRUE(t.resident(k1));
    EXPECT_TRUE(t.resident(k2));

    t.write(5, {&k3});
    EXPECT_FALSE(t.resident(k1));
    EXPECT_FALSE(t.resident(k2));
    EXPECT_TRUE(t.resident(k3));
    EXPECT_TRUE(t.reads_back(k1, 5));
    EXPECT_TRUE(t.reads_back(k2, 5));
}

TEST(RecentNodes, rewritten_node_stays_for_its_later_version)
{
    RecentDb t{{.window_versions = 2}};
    t.write(1, {&k1});
    t.write(2, {&k1});
    t.write(3, {&k3});
    EXPECT_TRUE(t.resident(k1));

    t.write(4, {&k3});
    EXPECT_FALSE(t.resident(k1));
    EXPECT_TRUE(t.reads_back(k1, 4));
}

TEST(RecentNodes, old_sibling_under_rewritten_parent_leaves_on_time)
{
    RecentDb t{{.window_versions = 2}};
    t.write(1, {&k11, &k12});
    t.write(2, {&k11});
    t.write(3, {&k11});
    EXPECT_FALSE(t.resident(k12));
    EXPECT_TRUE(t.resident(k11));
    EXPECT_TRUE(t.reads_back(k12, 3));
}

TEST(RecentNodes, evicts_nodes_a_find_attached)
{
    RecentDb t{{.window_versions = 2}};
    t.write(1, {&k1, &k2});
    t.write(2, {&k3});
    t.write(3, {&k3});
    ASSERT_FALSE(t.resident(k1));
    ASSERT_TRUE(t.reads_back(k1, 3));
    EXPECT_TRUE(t.resident(k1));

    t.write(4, {&k3});
    EXPECT_TRUE(t.resident(k1));
    t.write(5, {&k3});
    EXPECT_FALSE(t.resident(k1));
    EXPECT_TRUE(t.resident(k3));
}

// k11 is moved below a new branch when k12 splits its path.
TEST(RecentNodes, node_moved_by_a_split_stays_for_its_version)
{
    RecentDb t{{.window_versions = 4}};
    t.write(1, {&k11, &k3});
    t.write(2, {&k12});
    EXPECT_TRUE(t.resident(k11));
    EXPECT_TRUE(t.resident(k12));

    for (uint64_t v = 3; v <= 5; ++v) {
        t.write(v, {&k3});
    }
    EXPECT_FALSE(t.resident(k11));
    EXPECT_TRUE(t.resident(k12));
    EXPECT_TRUE(t.reads_back(k11, 5));
}

// After a reopen, writing k12 at version 1 again reads k11 from disk and
// moves it below a new branch in cache().
TEST(RecentNodes, node_a_split_moves_after_a_reopen_leaves_on_time)
{
    std::filesystem::path const dbname = create_temp_file(8);
    auto const unfile =
        make_scope_exit([&]() noexcept { std::filesystem::remove(dbname); });
    OnDiskDbConfig config{
        .dbname_path = dbname, .fixed_history_length = MPT_TEST_HISTORY_LENGTH};
    RecentNodesConfig const recent{.window_versions = 2};
    {
        RecentDb before{Db{std::make_unique<RecentMachine>(1), config}, recent};
        before.write(1, {&k11, &k3});
    }
    config.append = true;
    RecentDb t{Db{std::make_unique<RecentMachine>(1), config}, recent};
    t.root = t.db.load_root_for_version(1);
    t.write(1, {&k12});
    t.write(2, {&k3});
    t.write(3, {&k3});
    EXPECT_FALSE(t.resident(k11));
    EXPECT_TRUE(t.reads_back(k11, 3));
}

// A find of k12 loads k11 and misses inside its path; writing k12 then splits
// that path below a new branch in cache(). The moved k11 keeps the version
// the find touched it at.
TEST(RecentNodes, node_a_missed_find_loaded_leaves_on_time_after_a_split)
{
    RecentDb t{{.window_versions = 2}, 1};
    t.write(1, {&k11, &k3});
    t.write(2, {&k3});
    t.write(3, {&k3});
    ASSERT_FALSE(t.resident(k11));
    ASSERT_FALSE(t.reads_back(k12, 3));
    ASSERT_TRUE(t.resident(k11));

    t.write(4, {&k12});
    EXPECT_TRUE(t.resident(k11));
    t.write(5, {&k3});
    EXPECT_FALSE(t.resident(k11));
    EXPECT_TRUE(t.resident(k12));
    EXPECT_TRUE(t.reads_back(k11, 5));
}

// Erasing k12 merges k11 into the slot of their branch, which is in
// cache(). Writing k12 again splits it below a new branch in cache().
TEST(RecentNodes, merged_node_a_split_moves_leaves_on_time)
{
    RecentDb t{{.window_versions = 2}, 1};
    t.write(1, {&k11, &k12, &k3});
    t.write(2, {&k3});
    t.write(3, {&k12});
    t.erase(4, k12);
    ASSERT_TRUE(t.resident(k11));
    t.write(5, {&k12});
    t.write(6, {&k3});
    t.write(7, {&k3});
    EXPECT_FALSE(t.resident(k11));
    EXPECT_TRUE(t.reads_back(k11, 7));
}

// k11's leaf, the account's only storage node, stays in memory as an only
// child. Writing k12 splits its path below a new branch outside cache(),
// which is in turn the account's only child.
TEST(RecentNodes, only_storage_node_a_split_moves_leaves_on_time)
{
    RecentDb t{{.window_versions = 2}, 1};
    auto const account = 0x10_bytes;
    auto const slot11 = account + k11;
    auto const slot12 = account + k12;
    t.write(1, {&k3});
    write_slot(t, 1, account, k11);
    t.write(2, {&account});
    t.write(3, {&account});
    ASSERT_TRUE(t.resident(slot11));
    write_slot(t, 4, account, k12);
    ASSERT_TRUE(t.resident(slot12));
    t.write(5, {&account});
    t.write(6, {&account});
    EXPECT_FALSE(t.resident(slot11));
    EXPECT_TRUE(t.find(slot11, 6).has_value());
}

// The find attaches k11 below their branch, in cache(), after nothing
// below it was left to free.
TEST(RecentNodes, node_a_find_attaches_below_a_cached_branch_leaves_on_time)
{
    RecentDb t{{.window_versions = 2}, 1};
    t.write(1, {&k11, &k12, &k3});
    t.write(2, {&k3});
    t.write(3, {&k3});
    ASSERT_FALSE(t.resident(k11));
    ASSERT_FALSE(t.resident(k12));
    ASSERT_TRUE(t.reads_back(k11, 3));
    ASSERT_TRUE(t.resident(k11));

    t.write(4, {&k3});
    EXPECT_TRUE(t.resident(k11));
    t.write(5, {&k3});
    EXPECT_FALSE(t.resident(k11));
    EXPECT_TRUE(t.reads_back(k11, 5));
}

// a1 has an empty path, so a cursor at it has prefix_index 0. A find that
// starts below the root is passed no RecentNodes: it attaches as on a trie
// without one, and the node leaves with the tracked node above it.
TEST(RecentNodes, find_from_a_subtrie_attaches_an_untracked_node)
{
    RecentDb t{{.window_versions = 2}};
    auto const a1 = 0x10_bytes;
    auto const a2 = 0x11_bytes;
    auto const value = 0xaa_bytes;
    {
        UpdateList storage;
        Update s1 = make_update(k1, value, false, UpdateList{}, 1);
        storage.push_front(s1);
        UpdateList accounts;
        Update u1 = make_update(a1, value, false, std::move(storage), 1);
        Update u2 = make_update(a2, value, false, UpdateList{}, 1);
        accounts.push_front(u1);
        accounts.push_front(u2);
        t.upsert(std::move(accounts), 1);
    }
    t.write(2, {&k3});
    t.write(3, {&k3});
    ASSERT_FALSE(t.resident(a1));

    auto const account = t.find(a1, 3);
    ASSERT_TRUE(account.has_value());
    ASSERT_EQ(account.value().prefix_index, 0);
    uint64_t const bytes = t.trie.recent_nodes->bytes();
    ASSERT_TRUE(t.db.find(account.value(), k1, 3).has_value());
    Node const &node = *account.value().node;
    Node::SharedPtr const &slot = node.next(node.to_child_index(1));
    ASSERT_NE(slot, nullptr);
    EXPECT_EQ(slot->touched(), Node::untracked);
    EXPECT_EQ(t.trie.recent_nodes->bytes(), bytes);

    t.write(4, {&k3});
    t.write(5, {&k3});
    EXPECT_FALSE(t.resident(a1));
}

// Each timeline's trie has its own owner, and so its own RecentNodes.
TEST(RecentNodes, secondary_timeline_keeps_its_own_window)
{
    RecentDb t{{.window_versions = 4}};
    t.write(1, {&k3});
    RecentDb s{
        t.db.activate_secondary_timeline(std::make_unique<RecentMachine>(0)),
        {.window_versions = 2}};
    s.write(1, {&k1, &k2});
    EXPECT_TRUE(s.resident(k1));
    t.write(2, {&k3});
    s.write(2, {&k3});
    EXPECT_TRUE(s.resident(k1));
    t.write(3, {&k3});
    s.write(3, {&k3});
    EXPECT_FALSE(s.resident(k1));
    EXPECT_TRUE(t.resident(k3));
    ASSERT_TRUE(s.reads_back(k1, 3));
    EXPECT_TRUE(s.resident(k1));
}

// On a trie whose owner keeps no RecentNodes, written nodes are freed and
// nodes a find loads stay.
TEST(RecentNodes, trie_without_recent_nodes_keeps_what_finds_attach)
{
    RecentDb t{{.window_versions = 2}};
    UpdateList updates;
    auto const value = 0xaa_bytes;
    Update u1 = make_update(k1, value, false, UpdateList{}, 1);
    Update u2 = make_update(k2, value, false, UpdateList{}, 1);
    updates.push_front(u1);
    updates.push_front(u2);
    t.root = t.db.upsert(std::move(t.root), std::move(updates), 1);
    EXPECT_FALSE(t.resident(k1));
    ASSERT_TRUE(t.db.find(t.root, k1, 1).has_value());
    EXPECT_TRUE(t.resident(k1));
    EXPECT_EQ(t.trie.recent_nodes->bytes(), 0);
}

// A node finds keep reaching stays counted, at the version of the last find.
TEST(RecentNodes, bytes_follow_a_node_that_finds_refresh)
{
    RecentDb t{{.window_versions = 2}};
    t.write(1, {&k1, &k2});
    uint64_t const both = t.trie.recent_nodes->bytes();
    EXPECT_EQ(both, 2 * leaf_bytes());
    for (uint64_t v = 2; v <= 6; ++v) {
        t.write(v, {});
        ASSERT_TRUE(t.reads_back(k1, v));
    }
    EXPECT_TRUE(t.resident(k1));
    EXPECT_FALSE(t.resident(k2));
    EXPECT_EQ(t.trie.recent_nodes->bytes(), leaf_bytes());
}

// Each version's copy of a node written again and again replaces the last.
TEST(RecentNodes, rewritten_node_counts_once)
{
    RecentDb t{{.window_versions = 8}};
    for (uint64_t v = 1; v <= 5; ++v) {
        t.write(v, {&k1, &k2});
    }
    EXPECT_EQ(t.trie.recent_nodes->bytes(), 2 * leaf_bytes());
}

// After a reopen, a find loads the branch above k11, which is in cache(),
// along with k11. The branch stays and stops counting once the window has
// passed.
TEST(RecentNodes, node_a_find_attaches_inside_cache_stops_counting)
{
    std::filesystem::path const dbname = create_temp_file(8);
    auto const unfile =
        make_scope_exit([&]() noexcept { std::filesystem::remove(dbname); });
    OnDiskDbConfig config{
        .dbname_path = dbname, .fixed_history_length = MPT_TEST_HISTORY_LENGTH};
    RecentNodesConfig const recent{.window_versions = 2};
    {
        RecentDb before{Db{std::make_unique<RecentMachine>(1), config}, recent};
        before.write(1, {&k11, &k12, &k3});
    }
    config.append = true;
    RecentDb t{Db{std::make_unique<RecentMachine>(1), config}, recent};
    t.trie.reset(t.db.load_root_for_version(1), 1);
    ASSERT_TRUE(t.reads_back(k11, 1));
    ASSERT_TRUE(t.resident(k11));
    EXPECT_GT(t.trie.recent_nodes->bytes(), leaf_bytes());

    t.write(2, {&k3});
    t.write(3, {&k3});
    EXPECT_FALSE(t.resident(k11));
    Node::SharedPtr const &branch = t.root->next(t.root->to_child_index(1));
    ASSERT_NE(branch, nullptr);
    EXPECT_EQ(branch->touched(), Node::untracked);
    EXPECT_EQ(t.trie.recent_nodes->bytes(), leaf_bytes());
}

// Each leaf's path starts inside cache() and ends below it.
TEST(RecentNodes, node_crossing_out_of_cache_leaves_on_time)
{
    RecentDb t{{.window_versions = 2}, 2};
    auto const x = 0x00100000_bytes;
    auto const y = 0x10100000_bytes;
    t.write(1, {&x, &y});
    t.write(2, {&y});
    t.write(3, {&y});
    EXPECT_FALSE(t.resident(x));
    EXPECT_TRUE(t.resident(y));
    EXPECT_TRUE(t.reads_back(x, 3));
}

// A find of z loads x, whose path crosses out of cache(), and misses inside
// x's path.
TEST(RecentNodes, crossing_node_a_missed_find_loaded_leaves_on_time)
{
    RecentDb t{{.window_versions = 2}, 2};
    auto const x = 0x00100000_bytes;
    auto const y = 0x10300000_bytes;
    auto const z = 0x00200000_bytes;
    t.write(1, {&x, &y});
    t.write(2, {&y});
    t.write(3, {&y});
    ASSERT_FALSE(t.resident(x));
    ASSERT_FALSE(t.find(z, 3).has_value());
    ASSERT_TRUE(t.resident(x));

    t.write(4, {&y});
    t.write(5, {&y});
    EXPECT_FALSE(t.resident(x));
}

// A find that ends inside cache() loads x, whose path crosses out of it.
TEST(RecentNodes, crossing_node_a_find_inside_cache_loaded_leaves)
{
    RecentDb t{{.window_versions = 2}, 2};
    auto const x = 0x00100000_bytes;
    auto const w = 0x20_bytes;
    auto const prefix = 0x00_bytes;
    t.write(1, {&x, &w});
    t.write(2, {&w});
    t.write(3, {&w});
    ASSERT_FALSE(t.resident(x));
    ASSERT_FALSE(t.find(prefix, 3).has_value());
    ASSERT_TRUE(t.resident(x));

    t.write(4, {&w});
    t.write(5, {&w});
    EXPECT_FALSE(t.resident(x));
}

// Execution writes each block under a new proposal prefix, which copy_trie
// makes share the previous proposal's subtrie.
TEST(RecentNodes, nodes_follow_the_subtrie_to_a_new_prefix)
{
    RecentDb t{{.window_versions = 2}, 2};
    auto const p1 = 0x01_bytes;
    auto const p2 = 0x02_bytes;
    auto const p3 = 0x03_bytes;
    auto const p1k1 = p1 + k1;
    auto const p1k2 = p1 + k2;
    auto const p2k2 = p2 + k2;
    auto const p3k3 = p3 + k3;
    auto const p3k1 = p3 + k1;
    auto const p3k2 = p3 + k2;

    t.write(1, {&p1k1, &p1k2});
    t.root = t.db.copy_trie(
        t.root, NibblesView{p1}, nullptr, NibblesView{p2}, 2, false);
    t.write(2, {&p2k2});
    t.root = t.db.copy_trie(
        t.root, NibblesView{p2}, nullptr, NibblesView{p3}, 3, false);
    ASSERT_TRUE(t.resident(p3k1));
    t.write(3, {&p3k3});
    EXPECT_FALSE(t.resident(p3k1));
    EXPECT_TRUE(t.resident(p3k2));
    EXPECT_TRUE(t.resident(p3k3));
    EXPECT_TRUE(t.reads_back(p3k1, 3));
}

// copy_trie places a copy of section c's root, sharing its in-memory leaves,
// two levels below the root, under a branch whose sections hold nothing left
// to free.
TEST(RecentNodes, subtrie_copy_trie_shares_leaves_on_time)
{
    RecentDb t{{.window_versions = 2}, 4};
    auto const a = 0x0000_bytes;
    auto const b = 0x0010_bytes;
    auto const c = 0x1000_bytes;
    auto const d = 0x0001_bytes;
    auto const ak1 = a + k1;
    auto const bk1 = b + k1;
    auto const ck1 = c + k1;
    auto const ck2 = c + k2;
    auto const dk1 = d + k1;
    t.write(1, {&ak1, &bk1});
    t.write(2, {&ck1, &ck2});
    t.write(3, {&ck2});
    ASSERT_FALSE(t.resident(ak1));
    ASSERT_FALSE(t.resident(bk1));
    t.root = t.db.copy_trie(
        t.root, NibblesView{c}, t.root, NibblesView{d}, 3, false);
    ASSERT_TRUE(t.resident(dk1));

    t.write(4, {&ck2});
    EXPECT_FALSE(t.resident(ck1));
    EXPECT_FALSE(t.resident(dk1));
    EXPECT_TRUE(t.find(dk1, 4).has_value());
}

// Like a snapshot load, which writes all its batches at one version.
TEST(RecentNodes, byte_bound_holds_across_upserts_at_one_version)
{
    RecentDb t{
        {.window_versions = 4, .max_bytes = leaf_bytes() + leaf_bytes() / 2}};
    t.write(1, {&k1});
    t.write(1, {&k2});
    EXPECT_TRUE(t.resident(k1));
    EXPECT_FALSE(t.resident(k2));
    EXPECT_TRUE(t.reads_back(k2, 1));
}

// An account-only write reads the account's only storage node back, and
// keeping the account keeps that node too.
TEST(RecentNodes, byte_bound_counts_the_only_child_a_kept_leaf_holds)
{
    auto const account = 0x10_bytes;
    auto const other = 0x11_bytes;
    auto const [account_size, slot_size] = account_bytes(account, other);
    RecentDb t{
        {.window_versions = 2, .max_bytes = account_size + slot_size / 2}, 1};
    write_accounts(t, account, other);
    t.write(2, {&k3});
    t.write(3, {&k3});
    ASSERT_FALSE(t.resident(account));

    t.write(4, {&account});
    EXPECT_FALSE(t.resident(account));
}

// The account and its only storage node are in memory, by a find, when the
// account is written again.
TEST(RecentNodes, byte_bound_counts_a_resident_only_child_on_a_rewrite)
{
    auto const account = 0x10_bytes;
    auto const other = 0x11_bytes;
    auto const [account_size, slot_size] = account_bytes(account, other);
    RecentDb t{
        {.window_versions = 2, .max_bytes = account_size + slot_size / 2}, 1};
    write_accounts(t, account, other);
    t.write(2, {&k3});
    t.write(3, {&k3});
    ASSERT_FALSE(t.resident(account));
    auto const slot = account + k1;
    ASSERT_TRUE(t.find(slot, 3).has_value());
    ASSERT_TRUE(t.resident(slot));

    t.write(4, {&account});
    EXPECT_FALSE(t.resident(account));
}

// `sibling` splits the account's path below a new branch outside cache(),
// which moves the account with its only storage node. A find loads both and
// a second find keeps them past the version charged for them; the version of
// the split already holds k2 and k3.
TEST(RecentNodes, byte_bound_counts_the_only_child_of_a_moved_leaf)
{
    auto const account = 0x1000_bytes;
    auto const other = 0x1100_bytes;
    auto const sibling = 0x1010_bytes;
    auto const [account_size, slot_size] = account_bytes(account, other);
    RecentDb t{
        {.window_versions = 4,
         .max_bytes = account_size + slot_size + leaf_bytes() - 1},
        1};
    write_accounts(t, account, other);
    for (uint64_t v = 2; v <= 5; ++v) {
        t.write(v, {});
    }
    ASSERT_FALSE(t.resident(account));
    auto const slot = account + k1;
    ASSERT_TRUE(t.find(slot, 5).has_value());
    t.write(6, {});
    t.write(7, {});
    ASSERT_TRUE(t.find(slot, 7).has_value());
    t.write(8, {});
    t.write(9, {});
    ASSERT_TRUE(t.resident(slot));

    t.write(10, {&k2, &k3});
    t.write(10, {&sibling});
    EXPECT_FALSE(t.resident(account));
}

// Finds attach over the bound, and what they attach counts towards it.
TEST(RecentNodes, byte_bound_counts_what_finds_attach)
{
    RecentDb t{{.window_versions = 4, .max_bytes = leaf_bytes() / 2}};
    t.write(1, {&k1, &k2});
    ASSERT_FALSE(t.resident(k1));
    ASSERT_TRUE(t.reads_back(k1, 1));
    EXPECT_TRUE(t.resident(k1));

    t.write(2, {&k3});
    EXPECT_FALSE(t.resident(k1));
    EXPECT_TRUE(t.reads_back(k1, 2));
}

TEST(RecentNodes, byte_bound_evicts_oldest_first)
{
    RecentDb t{
        {.window_versions = 3,
         .max_bytes = 2 * leaf_bytes() + leaf_bytes() / 2}};
    t.write(1, {&k1});
    t.write(2, {&k2});
    EXPECT_TRUE(t.resident(k1));
    EXPECT_TRUE(t.resident(k2));
    // The bound is applied when an upsert starts, so what this one keeps
    // goes over it until the next.
    t.write(3, {&k3});
    EXPECT_TRUE(t.resident(k1));
    t.write(3, {});
    EXPECT_FALSE(t.resident(k1));
    EXPECT_TRUE(t.resident(k2));
    EXPECT_TRUE(t.resident(k3));
    EXPECT_TRUE(t.reads_back(k1, 3));
}
