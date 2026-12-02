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

#include <category/async/config.hpp>
#include <category/async/io.hpp>
#include <category/async/storage_pool.hpp>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/io/buffers.hpp>
#include <category/core/io/ring.hpp>
#include <category/core/small_prng.hpp>
#include <category/core/test_util/gtest_signal_stacktrace_printer.hpp> // NOLINT
#include <category/mpt/config.hpp>
#include <category/mpt/db.hpp>
#include <category/mpt/detail/timeline.hpp>
#include <category/mpt/node.hpp>
#include <category/mpt/node_cursor.hpp>
#include <category/mpt/ondisk_db_config.hpp>
#include <category/mpt/trie.hpp>
#include <category/mpt/update.hpp>
#include <category/mpt/util.hpp>

#include <gtest/gtest.h>

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <functional>
#include <memory>
#include <optional>
#include <utility>
#include <vector>

using namespace MONAD_ASYNC_NAMESPACE;
using namespace MONAD_MPT_NAMESPACE;
using namespace monad::test;

namespace monad::mpt::test
{
    struct DbAccessor
    {
        // The worker only touches the aux while serving a request; tests
        // write to it between requests.
        static UpdateAux &aux(Db &db)
        {
            return db.aux();
        }
    };
}

namespace
{
    constexpr auto tid = timeline_id::primary;

    compact_offset_pair recorded_offsets(Node const &root)
    {
        return compact_offset_pair::deserialize(root.value());
    }

    unsigned children_below(Node const &node, compact_offset_pair const target)
    {
        unsigned n = 0;
        for (unsigned i = 0; i < node.number_of_children(); ++i) {
            n += node.min_offsets(i).any_below(target) ? 1 : 0;
        }
        return n;
    }

    // What a read of the tree under a root depends on in memory: each cached
    // node's child offsets and cached children.
    struct InMemoryTree
    {
        struct Entry
        {
            Node::SharedPtr node;
            std::vector<chunk_offset_t> offsets;
            std::vector<Node *> cached;
        };

        std::vector<Entry> entries;

        explicit InMemoryTree(Node::SharedPtr const &root)
        {
            add(root);
        }

        void add(Node::SharedPtr const &node)
        {
            auto &entry = entries.emplace_back(
                Entry{.node = node, .offsets = {}, .cached = {}});
            for (unsigned i = 0; i < node->number_of_children(); ++i) {
                entry.offsets.push_back(node->fnext(i));
                entry.cached.push_back(node->next(i).get());
            }
            for (unsigned i = 0; i < node->number_of_children(); ++i) {
                if (auto const &child = node->next(i)) {
                    add(child);
                }
            }
        }

        // Reads may cache more children, but nothing they rely on changes.
        void expect_unchanged() const
        {
            for (auto const &entry : entries) {
                for (unsigned i = 0; i < entry.offsets.size(); ++i) {
                    EXPECT_EQ(entry.node->fnext(i), entry.offsets[i]);
                    if (entry.cached[i] != nullptr) {
                        EXPECT_EQ(entry.node->next(i).get(), entry.cached[i]);
                    }
                }
            }
        }
    };

    monad::byte_string random_key(monad::small_prng &rand)
    {
        monad::byte_string key(32, 0);
        for (size_t i = 0; i < key.size(); i += 4) {
            auto const r = rand();
            std::memcpy(key.data() + i, &r, 4);
        }
        return key;
    }

    struct DeferredCompactionTest : public ::testing::Test
    {
        static constexpr uint32_t max_lag = 4;

        storage_pool pool{[] {
            storage_pool::creation_flags flags;
            flags.chunk_capacity = static_cast<uint32_t>(
                std::countr_zero(AsyncIO::MONAD_IO_BUFFERS_WRITE_SIZE));
            return storage_pool{
                use_anonymous_sized_inode_tag{}, 4ULL << 30, flags};
        }()};
        monad::io::Ring read_ring{monad::io::RingConfig{64}};
        monad::io::Ring write_ring{monad::io::RingConfig{4}};
        monad::io::Buffers buffers{
            monad::io::make_buffers_for_segregated_read_write(
                read_ring, write_ring, 64, 4,
                AsyncIO::MONAD_IO_BUFFERS_READ_SIZE,
                AsyncIO::MONAD_IO_BUFFERS_WRITE_SIZE)};
        AsyncIO io{pool, buffers};
        StateMachineAlwaysMerkle sm;
        UpdateAux aux;
        Node::SharedPtr root;
        uint64_t version{0};
        std::vector<monad::byte_string> keys;
        monad::small_prng rand;

        explicit DeferredCompactionTest(uint64_t const history_length = 1000)
            : aux{io, history_length}
        {
            aux.enable_deferred_compaction(max_lag);
        }

        void commit(size_t const nkeys)
        {
            std::vector<Update> updates;
            updates.reserve(nkeys);
            UpdateList ls;
            for (size_t i = 0; i < nkeys; ++i) {
                keys.push_back(random_key(rand));
                updates.push_back(make_update(keys.back(), keys.back()));
                ls.push_front(updates.back());
            }
            root = aux.do_update(
                std::move(root),
                sm,
                std::move(ls),
                version++,
                /*compaction=*/true,
                /*can_write_to_fast=*/true,
                /*write_root=*/true,
                tid);
        }

        compact_virtual_chunk_offset_t fast_writer_offset() const
        {
            return aux.physical_to_virtual(
                aux.node_writer_fast->sender().offset());
        }

        CompactionPassResult pass(
            uint32_t const yield_after = 0,
            std::function<void()> const *const serve_reads = nullptr)
        {
            aux.yield_compaction_pass_after_unit_testing_only(yield_after);
            auto result = aux.compaction_pass(
                root,
                aux.metadata_ctx().db_history_max_version(tid),
                sm,
                tid,
                serve_reads);
            root = result.root;
            return result;
        }

        void expect_key_in(
            Node::SharedPtr const &tree, monad::byte_string const &key) const
        {
            auto const [cursor, res] =
                find_blocking(aux, NodeCursor{tree}, key, version - 1, tid);
            ASSERT_EQ(res, find_result::success);
            EXPECT_EQ(cursor.node->value(), key);
        }

        void set_target_fast(compact_virtual_chunk_offset_t const fast)
        {
            aux.tl(tid).compact_target = {fast, MIN_COMPACT_VIRTUAL_OFFSET};
        }

        // The invariant that freeing relies on.
        void expect_recorded_offsets_are_a_lower_bound() const
        {
            ASSERT_TRUE(root);
            EXPECT_FALSE(
                calc_min_offsets(*root).any_below(recorded_offsets(*root)));
        }

        void expect_key(monad::byte_string const &key) const
        {
            expect_key_in(root, key);
        }

        void expect_all_keys() const
        {
            for (auto const &key : keys) {
                expect_key(key);
            }
        }

        void expect_some_keys(size_t const n)
        {
            for (size_t i = 0; i < n; ++i) {
                expect_key(keys[rand() % keys.size()]);
            }
        }

        Node::SharedPtr latest_root_on_disk() const
        {
            auto const latest = aux.metadata_ctx().db_history_max_version(tid);
            return read_node_blocking(
                aux,
                aux.metadata_ctx().get_root_offset_at_version(latest, tid),
                latest,
                tid);
        }
    };

    struct DeferredCompactionShortHistoryTest : public DeferredCompactionTest
    {
        DeferredCompactionShortHistoryTest()
            : DeferredCompactionTest{8}
        {
        }
    };
}

TEST_F(DeferredCompactionTest, commits_leave_compaction_to_passes)
{
    for (int i = 0; i < 10; ++i) {
        commit(200);
    }
    auto const target = fast_writer_offset();
    set_target_fast(target);
    auto const before = recorded_offsets(*root);
    ASSERT_LT(before.fast, target);

    for (uint32_t i = 1; i <= max_lag; ++i) {
        commit(200);
        EXPECT_EQ(aux.tl(tid).versions_behind_target, i);
        EXPECT_LT(recorded_offsets(*root).fast, target);
        EXPECT_EQ(aux.last_upsert_stats().compacted_nodes_in_fast, 0u);
        expect_recorded_offsets_are_a_lower_bound();
    }

    auto const recorded_by_commit = recorded_offsets(*root);
    auto const result = pass();
    EXPECT_TRUE(result.reached_target);
    EXPECT_GT(aux.last_upsert_stats().compacted_nodes_in_fast, 0u);
    EXPECT_GT(aux.last_upsert_stats().nreads_compaction, 0u);
    EXPECT_GE(calc_min_offsets(*root).fast, target);
    EXPECT_EQ(recorded_offsets(*root), recorded_by_commit);
    EXPECT_EQ(aux.tl(tid).versions_behind_target, 0u);
    EXPECT_EQ(
        recorded_offsets(*latest_root_on_disk()), recorded_offsets(*root));
    expect_all_keys();

    auto const again = pass();
    EXPECT_TRUE(again.reached_target);
    EXPECT_EQ(again.root, root);

    // The next version records what the pass reached.
    commit(200);
    EXPECT_GE(recorded_offsets(*root).fast, target);
    expect_recorded_offsets_are_a_lower_bound();
}

TEST_F(DeferredCompactionTest, lagging_commits_compact_one_step_each)
{
    for (int i = 0; i < 10; ++i) {
        commit(200);
    }
    constexpr uint32_t step = 2;
    aux.set_compaction_step_unit_testing_only(step);

    for (uint32_t i = 1; i <= max_lag; ++i) {
        commit(200);
        EXPECT_EQ(aux.tl(tid).versions_behind_target, i);
        EXPECT_EQ(aux.last_upsert_stats().compacted_nodes_in_fast, 0u);
    }
    ASSERT_TRUE(recorded_offsets(*root).any_below(aux.tl(tid).compact_target));

    // Past the lag each commit compacts only its own version's step, so the
    // debt stops growing instead of being paid off in one commit.
    auto debt = aux.tl(tid).compact_target.fast - recorded_offsets(*root).fast;
    for (int i = 0; i < 6; ++i) {
        auto const reached = calc_min_offsets(*root).fast;
        commit(200);
        auto const recorded = recorded_offsets(*root).fast;
        auto expected = reached;
        compact_virtual_chunk_offset_t step_units{MIN_COMPACT_VIRTUAL_OFFSET};
        step_units.set_value(step);
        expected += step_units;
        EXPECT_EQ(
            recorded, std::min(expected, aux.tl(tid).compact_target.fast));
        EXPECT_GT(aux.last_upsert_stats().compacted_nodes_in_fast, 0u);
        auto const new_debt = aux.tl(tid).compact_target.fast - recorded;
        EXPECT_LE(new_debt, debt);
        debt = new_debt;
        expect_recorded_offsets_are_a_lower_bound();
    }

    aux.set_compaction_step_unit_testing_only(0);
    EXPECT_TRUE(pass().reached_target);
    EXPECT_EQ(aux.tl(tid).versions_behind_target, 0u);
    expect_all_keys();
}

TEST_F(DeferredCompactionTest, yielded_passes_leave_the_recorded_offsets)
{
    for (int i = 0; i < 20; ++i) {
        commit(200);
    }
    auto const target = fast_writer_offset();
    set_target_fast(target);
    for (int i = 0; i < 2; ++i) {
        commit(200);
    }

    auto const recorded_by_commit = recorded_offsets(*root);
    auto children_left = children_below(*root, aux.tl(tid).compact_target);
    bool reached = false;
    // A yielded pass's progress is the subtries it finished, which later
    // passes skip.
    unsigned yielded_with_progress = 0;
    for (uint32_t yield_after = 1; !reached; yield_after *= 2) {
        ASSERT_LT(yield_after, 1u << 20);
        auto const result = pass(yield_after);
        reached = result.reached_target;
        auto const left = children_below(*root, aux.tl(tid).compact_target);
        EXPECT_LE(left, children_left);
        if (!reached && left < children_left) {
            ++yielded_with_progress;
        }
        children_left = left;
        EXPECT_EQ(recorded_offsets(*root), recorded_by_commit);
        EXPECT_EQ(recorded_offsets(*latest_root_on_disk()), recorded_by_commit);
        expect_recorded_offsets_are_a_lower_bound();
        expect_some_keys(100);
    }
    EXPECT_GE(calc_min_offsets(*root).fast, target);
    EXPECT_GT(yielded_with_progress, 0u);
    expect_all_keys();

    // The next version records what the passes reached.
    commit(200);
    EXPECT_GE(recorded_offsets(*root).fast, target);
    expect_recorded_offsets_are_a_lower_bound();
}

TEST_F(
    DeferredCompactionShortHistoryTest,
    random_yields_never_let_freeing_outrun_the_tree)
{
    std::vector<compact_virtual_chunk_offset_t> writer_offsets;
    unsigned yielded = 0;
    for (size_t i = 0; i < 300; ++i) {
        commit(300);
        writer_offsets.push_back(fast_writer_offset());
        if (i >= 4 && i % 3 == 0) {
            // Stands in for the pace: a few versions behind the writer.
            set_target_fast(std::max(
                aux.tl(tid).compact_target.fast, writer_offsets[i - 4]));
        }
        if (rand() % 2 == 0) {
            auto const yield_after = rand() % 4 == 0 ? 0u : 1 + rand() % 64;
            yielded += pass(yield_after).reached_target ? 0 : 1;
        }
        expect_recorded_offsets_are_a_lower_bound();
        expect_some_keys(20);
    }
    // History is 8 versions, so chunks behind the oldest root's recorded
    // offsets have been freed and refilled; a recorded offset above a node
    // still referenced would surface here as a corrupt read.
    EXPECT_GT(yielded, 10u);
    EXPECT_GT(
        aux.metadata_ctx().main()->fast_list_begin()->insertion_count(), 0u);
    expect_all_keys();
}

TEST_F(DeferredCompactionTest, reads_during_a_pass_see_the_tree_it_started_from)
{
    for (int i = 0; i < 20; ++i) {
        commit(200);
    }
    set_target_fast(fast_writer_offset());
    commit(200);
    auto const started_from = root;
    InMemoryTree const before{started_from};
    ASSERT_GT(before.entries.size(), 1u);

    // Runs between the pass's i/o completions, as the worker's reads do.
    unsigned reads_served = 0;
    std::function<void()> const serve_reads = [&] {
        before.expect_unchanged();
        for (int i = 0; i < 4; ++i) {
            expect_key_in(started_from, keys[rand() % keys.size()]);
            ++reads_served;
        }
    };
    EXPECT_TRUE(pass(0, &serve_reads).reached_target);
    EXPECT_GT(reads_served, 0u);
    EXPECT_GT(aux.last_upsert_stats().compacted_nodes_in_fast, 0u);

    // The pass changed copies only: the tree it started from still reads
    // through its old offsets.
    before.expect_unchanged();
    for (auto const &key : keys) {
        expect_key_in(started_from, key);
    }
    expect_all_keys();
}

TEST_F(DeferredCompactionTest, a_preempt_while_waiting_stops_the_pass)
{
    for (int i = 0; i < 20; ++i) {
        commit(200);
    }
    set_target_fast(fast_writer_offset());
    commit(200);

    std::function<void()> const preempt = [&] { aux.preempt_compaction(); };
    EXPECT_FALSE(pass(0, &preempt).reached_target);
    // The pass caps its reads in flight, so stopping it waits for a bounded
    // number of reads rather than for every compaction it could have begun.
    EXPECT_LE(
        aux.last_upsert_stats().nreads_compaction,
        2 * UpdateAux::compaction_pass_max_reads_in_flight);
    expect_recorded_offsets_are_a_lower_bound();
    EXPECT_TRUE(pass().reached_target);
    EXPECT_GT(
        aux.last_upsert_stats().nreads_compaction,
        2 * UpdateAux::compaction_pass_max_reads_in_flight);
    expect_all_keys();
}

namespace
{
    struct DeferredCompactionDbTest : public ::testing::Test
    {
        std::filesystem::path const dbname{create_temp_file(4)};
        Db db{
            std::make_unique<StateMachineAlwaysMerkle>(),
            OnDiskDbConfig{
                .compaction = true,
                .deferred_compaction = true,
                .sq_thread_cpu = std::nullopt,
                .dbname_path = dbname,
                .fixed_history_length = 1000,
                .chunk_capacity = 23}};
        uint64_t version{0};
        std::vector<monad::byte_string> keys;
        monad::small_prng rand;

        ~DeferredCompactionDbTest() override
        {
            std::filesystem::remove(dbname);
        }

        // Builds each version on the last, as TrieDb does: copy, then upsert.
        void commit(size_t const nkeys)
        {
            std::vector<Update> updates;
            updates.reserve(nkeys);
            UpdateList ls;
            for (size_t i = 0; i < nkeys; ++i) {
                keys.push_back(random_key(rand));
                updates.push_back(make_update(keys.back(), keys.back()));
                ls.push_front(updates.back());
            }
            UpdateList top;
            Update u{
                .key = prefix,
                .value = monad::byte_string_view{},
                .incarnation = false,
                .next = std::move(ls),
                .version = static_cast<int64_t>(version)};
            top.push_front(u);
            if (version > 0) {
                db.copy_trie(version - 1, prefix, prefix, version, false);
            }
            db.upsert(std::move(top), version++);
        }

        Node::SharedPtr root()
        {
            return db.load_root_for_version(version - 1);
        }

        UpdateAux &aux()
        {
            return monad::mpt::test::DbAccessor::aux(db);
        }

        void set_target_to_writer()
        {
            aux().tl(tid).compact_target = {
                aux().physical_to_virtual(
                    aux().node_writer_fast->sender().offset()),
                MIN_COMPACT_VIRTUAL_OFFSET};
        }

        void expect_key(monad::byte_string const &key)
        {
            auto const res = db.find(NibblesView{prefix + key}, version - 1);
            ASSERT_TRUE(res.has_value());
            EXPECT_EQ(res.value().node->value(), key);
        }

        void expect_all_keys()
        {
            for (auto const &key : keys) {
                expect_key(key);
            }
        }

        monad::byte_string const prefix{0x0a};
    };
}

TEST_F(DeferredCompactionDbTest, pass_runs_to_the_target_unless_preempted)
{
    ASSERT_TRUE(db.deferred_compaction());
    for (int i = 0; i < 10; ++i) {
        commit(200);
    }
    set_target_to_writer();
    auto const target = aux().tl(tid).compact_target;
    commit(200);

    auto const before = root();
    auto const result = db.run_compaction_pass_unit_testing_only();
    EXPECT_TRUE(result.reached_target);
    EXPECT_NE(root(), before);
    EXPECT_EQ(root(), result.root);
    EXPECT_FALSE(calc_min_offsets(*root()).any_below(target));
    expect_all_keys();
    commit(200);
    EXPECT_FALSE(recorded_offsets(*root()).any_below(target));
    expect_all_keys();
}

TEST_F(DeferredCompactionDbTest, finds_do_not_stop_a_pass)
{
    for (int i = 0; i < 20; ++i) {
        commit(500);
    }
    set_target_to_writer();
    commit(200);

    // Only a request that cannot run beside the pass makes it yield.
    auto const result = db.run_compaction_pass_unit_testing_only([&] {
        for (int i = 0; i < 50; ++i) {
            expect_key(keys[rand() % keys.size()]);
        }
    });
    EXPECT_TRUE(result.reached_target);
    expect_all_keys();
}

// The runloop records consensus metadata while a pass runs. The worker
// applies it between the pass's i/o waits, so only one thread writes the
// metadata, and the pass keeps going.
TEST_F(DeferredCompactionDbTest, metadata_updates_do_not_stop_a_pass)
{
    for (int i = 0; i < 20; ++i) {
        commit(500);
    }
    set_target_to_writer();
    commit(200);

    uint64_t const latest = version - 1;
    monad::bytes32_t const block_id{0x42};
    auto const result = db.run_compaction_pass_unit_testing_only([&] {
        db.update_proposed_metadata(latest, block_id);
        db.update_voted_metadata(latest, block_id);
        db.update_verified_version(latest);
        db.update_finalized_version(latest);
    });
    EXPECT_TRUE(result.reached_target);
    EXPECT_EQ(db.get_latest_proposed_version(), latest);
    EXPECT_EQ(db.get_latest_proposed_block_id(), block_id);
    EXPECT_EQ(db.get_latest_voted_version(), latest);
    EXPECT_EQ(db.get_latest_voted_block_id(), block_id);
    EXPECT_EQ(db.get_latest_verified_version(), latest);
    EXPECT_EQ(db.get_latest_finalized_version(), latest);
    expect_all_keys();
}

TEST_F(
    DeferredCompactionDbTest, a_write_stops_a_requested_pass_and_builds_on_it)
{
    for (int i = 0; i < 20; ++i) {
        commit(500);
    }
    set_target_to_writer();
    commit(200);

    db.request_compaction_pass();
    commit(200);
    expect_all_keys();
    EXPECT_FALSE(
        calc_min_offsets(*root()).any_below(recorded_offsets(*root())));
    EXPECT_TRUE(db.run_compaction_pass_unit_testing_only().reached_target);
    expect_all_keys();
}
