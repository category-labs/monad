// Copyright (C) 2025 Category Labs, Inc.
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

#include <category/async/concepts.hpp>
#include <category/async/config.hpp>
#include <category/async/connected_operation.hpp>
#include <category/async/detail/scope_polyfill.hpp>
#include <category/async/erased_connected_operation.hpp>
#include <category/async/util.hpp>
#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/fiber/priority_pool.hpp>
#include <category/core/hex.hpp>
#include <category/core/io/ring.hpp>
#include <category/core/result.hpp>
#include <category/core/runtime/unaligned.hpp>
#include <category/core/small_prng.hpp>
#include <category/core/test_util/gtest_signal_stacktrace_printer.hpp> // NOLINT
#include <category/core/thread_idle.hpp>
#include <category/crypto/keccak.h>
#include <category/mpt/compute.hpp>
#include <category/mpt/db.hpp>
#include <category/mpt/db_error.hpp>
#include <category/mpt/db_stats_shm.hpp>
#include <category/mpt/detail/timeline.hpp>
#include <category/mpt/find_request_sender.hpp>
#include <category/mpt/nibbles_view.hpp>
#include <category/mpt/node.hpp>
#include <category/mpt/node_cursor.hpp>
#include <category/mpt/ondisk_db_config.hpp>
#include <category/mpt/test/test_fixtures_gtest.hpp>
#include <category/mpt/traverse.hpp>
#include <category/mpt/traverse_ordered.hpp>
#include <category/mpt/traverse_util.hpp>
#include <category/mpt/trie.hpp>
#include <category/mpt/update.hpp>
#include <category/mpt/util.hpp>

#include <boost/fiber/fiber.hpp>
#include <boost/fiber/future/promise.hpp>
#include <boost/fiber/operations.hpp>

#include <gtest/gtest.h>

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <deque>
#include <filesystem>
#include <functional>
#include <initializer_list>
#include <iostream>
#include <iterator>
#include <memory>
#include <optional>
#include <string>
#include <thread>
#include <type_traits>
#include <unordered_set>
#include <utility>
#include <vector>

#include <unistd.h>

#include <stdlib.h>

using namespace monad::mpt;
using namespace monad::test;

namespace monad::mpt::test
{
    struct DbAccessor
    {
        static UpdateAux const &aux(Db const &db)
        {
            return db.aux();
        }

        static UpdateAux &aux(Db &db)
        {
            return db.aux();
        }
    };
}

namespace
{

    template <class... Updates>
    Node::SharedPtr upsert_updates_flat_list(
        Node::SharedPtr root, Db &db, NibblesView prefix,
        uint64_t const block_id, Updates... updates)
    {
        UpdateList ul;
        (ul.push_front(updates), ...);

        auto u_prefix = Update{
            .key = prefix,
            .value = monad::byte_string_view{},
            .incarnation = false,
            .next = std::move(ul),
            .version = static_cast<int64_t>(block_id)};
        UpdateList ul_prefix;
        ul_prefix.push_front(u_prefix);

        return db.upsert(std::move(root), std::move(ul_prefix), block_id);
    };

    monad::Result<monad::byte_string> db_get(
        Db &db, NodeCursor const &root, NibblesView const key,
        uint64_t const version)
    {
        auto const res = db.find(root, key, version);
        if (res.has_value()) {
            return monad::byte_string{res.value().node->value()};
        }
        return DbError(res.error().value());
    }

    monad::Result<monad::byte_string> db_get_data(
        Db &db, NodeCursor const &root, NibblesView const key,
        uint64_t const block_id)
    {
        auto const res = db.find(root, key, block_id);
        if (res.has_value()) {
            return monad::byte_string{res.value().node->data()};
        }
        return DbError(res.error().value());
    }

    struct InMemoryDbFixture : public ::testing::Test
    {
        Db db{std::make_unique<StateMachineAlwaysMerkle>()};
        Node::SharedPtr root;
    };

    struct OnDiskDbFixture : public ::testing::Test
    {
        Db db{
            std::make_unique<StateMachineAlwaysMerkle>(),
            OnDiskDbConfig{.fixed_history_length = MPT_TEST_HISTORY_LENGTH}};
        Node::SharedPtr root;
    };

    using OnDiskDbWithFileFixture =
        OnDiskDbWithFileFixtureBase<StateMachineAlwaysMerkle>;

    struct OnDiskDbWithFileAsyncFixture : public OnDiskDbWithFileFixture
    {
        template <return_type T>
        using result_t = monad::Result<T>;

        AsyncIOContext io_ctx;
        Db ro_db;
        AsyncContextUniquePtr ctx;
        std::atomic<size_t> cbs{0}; // callbacks when found

        OnDiskDbWithFileAsyncFixture()
            : io_ctx(ReadOnlyOnDiskDbConfig{
                  .dbname_path = this->config.dbname_path})
            , ro_db(io_ctx)
            , ctx(async_context_create(ro_db))
        {
        }

        template <return_type T>
        void async_get(auto &&sender, std::function<void(result_t<T>)> callback)
        {
            using sender_type = std::decay_t<decltype(sender)>;

            struct receiver_t
            {
                OnDiskDbWithFileAsyncFixture *parent;
                std::function<void(result_t<T>)> callback;

                void set_value(
                    monad::async::erased_connected_operation *const state,
                    sender_type::result_type res)
                {
                    ++parent->cbs;
                    callback(std::move(res));
                    delete state;
                }
            };

            auto *state = new auto(monad::async::connect(
                std::forward<decltype(sender)>(sender),
                receiver_t{this, std::move(callback)}));
            state->initiate();
        }

        void poll_until(size_t const num_callbacks)
        {
            while (cbs < num_callbacks) {
                ro_db.poll(false);
                std::this_thread::sleep_for(std::chrono::microseconds(50));
            }
        }
    };

    template <typename DbBase>
    struct DbTraverseFixture : public DbBase

    {
        uint64_t const block_id{0x123};
        monad::byte_string const prefix{0x00_bytes};

        using DbBase::db;

        DbTraverseFixture()
            : DbBase()
        {
            auto const k1 = 0x12345678_bytes;
            auto const v1 = 0xcafebabe_bytes;
            auto const k2 = 0x12346678_bytes;
            auto const v2 = 0xdeadbeef_bytes;
            auto const k3 = 0x12445678_bytes;
            auto const v3 = 0xdeadbabe_bytes;
            auto u1 = make_update(k1, v1);
            auto u2 = make_update(k2, v2);
            auto u3 = make_update(k3, v3);
            UpdateList ul;
            ul.push_front(u1);
            ul.push_front(u2);
            ul.push_front(u3);

            auto u_prefix = Update{
                .key = prefix,
                .value = monad::byte_string_view{},
                .incarnation = false,
                .next = std::move(ul)};

            UpdateList ul_prefix;
            ul_prefix.push_front(u_prefix);
            this->root = this->db.upsert(
                std::move(this->root), std::move(ul_prefix), block_id);

            /*
                    00
                    |
                    12
                  /    \
                 34      445678
                / \
             5678  6678
            */
        }
    };

    struct DummyTraverseMachine final : public TraverseMachine
    {
        size_t &num_leaves;
        Nibbles path{};
        std::vector<std::chrono::steady_clock::time_point> *times{nullptr};

        explicit DummyTraverseMachine(size_t &num_leaves)
            : num_leaves(num_leaves)
        {
        }

        virtual bool down(unsigned char const branch, Node const &node) override
        {
            if (branch == INVALID_BRANCH) {
                return true;
            }
            path = concat(NibblesView{path}, branch, node.path_nibble_view());

            if (node.has_value()) {
                if (times != nullptr && (num_leaves & 4095) == 0) {
                    times->push_back(std::chrono::steady_clock::now());
                }
                ++num_leaves;
                EXPECT_EQ(path.nibble_size(), KECCAK256_SIZE * 2);
            }
            return true;
        }

        virtual void up(unsigned char const branch, Node const &node) override
        {
            auto const path_view = NibblesView{path};
            auto const rem_size = [&] {
                if (branch == INVALID_BRANCH) {
                    MONAD_ASSERT(path_view.nibble_size() == 0);
                    return 0;
                }
                int const rem_size = path_view.nibble_size() - 1 -
                                     node.path_nibble_view().nibble_size();
                MONAD_ASSERT(rem_size >= 0);
                MONAD_ASSERT(
                    path_view.substr(static_cast<unsigned>(rem_size)) ==
                    concat(branch, node.path_nibble_view()));
                return rem_size;
            }();
            path = path_view.substr(0, static_cast<unsigned>(rem_size));
        }

        virtual std::unique_ptr<TraverseMachine> clone() const override
        {
            return std::make_unique<DummyTraverseMachine>(*this);
        }

        void reset()
        {
            num_leaves = 0;
            if (times != nullptr) {
                times->clear();
            }
        }
    };

    monad::byte_string keccak_int_to_string(size_t const n)
    {
        monad::byte_string ret(KECCAK256_SIZE, 0);
        monad_keccak256((unsigned char const *)&n, 8, ret.data());
        return ret;
    }

    std::pair<std::deque<monad::byte_string>, std::deque<Update>>
    prepare_random_updates(unsigned const nkeys, unsigned const offset = 0)
    {
        std::deque<monad::byte_string> bytes_alloc;
        std::deque<Update> updates_alloc;
        for (size_t i = offset; i < nkeys + offset; ++i) {
            auto &kv = bytes_alloc.emplace_back(keccak_int_to_string(i));
            updates_alloc.push_back(Update{
                .key = kv,
                .value = kv,
                .incarnation = false,
                .next = UpdateList{}});
        }
        return std::make_pair(std::move(bytes_alloc), std::move(updates_alloc));
    }

    struct ROOnDiskWithFileFixture : public OnDiskDbWithFileFixture
    {
        Db ro_db;
        monad::fiber::PriorityPool pool;

        static constexpr unsigned keys_per_block = 10;
        static constexpr uint64_t num_blocks = 1000;

        ROOnDiskWithFileFixture()
            : ro_db(ReadOnlyOnDiskDbConfig{
                  .dbname_path = this->config.dbname_path,
                  .node_lru_max_mem = 100 * NodeCache::AVERAGE_NODE_SIZE})
            , pool(2, 16)
        {
            init_db_with_data();
        }

        void init_db_with_data()
        {
            for (unsigned b = 0; b < num_blocks; ++b) {
                auto [kv_alloc, updates_alloc] =
                    prepare_random_updates(keys_per_block, b * keys_per_block);
                UpdateList ls;
                for (auto &u : updates_alloc) {
                    ls.push_front(u);
                }
                root = db.upsert(std::move(root), std::move(ls), b);
            }
        }
    };
}

template <typename TFixture>
struct DbTest : public TFixture
{
};

using DbTypes = ::testing::Types<InMemoryDbFixture, OnDiskDbFixture>;
TYPED_TEST_SUITE(DbTest, DbTypes);

TEST_F(OnDiskDbWithFileFixture, multiple_read_only_db_share_one_asyncio)
{
    auto const &kv = fixed_updates::kv;

    auto const prefix = 0x00_bytes;
    uint64_t const starting_block_id = 0x0;

    root = upsert_updates_flat_list(
        std::move(root),
        db,
        prefix,
        starting_block_id,
        make_update(kv[0].first, kv[0].second),
        make_update(kv[1].first, kv[1].second));

    AsyncIOContext io_ctx{ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
    Db rodb1{io_ctx};
    Db rodb2{io_ctx};

    auto verify_read = [&prefix, &starting_block_id](Db &db) {
        EXPECT_EQ(db.get_latest_version(), starting_block_id);
        auto const root = db.load_root_for_version(starting_block_id);
        EXPECT_EQ(
            // appears to be a bug in the checker
            // NOLINTNEXTLINE(clang-analyzer-core.CallAndMessage)
            db_get(db, root, prefix + kv[0].first, starting_block_id).value(),
            kv[0].second);
        EXPECT_EQ(
            db_get(db, root, prefix + kv[1].first, starting_block_id).value(),
            kv[1].second);
        EXPECT_EQ(
            db_get_data(db, root, prefix, starting_block_id).value(),
            0x05a697d6698c55ee3e4d472c4907bca2184648bcfdd0e023e7ff7089dc984e7e_bytes);
    };
    verify_read(rodb1);
    verify_read(rodb2);
}

TEST_F(OnDiskDbWithFileFixture, read_only_db_single_thread)
{
    auto const &kv = fixed_updates::kv;

    auto const prefix = 0x00_bytes;
    uint64_t const first_block_id = 0x123;
    uint64_t const second_block_id = first_block_id + 1;

    root = upsert_updates_flat_list(
        std::move(root),
        db,
        prefix,
        first_block_id,
        make_update(kv[0].first, kv[0].second),
        make_update(kv[1].first, kv[1].second));

    // Verify RW
    EXPECT_EQ(
        db_get(db, root, prefix + kv[0].first, first_block_id).value(),
        kv[0].second);
    EXPECT_EQ(
        db_get(db, root, prefix + kv[1].first, first_block_id).value(),
        kv[1].second);
    EXPECT_EQ(
        db_get_data(db, root, prefix, first_block_id).value(),
        0x05a697d6698c55ee3e4d472c4907bca2184648bcfdd0e023e7ff7089dc984e7e_bytes);

    AsyncIOContext io_ctx{ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
    Db ro_db{io_ctx};
    auto ro_root = ro_db.load_root_for_version(first_block_id);
    // Verify RO
    EXPECT_EQ(
        db_get(ro_db, ro_root, prefix + kv[0].first, first_block_id).value(),
        kv[0].second);
    EXPECT_EQ(
        db_get(ro_db, ro_root, prefix + kv[1].first, first_block_id).value(),
        kv[1].second);
    EXPECT_EQ(
        db_get_data(ro_db, ro_root, prefix, first_block_id).value(),
        0x05a697d6698c55ee3e4d472c4907bca2184648bcfdd0e023e7ff7089dc984e7e_bytes);

    root = upsert_updates_flat_list(
        std::move(root),
        db,
        prefix,
        second_block_id,
        make_update(kv[2].first, kv[2].second),
        make_update(kv[3].first, kv[3].second));

    // Verify RW database can read new data
    EXPECT_EQ(
        db_get(db, root, prefix + kv[2].first, second_block_id).value(),
        kv[2].second);
    EXPECT_EQ(
        db_get(db, root, prefix + kv[3].first, second_block_id).value(),
        kv[3].second);
    EXPECT_EQ(
        db_get_data(db, root, prefix, second_block_id).value(),
        0x22f3b7fc4b987d8327ec4525baf4cb35087a75d9250a8a3be45881dd889027ad_bytes);

    // Verify RO database can read new data
    ro_root = ro_db.load_root_for_version(second_block_id);
    EXPECT_EQ(
        db_get(ro_db, ro_root, prefix + kv[2].first, second_block_id).value(),
        kv[2].second);
    EXPECT_EQ(
        db_get(ro_db, ro_root, prefix + kv[3].first, second_block_id).value(),
        kv[3].second);
    EXPECT_EQ(
        db_get_data(ro_db, ro_root, prefix, second_block_id).value(),
        0x22f3b7fc4b987d8327ec4525baf4cb35087a75d9250a8a3be45881dd889027ad_bytes);

    // Can still read data at previous block id
    ro_root = ro_db.load_root_for_version(first_block_id);
    EXPECT_EQ(
        db_get(ro_db, ro_root, prefix + kv[0].first, first_block_id).value(),
        kv[0].second);
    EXPECT_EQ(
        db_get(ro_db, ro_root, prefix + kv[1].first, first_block_id).value(),
        kv[1].second);
    EXPECT_EQ(
        db_get_data(ro_db, ro_root, prefix, first_block_id).value(),
        0x05a697d6698c55ee3e4d472c4907bca2184648bcfdd0e023e7ff7089dc984e7e_bytes);
}

TEST_F(OnDiskDbWithFileFixture, rwdb_access_multi_version)
{
    constexpr uint64_t num_versions = MPT_TEST_HISTORY_LENGTH + 1;
    // keep all historical roots in memory
    std::array<Node::SharedPtr, num_versions> roots;

    // upsert some versions until reaching the fixed history length
    constexpr size_t nkeys = 10;
    auto [bytes_alloc, updates_alloc] = prepare_random_updates(nkeys);
    UpdateList ls;
    for (auto &u : updates_alloc) {
        ls.push_front(u);
    }
    for (uint64_t version = 0; version < num_versions; ++version) {
        if (version == 0) {
            // only occurs on first loop
            // NOLINTNEXTLINE(bugprone-use-after-move)
            roots[0] = db.upsert({}, std::move(ls), version);
        }
        else {
            roots[version] = db.upsert(roots[version - 1], {}, version);
        }
        EXPECT_EQ(
            db_get(db, roots[version], bytes_alloc[0], version).value(),
            bytes_alloc[0]);
    }
    EXPECT_EQ(db.get_earliest_version(), 1);
    EXPECT_EQ(db.get_latest_version(), num_versions - 1);

    // concurrent find across all versions
    monad::fiber::PriorityPool pool{1, 8};
    std::shared_ptr<boost::fibers::promise<void>[]> const promises{
        new boost::fibers::promise<void>[num_versions]};
    for (unsigned i = 0; i < num_versions; ++i) {
        pool.submit(
            0,
            [i = i,
             root = roots[i],
             &db = db,
             promises = promises,
             kv_bytes = bytes_alloc[0]] {
                auto const res = db.find(root, kv_bytes, i);
                if (i == 0) {
                    // Verify that the outdated version is no longer accessible
                    // even with a valid in memory root
                    ASSERT_TRUE(res.has_error());
                    EXPECT_EQ(
                        res.assume_error(), DbError::version_no_longer_exist);
                }
                else {
                    ASSERT_TRUE(res.has_value());
                    EXPECT_EQ(res.value().node->value(), kv_bytes);
                }
                promises[i].set_value();
            });
    }
    for (unsigned i = 0; i < num_versions; ++i) {
        promises[i].get_future().get();
    }
}

TEST_F(ROOnDiskWithFileFixture, nonblocking_rodb)
{
    std::shared_ptr<boost::fibers::promise<void>[]> promises{
        new boost::fibers::promise<void>[num_blocks]};

    // read all keys
    for (unsigned b = 0; b < num_blocks; ++b) {
        pool.submit(0, [b = b, &db = ro_db, promises = promises] {
            unsigned const start_index = b * keys_per_block;
            for (unsigned i = start_index; i < start_index + keys_per_block;
                 ++i) {
                auto const kv_bytes = keccak_int_to_string(i);
                auto const res = db.find(kv_bytes, b);
                ASSERT_TRUE(res.has_value());
                EXPECT_EQ(res.value().node->value(), kv_bytes);
            }
            promises[b].set_value();
        });
    }

    for (unsigned i = 0; i < num_blocks; ++i) {
        promises[i].get_future().get();
    }

    // read the same set of keys from all blocks, and invalid blocks and keys
    // nolint due to missing constructor for `promixe<void>`
    // NOLINTNEXTLINE(modernize-make-shared)
    promises.reset(new boost::fibers::promise<void>[num_blocks]);
    for (unsigned b = 0; b < num_blocks; ++b) {
        pool.submit(0, [b = b, &db = ro_db, promises = promises] {
            for (unsigned i = 0; i < keys_per_block; ++i) {
                auto const kv_bytes = keccak_int_to_string(i);
                auto const res = db.find(kv_bytes, b);
                ASSERT_TRUE(res.has_value());
                EXPECT_EQ(res.value().node->value(), kv_bytes);
            }
            ASSERT_TRUE(
                db.find(NibblesView{serialize_as_big_endian<sizeof(b)>(b)}, b)
                    .has_error());
            // non exist block
            ASSERT_TRUE(db.find({}, 5000).has_error());
            promises[b].set_value();
        });
    }

    for (unsigned i = 0; i < num_blocks; ++i) {
        promises[i].get_future().get();
    }
}

TEST_F(OnDiskDbWithFileAsyncFixture, read_only_db_single_thread_async)
{
    auto const &kv = fixed_updates::kv;

    auto const prefix = 0x00_bytes;
    uint64_t const starting_block_id = 0x0;

    root = upsert_updates_flat_list(
        std::move(root),
        db,
        prefix,
        starting_block_id,
        make_update(kv[0].first, kv[0].second),
        make_update(kv[1].first, kv[1].second));

    size_t i;
    constexpr size_t read_per_iteration = 5;
    size_t const expected_num_success_callbacks =
        (ro_db.get_history_length() - 1) * read_per_iteration;
    for (i = 1; i < ro_db.get_history_length(); ++i) {
        // upsert new version
        root = upsert_updates_flat_list(
            std::move(root),
            db,
            prefix,
            starting_block_id + i,
            make_update(kv[2].first, kv[2].second),
            make_update(kv[3].first, kv[3].second));

        // ensure we can still async query the old version
        async_get<monad::byte_string>(
            make_get_sender(ctx.get(), prefix + kv[0].first, starting_block_id),
            [&](result_t<monad::byte_string> res) {
                ASSERT_TRUE(res.has_value());
                EXPECT_EQ(res.value(), kv[0].second);
            });
        async_get<monad::byte_string>(
            make_get_sender(ctx.get(), prefix + kv[1].first, starting_block_id),
            [&](result_t<monad::byte_string> res) {
                ASSERT_TRUE(res.has_value());
                EXPECT_EQ(res.value(), kv[1].second);
            });
        async_get<std::shared_ptr<Node>>(
            make_get_node_sender(
                ctx.get(), prefix + kv[0].first, starting_block_id),
            [&](result_t<std::shared_ptr<Node>> res) {
                ASSERT_TRUE(res.has_value());
                EXPECT_EQ(res.value()->value(), kv[0].second);
            });
        async_get<monad::byte_string>(
            make_get_data_sender(ctx.get(), prefix, starting_block_id),
            [&](result_t<monad::byte_string> res) {
                ASSERT_TRUE(res.has_value());
                EXPECT_EQ(
                    res.value(),
                    0x05a697d6698c55ee3e4d472c4907bca2184648bcfdd0e023e7ff7089dc984e7e_bytes);
            });
        async_get<std::shared_ptr<Node>>(
            make_get_node_sender(ctx.get(), prefix, starting_block_id),
            [&](result_t<std::shared_ptr<Node>> res) {
                ASSERT_TRUE(res.has_value());
                EXPECT_EQ(
                    res.value()->data(),
                    0x05a697d6698c55ee3e4d472c4907bca2184648bcfdd0e023e7ff7089dc984e7e_bytes);
            });
    }

    // Need to poll here because next read will trigger compaction
    poll_until(expected_num_success_callbacks);

    // This will exceed the ring buffer capacity, evicting the first block
    cbs = 0;
    root = upsert_updates_flat_list(
        std::move(root),
        db,
        prefix,
        starting_block_id + i,
        make_update(kv[2].first, kv[2].second),
        make_update(kv[3].first, kv[3].second));

    async_get<monad::byte_string>(
        make_get_sender(ctx.get(), prefix + kv[0].first, starting_block_id),
        [&](result_t<monad::byte_string> res) {
            ASSERT_TRUE(res.has_error());
            EXPECT_EQ(res.error(), DbError::version_no_longer_exist);
        });

    poll_until(1);
}

TEST_F(OnDiskDbWithFileFixture, open_emtpy_rodb)
{
    // construct read-only Db
    AsyncIOContext io_ctx{ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
    Db const ro_db{io_ctx};
    // read-only Db root is invalid
    EXPECT_EQ(ro_db.get_latest_version(), INVALID_BLOCK_NUM);
    EXPECT_EQ(ro_db.get_earliest_version(), INVALID_BLOCK_NUM);
    // read-only Db find() from any block will fail
    EXPECT_EQ(
        ro_db.find({}, 0).assume_error(), DbError::version_no_longer_exist);
}

TEST_F(OnDiskDbWithFileFixture, DISABLED_read_only_db_concurrent)
{
    // Have one thread make forward progress by updating new versions and
    // erasing outdated ones. Meanwhile spwan a read thread that queries
    // historical states.
    std::atomic<bool> done{false};
    auto const prefix = 0x00_bytes;

    auto upsert_new_version = [&](Db &db, uint64_t const version) {
        UpdateList ul;
        auto const version_bytes = serialize_as_big_endian<6>(version);
        auto u = make_update(version_bytes, version_bytes);
        ul.push_front(u);

        auto u_prefix = Update{
            .key = prefix,
            .value = monad::byte_string_view{},
            .incarnation = true,
            .next = std::move(ul)};
        UpdateList ul_prefix;
        ul_prefix.push_front(u_prefix);

        root = db.upsert(std::move(root), std::move(ul_prefix), version);
    };

    auto keep_query = [&]() {
        // construct read-only Db
        AsyncIOContext io_ctx{ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
        Db const ro_db{io_ctx};

        uint64_t read_version = 0;
        // currently unused but keeping around in case it's useful
        // auto const start_version_bytes =
        //     serialize_as_big_endian<6>(read_version);

        unsigned nsuccess = 0;
        unsigned nfailed = 0;

        while (ro_db.get_latest_version() == INVALID_BLOCK_NUM &&
               !done.load(std::memory_order_acquire)) {
        }
        // now the first version is written to db
        ASSERT_TRUE(ro_db.get_latest_version() != INVALID_BLOCK_NUM);
        ASSERT_TRUE(ro_db.get_earliest_version() != INVALID_BLOCK_NUM);
        while (!done.load(std::memory_order_acquire)) {
            auto const version_bytes = serialize_as_big_endian<6>(read_version);
            auto res = ro_db.find(prefix + version_bytes, read_version);
            if (res.has_value()) {
                ASSERT_EQ(res.value().node->value(), version_bytes)
                    << "Corrupted database";
                ++nsuccess;
            }
            else {
                auto const min_block_id = ro_db.get_earliest_version();
                EXPECT_TRUE(min_block_id != INVALID_BLOCK_NUM);
                EXPECT_GT(min_block_id, read_version);
                read_version = min_block_id + 100;
                ++nfailed;
            }
        }
        std::cout << "Reader thread finished. Currently read till version "
                  << read_version << ". Did " << nsuccess << " successful and "
                  << nfailed << " failed reads" << std::endl;
        EXPECT_TRUE(nsuccess > 0);
        EXPECT_LE(read_version, ro_db.get_latest_version());
    };

    // construct RWDb
    uint64_t version = 0;

    std::thread reader(keep_query);

    // run rodb and rwdb concurrently for 10s
    auto const begin_test = std::chrono::steady_clock::now();
    while (std::chrono::duration_cast<std::chrono::seconds>(
               std::chrono::steady_clock::now() - begin_test)
               .count() < 10) {
        upsert_new_version(db, version);
        ++version;
    }
    done.store(true, std::memory_order_release);
    reader.join();

    std::cout << "Writer finished. Max version in rwdb is "
              << db.get_latest_version() << ", min version in rwdb is "
              << db.get_earliest_version() << std::endl;
}

TEST_F(OnDiskDbWithFileFixture, upsert_but_not_write_root)
{
    AsyncIOContext io_ctx{ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
    Db ro_db{io_ctx};

    // upsert not write root, rodb reads nothing
    auto const k1 = 0x12345678_bytes;
    auto const k2 = 0x22345678_bytes;
    auto u1 = make_update(k1, k1);
    UpdateList ul;
    ul.push_front(u1);

    constexpr uint64_t block_id = 0;
    // upsert disable write root
    root = this->db.upsert(
        std::move(root), std::move(ul), block_id, true, true, false);

    EXPECT_TRUE(ro_db.find(NibblesView{k1}, block_id).has_error());

    ul = UpdateList{};
    auto u2 = make_update(k2, k2);
    ul.push_front(u2);
    root = this->db.upsert(std::move(root), std::move(ul), block_id);

    auto const ro_root = ro_db.load_root_for_version(block_id);
    auto const res1 = db_get(ro_db, ro_root, NibblesView{k1}, block_id);
    ASSERT_TRUE(res1.has_value());
    EXPECT_EQ(res1.value(), k1);

    auto const res2 = db_get(ro_db, ro_root, NibblesView{k2}, block_id);
    ASSERT_TRUE(res2.has_value());
    EXPECT_EQ(res2.value(), k2);
}

namespace
{
    void batch_upsert(
        Db &db, Node::SharedPtr &root, uint64_t const version,
        size_t const key_base, size_t const nkeys,
        monad::byte_string const &value)
    {
        UpdateList ls;
        std::deque<monad::byte_string> bytes_alloc;
        std::deque<Update> updates_alloc;
        for (size_t i = 0; i < nkeys; ++i) {
            ls.push_front(updates_alloc.emplace_back(Update{
                .key = bytes_alloc.emplace_back(
                    keccak_int_to_string(key_base + i)),
                .value = value,
                .incarnation = false,
                .next = UpdateList{}}));
        }
        root = db.upsert(std::move(root), std::move(ls), version);
    }
}

TEST(DbTest, history_length_adjustment_never_under_min)
{
    auto const dbname = create_temp_file(4);
    OnDiskDbConfig const config{
        .compaction = true,
        .sq_thread_cpu{std::nullopt},
        .dbname_path = dbname};
    Db db{std::make_unique<StateMachineAlwaysEmpty>(), config};
    Node::SharedPtr root{};

    // new keys each version with large values, to trigger compaction and
    // history length adjustment
    constexpr unsigned nkeys = 100;
    monad::byte_string const large_value(16 * 1024, 0xf);

    uint64_t block_id = 0;
    while (db.get_history_length() != MIN_HISTORY_LENGTH) {
        batch_upsert(db, root, block_id, block_id * nkeys, nkeys, large_value);
        ++block_id;
    }
    auto const disk_usage_before = test::DbAccessor::aux(db).disk_usage();
    while (test::DbAccessor::aux(db).disk_usage() == disk_usage_before) {
        batch_upsert(db, root, block_id, block_id * nkeys, nkeys, large_value);
        ++block_id;
    }
    // Db stops adjusting down history length at MIN_HISTORY_LENGTH
    EXPECT_GT(test::DbAccessor::aux(db).disk_usage(), disk_usage_before);
    EXPECT_EQ(db.get_history_length(), MIN_HISTORY_LENGTH);

    remove(dbname);
}

TEST(DbTest, history_length_adjustment_reclaims_with_active_secondary)
{
    // A lagging secondary pins old chunks under disk pressure; the controller's
    // reclaim prediction must fold in the combined GC boundary or it mistrims
    // the primary and trips the post-trim disk-usage assert.
    auto const dbname = create_temp_file(4);
    OnDiskDbConfig const config{
        .compaction = true,
        .sq_thread_cpu{std::nullopt},
        .dbname_path = dbname};
    Db db{std::make_unique<StateMachineAlwaysEmpty>(), config};

    constexpr unsigned nkeys = 100;
    monad::byte_string const large_value(16 * 1024, 0xf);

    Node::SharedPtr primary_root{};
    uint64_t version = 0;
    for (; version < 5; ++version) {
        batch_upsert(
            db, primary_root, version, version * nkeys, nkeys, large_value);
    }

    uint64_t const version_cap = version + 100000;
    {
        Db secondary_db = db.activate_secondary_timeline(
            std::make_unique<StateMachineAlwaysEmpty>());
        // Secondary writes once at the fork then freezes, pinning fork-era
        // chunks while the primary races ahead.
        Node::SharedPtr secondary_root{};
        batch_upsert(
            secondary_db,
            secondary_root,
            version,
            0xD00D0000 + version * nkeys,
            nkeys,
            large_value);

        // After activation clamps history to the post-split capacity.
        uint64_t const start_history = db.get_history_length();
        while (db.get_history_length() == start_history &&
               version < version_cap) {
            batch_upsert(
                db, primary_root, version, version * nkeys, nkeys, large_value);
            ++version;
        }
        EXPECT_LT(db.get_history_length(), start_history)
            << "controller never shrank history under disk pressure";
    }
    EXPECT_GE(db.get_history_length(), MIN_HISTORY_LENGTH);

    db.deactivate_secondary_timeline();
    remove(dbname);
}

TEST(DbTest, history_length_adjustment_trims_both_timelines)
{
    // The secondary dual-writes every version the primary writes, as in
    // production. Under disk pressure the controller must trim both
    // timelines in tandem: trimming only the primary frees nothing (the
    // secondary pins the GC boundary) and history collapses to
    // MIN_HISTORY_LENGTH.
    //
    // Sizing: small chunks give fine disk-usage granularity, and small
    // writes on a 2 GB file put the 0.8 trigger past the ~5000 versions
    // fast compaction needs before it starts advancing the roots' compact
    // offsets, without which erased versions reclaim nothing.
    auto const dbname = create_temp_file(1);
    OnDiskDbConfig const config{
        .compaction = true,
        .sq_thread_cpu{std::nullopt},
        .dbname_path = dbname,
        .chunk_capacity = 23}; // 8 MiB chunks, the smallest AsyncIO accepts
    Db db{std::make_unique<StateMachineAlwaysEmpty>(), config};

    // fixed key set: repeated small upserts, so history grows much faster
    // than data
    constexpr unsigned nkeys = 25;
    monad::byte_string const value(2 * 1024, 0xf);

    Node::SharedPtr primary_root{};
    uint64_t version = 0;
    for (; version < 5; ++version) {
        batch_upsert(db, primary_root, version, 0, nkeys, value);
    }

    uint64_t const activation_version = version;
    uint64_t const version_cap = version + 100000;
    {
        Db secondary_db = db.activate_secondary_timeline(
            std::make_unique<StateMachineAlwaysEmpty>());
        Node::SharedPtr secondary_root{};

        uint64_t const start_history = db.get_history_length();
        while (db.get_history_length() == start_history &&
               version < version_cap) {
            batch_upsert(
                secondary_db,
                secondary_root,
                version,
                0xD00D0000,
                nkeys,
                value);
            batch_upsert(db, primary_root, version, 0, nkeys, value);
            ++version;
        }
        ASSERT_LT(db.get_history_length(), start_history)
            << "controller never shrank history under disk pressure";
        // Both timelines were trimmed, so the minimal cut relieves pressure
        // without collapsing to the floor. The one-sided trim made every
        // candidate look unreclaimable and slammed history to
        // MIN_HISTORY_LENGTH here.
        EXPECT_GT(db.get_history_length(), MIN_HISTORY_LENGTH);
        // The secondary was trimmed in tandem with the primary; a one-sided
        // trim leaves its min valid version pinned at activation.
        auto const &meta = test::DbAccessor::aux(db).metadata_ctx();
        EXPECT_GT(
            meta.db_history_min_valid_version(timeline_id::secondary),
            activation_version);
        // Auto-expire advances up to 2 versions per upsert and the primary
        // upserts last in the loop, so the two can skew by an expire step.
        auto const primary_min =
            meta.db_history_min_valid_version(timeline_id::primary);
        auto const secondary_min =
            meta.db_history_min_valid_version(timeline_id::secondary);
        EXPECT_GE(primary_min, secondary_min);
        EXPECT_LE(primary_min - secondary_min, 2);
    }
    db.deactivate_secondary_timeline();
    remove(dbname);
}

namespace
{
    struct DynamicHistoryTrimFixture : public ::testing::Test
    {
        std::filesystem::path const dbname{create_temp_file(4)};
        OnDiskDbConfig const config{
            .sq_thread_cpu{std::nullopt}, .dbname_paths = {dbname}};
        Db db{std::make_unique<StateMachineAlwaysEmpty>(), config};
        Node::SharedPtr primary_root{};
        uint64_t version{0};

        ~DynamicHistoryTrimFixture() override
        {
            std::filesystem::remove(dbname);
        }

        void upsert_one(Db &target, Node::SharedPtr &root, uint64_t const v)
        {
            monad::byte_string const value(64, 0xf);
            batch_upsert(target, root, v, v, 1, value);
        }

        void write_primary_to(uint64_t const end)
        {
            for (; version < end; ++version) {
                upsert_one(db, primary_root, version);
            }
        }

        void dual_write_to(
            Db &secondary_db, Node::SharedPtr &secondary_root,
            uint64_t const end)
        {
            for (; version < end; ++version) {
                upsert_one(secondary_db, secondary_root, version);
                upsert_one(db, primary_root, version);
            }
        }
    };
}

TEST_F(
    DynamicHistoryTrimFixture,
    plan_trim_clamps_to_keep_each_timelines_newest_version)
{
    write_primary_to(5);

    auto const &aux = test::DbAccessor::aux(db);
    {
        auto const cut = aux.plan_trim(3, timeline_id::primary);
        ASSERT_TRUE(cut.has_value());
        EXPECT_EQ(cut->erase_up_to, 3u);
        EXPECT_EQ(cut->oldest_surviving, 4u);
        EXPECT_FALSE(aux.plan_trim(3, timeline_id::secondary).has_value());
    }
    {
        // An overshooting candidate is clamped to keep the newest version.
        auto const cut = aux.plan_trim(100, timeline_id::primary);
        ASSERT_TRUE(cut.has_value());
        EXPECT_EQ(cut->erase_up_to, 3u);
        EXPECT_EQ(cut->oldest_surviving, 4u);
    }

    {
        Db secondary_db = db.activate_secondary_timeline(
            std::make_unique<StateMachineAlwaysEmpty>());
        Node::SharedPtr secondary_root{};
        dual_write_to(secondary_db, secondary_root, 10);

        for (auto const tid : {timeline_id::primary, timeline_id::secondary}) {
            auto const cut = aux.plan_trim(7, tid);
            ASSERT_TRUE(cut.has_value());
            EXPECT_EQ(cut->erase_up_to, 7u);
            EXPECT_EQ(cut->oldest_surviving, 8u);
        }

        {
            // Ring slots below activation are invalid in the secondary; the
            // survivor scan must skip them, not stop at erase_up_to + 1.
            auto const cut = aux.plan_trim(2, timeline_id::secondary);
            ASSERT_TRUE(cut.has_value());
            EXPECT_EQ(cut->erase_up_to, 2u);
            EXPECT_EQ(cut->oldest_surviving, 5u);
        }

        // Freeze the secondary while the primary races ahead; the secondary's
        // cut must clamp to keep its newest version instead of wiping it.
        write_primary_to(20);
        {
            auto const cut = aux.plan_trim(15, timeline_id::primary);
            ASSERT_TRUE(cut.has_value());
            EXPECT_EQ(cut->erase_up_to, 15u);
            EXPECT_EQ(cut->oldest_surviving, 16u);
        }
        {
            auto const cut = aux.plan_trim(15, timeline_id::secondary);
            ASSERT_TRUE(cut.has_value());
            EXPECT_EQ(cut->erase_up_to, 8u);
            EXPECT_EQ(cut->oldest_surviving, 9u);
        }
    }
    db.deactivate_secondary_timeline();
}

TEST_F(DynamicHistoryTrimFixture, trim_keeps_lagging_secondarys_newest_version)
{
    // The clamp is only meaningful if the applied erase honors it: trimming
    // past a lagging secondary's max must not wipe its newest version,
    // which promotion/deactivation depend on.
    write_primary_to(5);

    {
        Db secondary_db = db.activate_secondary_timeline(
            std::make_unique<StateMachineAlwaysEmpty>());
        Node::SharedPtr secondary_root{};
        dual_write_to(secondary_db, secondary_root, 10);
        write_primary_to(25);

        auto &aux = test::DbAccessor::aux(db);
        auto const &meta = aux.metadata_ctx();

        aux.trim_all_timelines_up_to_and_including(14);

        EXPECT_EQ(meta.db_history_min_valid_version(timeline_id::primary), 15u);
        EXPECT_EQ(
            meta.db_history_min_valid_version(timeline_id::secondary), 9u);
        EXPECT_EQ(meta.db_history_max_version(timeline_id::secondary), 9u);
    }
    db.deactivate_secondary_timeline();
}

TEST_F(OnDiskDbWithFileFixture, read_only_db_traverse_as_version_expire)
{
    struct TraverseMachinePruneHistory final : public TraverseMachine
    {
        std::function<void(void)> upsert_callback;
        Nibbles path;
        bool has_done_callback;

        explicit TraverseMachinePruneHistory(
            std::function<void(void)> const callback)
            : upsert_callback(callback)
            , path{}
            , has_done_callback{false}
        {
        }

        virtual bool down(unsigned char const branch, Node const &node) override
        {
            if (branch == INVALID_BRANCH) {
                return true;
            }
            path = concat(NibblesView{path}, branch, node.path_nibble_view());
            if (path.nibble_size() == KECCAK256_SIZE * 2 &&
                has_done_callback == false) {
                upsert_callback();
                has_done_callback = true;
            }

            return true;
        }

        virtual void up(unsigned char const branch, Node const &node) override
        {
            auto const path_view = NibblesView{path};
            auto const rem_size = [&] {
                if (branch == INVALID_BRANCH) {
                    MONAD_ASSERT(path_view.nibble_size() == 0);
                    return 0;
                }
                int const rem_size = path_view.nibble_size() - 1 -
                                     node.path_nibble_view().nibble_size();
                MONAD_ASSERT(rem_size >= 0);
                MONAD_ASSERT(
                    path_view.substr(static_cast<unsigned>(rem_size)) ==
                    concat(branch, node.path_nibble_view()));
                return rem_size;
            }();
            path = path_view.substr(0, static_cast<unsigned>(rem_size));
        }

        virtual std::unique_ptr<TraverseMachine> clone() const override
        {
            return std::make_unique<TraverseMachinePruneHistory>(*this);
        }

        void reset()
        {
            path = Nibbles{};
            has_done_callback = false;
        }
    };

    EXPECT_EQ(db.get_history_length(), MPT_TEST_HISTORY_LENGTH);
    constexpr size_t nkeys = 20;
    auto [bytes_alloc, updates_alloc] = prepare_random_updates(nkeys);
    uint64_t version = 0;

    auto upsert_once = [&] {
        UpdateList ls;
        // appears to be a checker bug
        // NOLINTNEXTLINE(clang-analyzer-core.uninitialized.Assign)
        for (auto &u : updates_alloc) {
            ls.push_front(u);
        }
        root = db.upsert(std::move(root), std::move(ls), version);
    };

    while (version < MPT_TEST_HISTORY_LENGTH) {
        upsert_once();
        ++version;
    }
    // traverse
    TraverseMachinePruneHistory traverse_machine{upsert_once};

    // Helper to test both traverse APIs
    auto test_traverse = [&](auto &db, auto traverse_fn) {
        traverse_machine.reset();
        version = db.get_latest_version();
        auto const latest_version = db.get_latest_version();
        auto const earliest_version = db.get_earliest_version();
        auto root_cursor = db.find({}, latest_version).value();
        ASSERT_EQ(
            traverse_fn(root_cursor, traverse_machine, latest_version), true);
        EXPECT_EQ(traverse_machine.path.nibble_size(), 0u);
        EXPECT_EQ(db.get_earliest_version(), earliest_version);

        // traverse earliest will erase earliest version
        root_cursor = db.find({}, earliest_version).value();
        ++version;
        traverse_machine.reset();
        ASSERT_EQ(
            traverse_fn(root_cursor, traverse_machine, earliest_version),
            false);
        EXPECT_GT(db.get_earliest_version(), earliest_version);
        EXPECT_EQ(traverse_machine.path.nibble_size(), 0u);
    };

    {
        AsyncIOContext io_ctx{ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
        Db ro_db{io_ctx};
        // Test both APIs
        test_traverse(ro_db, [&](auto &&...args) {
            return ro_db.traverse_blocking(args...);
        });
        test_traverse(
            ro_db, [&](auto &&...args) { return ro_db.traverse(args...); });
    }
    {
        Db ro_db(ReadOnlyOnDiskDbConfig{.dbname_path = dbname});
        test_traverse(
            ro_db, [&](auto &&...args) { return ro_db.traverse(args...); });
    }
}

namespace
{
    struct LeafKeyRecorder final : public OrderedTraverseMachine
    {
        std::vector<Nibbles> &keys;
        std::function<void()> before_leaf;

        explicit LeafKeyRecorder(
            std::vector<Nibbles> &keys, std::function<void()> before_leaf = {})
            : keys(keys)
            , before_leaf(std::move(before_leaf))
        {
        }

        LeafKeyRecorder(
            LeafKeyRecorder const &other, unsigned char const branch)
            : OrderedTraverseMachine(other, branch)
            , keys(other.keys)
            , before_leaf(other.before_leaf)
        {
        }

        void visit(unsigned char, Node const &node) override
        {
            if (node.mask != 0) {
                return;
            }
            if (before_leaf) {
                before_leaf();
            }
            keys.emplace_back(path());
        }

        std::unique_ptr<OrderedTraverseMachine>
        clone(unsigned char const branch) const override
        {
            return std::make_unique<LeafKeyRecorder>(*this, branch);
        }
    };
}

// A concurrency limit of one leaves almost every read pending, which is where
// reads are reordered by key and merged by disk offset.
TEST_F(
    OnDiskDbWithFileFixture, read_only_db_traverse_ordered_visits_in_key_order)
{
    constexpr unsigned nkeys = 2000;
    auto [bytes_alloc, updates_alloc] = prepare_random_updates(nkeys);
    UpdateList ls;
    for (auto &u : updates_alloc) {
        ls.push_front(u);
    }
    root = db.upsert(std::move(root), std::move(ls), 0);

    std::vector<Nibbles> expected;
    for (auto const &key : bytes_alloc) {
        expected.emplace_back(NibblesView{key});
    }
    std::ranges::sort(expected, [](NibblesView const a, NibblesView const b) {
        return a < b;
    });

    AsyncIOContext io_ctx{ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
    Db ro_db{io_ctx};
    auto const root_cursor = ro_db.find({}, 0).value();
    for (size_t const concurrency_limit : {1uz, 2uz, 16uz, 4096uz}) {
        std::vector<Nibbles> keys;
        LeafKeyRecorder machine{keys};
        ASSERT_TRUE(
            ro_db.traverse_ordered(root_cursor, machine, 0, concurrency_limit));
        EXPECT_EQ(keys, expected) << "concurrency_limit=" << concurrency_limit;
    }
}

// Read completions polled from inside visit() run while the traverse is part
// way through visiting; each key must still be visited exactly once. Reads
// issued inside a completion are not submitted until it returns, so at a
// concurrency of two the other outstanding read was submitted by an earlier
// completion, and the first leaf's visit() can wait for it.
TEST_F(OnDiskDbWithFileFixture, read_only_db_traverse_ordered_polled_from_visit)
{
    constexpr unsigned nkeys = 2000;
    auto [bytes_alloc, updates_alloc] = prepare_random_updates(nkeys);
    UpdateList ls;
    for (auto &u : updates_alloc) {
        ls.push_front(u);
    }
    root = db.upsert(std::move(root), std::move(ls), 0);

    std::vector<Nibbles> expected;
    for (auto const &key : bytes_alloc) {
        expected.emplace_back(NibblesView{key});
    }
    std::ranges::sort(expected, [](NibblesView const a, NibblesView const b) {
        return a < b;
    });

    AsyncIOContext io_ctx{ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
    Db ro_db{io_ctx};
    size_t completions_polled = 0;
    std::vector<Nibbles> keys;
    LeafKeyRecorder machine{keys, [&] {
                                size_t polled = 0;
                                while (polled == 0 &&
                                       io_ctx.io.reads_in_flight() > 0) {
                                    polled = ro_db.poll(false);
                                }
                                completions_polled += polled;
                            }};
    ASSERT_TRUE(
        ro_db.traverse_ordered(ro_db.find({}, 0).value(), machine, 0, 2));
    EXPECT_GT(completions_polled, 0u);
    EXPECT_EQ(keys, expected);
}

TEST_F(OnDiskDbWithFileFixture, read_only_db_traverse_ordered_as_version_expire)
{
    constexpr unsigned nkeys = 20;
    auto keys_and_updates = prepare_random_updates(nkeys);
    uint64_t version = 0;
    auto const upsert_once = [&] {
        UpdateList ls;
        for (auto &u : keys_and_updates.second) {
            ls.push_front(u);
        }
        root = db.upsert(std::move(root), std::move(ls), version++);
    };
    while (version < MPT_TEST_HISTORY_LENGTH) {
        upsert_once();
    }

    AsyncIOContext io_ctx{ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
    Db ro_db{io_ctx};
    uint64_t const earliest_version = ro_db.get_earliest_version();
    auto const root_cursor = ro_db.find({}, earliest_version).value();

    std::vector<Nibbles> keys;
    LeafKeyRecorder pruning_machine{keys, [&] {
                                        if (keys.empty()) {
                                            upsert_once();
                                        }
                                    }};
    EXPECT_FALSE(ro_db.traverse_ordered(
        root_cursor, pruning_machine, earliest_version, 1));
    EXPECT_GT(ro_db.get_earliest_version(), earliest_version);
    EXPECT_LT(keys.size(), nkeys);

    keys.clear();
    LeafKeyRecorder machine{keys};
    EXPECT_FALSE(
        ro_db.traverse_ordered(root_cursor, machine, earliest_version, 1));
    EXPECT_TRUE(keys.empty());
}

// Merkle compute caps a leaf's path at 32 bytes, short of the longest key.
using OnDiskDbWithFileNoComputeFixture =
    OnDiskDbWithFileFixtureBase<StateMachineAlwaysEmpty>;

// The longest key a NibblesView can hold must still have a path at its leaf.
TEST_F(
    OnDiskDbWithFileNoComputeFixture,
    read_only_db_traverse_ordered_max_length_keys)
{
    constexpr unsigned key_nibbles = 255;
    // The first nibbles differ, so both leaves hang off the root.
    std::array<monad::byte_string, 2> const key_bytes{
        monad::byte_string((key_nibbles + 1) / 2, 0x05),
        monad::byte_string((key_nibbles + 1) / 2, 0x15)};
    std::deque<Update> updates_alloc;
    UpdateList ls;
    std::vector<Nibbles> expected;
    for (auto const &bytes : key_bytes) {
        NibblesView const key{0, key_nibbles, bytes.data()};
        expected.emplace_back(key);
        ls.push_front(updates_alloc.emplace_back(Update{
            .key = key,
            .value = bytes,
            .incarnation = false,
            .next = UpdateList{}}));
    }
    root = db.upsert(std::move(root), std::move(ls), 0);

    AsyncIOContext io_ctx{ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
    Db ro_db{io_ctx};
    std::vector<Nibbles> keys;
    LeafKeyRecorder machine{keys};
    ASSERT_TRUE(ro_db.traverse_ordered(ro_db.find({}, 0).value(), machine, 0));
    EXPECT_EQ(keys, expected);
}

TEST_F(OnDiskDbWithFileFixture, benchmark_blocking_parallel_traverse)
{
    constexpr size_t nkeys = 2000;
    auto [bytes_alloc, updates_alloc] = prepare_random_updates(nkeys);
    UpdateList ls;
    for (auto &u : updates_alloc) {
        ls.push_front(u);
    }
    root = db.upsert(std::move(root), std::move(ls), 0);

    // benchmark traverse
    size_t num_leaves_traversed = 0;
    DummyTraverseMachine traverse_machine{num_leaves_traversed};
    std::vector<std::chrono::steady_clock::time_point> times;
    times.reserve(1024);
    traverse_machine.times = &times;
    auto begin = std::chrono::steady_clock::now();
    ASSERT_TRUE(db.traverse(root, traverse_machine, 0));
    auto end = std::chrono::steady_clock::now();
    EXPECT_EQ(num_leaves_traversed, nkeys);
    ASSERT_FALSE(times.empty());
    auto const parallel_elapsed =
        std::chrono::duration_cast<std::chrono::microseconds>(end - begin)
            .count();
    auto const parallel_first_node_elapsed =
        std::chrono::duration_cast<std::chrono::microseconds>(
            times[times.size() / 8] - begin)
            .count();
    std::cout << "Parallel traversal takes " << parallel_elapsed
              << " us, 12.5% node took " << parallel_first_node_elapsed
              << " us." << std::endl;

    traverse_machine.reset();
    begin = std::chrono::steady_clock::now();
    ASSERT_TRUE(db.traverse_blocking(root, traverse_machine, 0));
    end = std::chrono::steady_clock::now();
    EXPECT_EQ(num_leaves_traversed, nkeys);
    ASSERT_FALSE(times.empty());
    auto const blocking_elapsed =
        std::chrono::duration_cast<std::chrono::microseconds>(end - begin)
            .count();
    auto const blocking_first_node_elapsed =
        std::chrono::duration_cast<std::chrono::microseconds>(
            times[times.size() / 8] - begin)
            .count();
    std::cout << "RWDb blocking traversal takes " << blocking_elapsed
              << " us, 12.5% node took " << blocking_first_node_elapsed
              << " us." << std::endl;
}

TEST_F(OnDiskDbWithFileAsyncFixture, async_get_node_then_async_traverse)
{
    // Insert keys
    constexpr unsigned nkeys = 1000;
    auto [kv_alloc, updates_alloc] = prepare_random_updates(nkeys);
    uint64_t const block_id = 0;
    UpdateList ls;
    for (auto &u : updates_alloc) {
        ls.push_front(u);
    }
    root = db.upsert(std::move(root), std::move(ls), block_id);

    struct TraverseResult
    {
        bool traverse_success{false};
        size_t num_leaves_traversed{0};
    };

    struct TraverseReceiver
    {
        TraverseResult &result;

        explicit TraverseReceiver(TraverseResult &result)
            : result(result)
        {
        }

        void set_value(
            monad::async::erased_connected_operation *const traverse_state,
            monad::async::result<bool> const res)
        {
            ASSERT_TRUE(res);
            result.traverse_success = res.assume_value();

            delete traverse_state;
        }
    };

    // async get traverse root
    struct GetNodeReceiver
    {
        using ResultType = monad::async::result<std::shared_ptr<Node>>;

        detail::TraverseSender traverse_sender;
        TraverseResult &result;

        GetNodeReceiver(detail::TraverseSender &&sender, TraverseResult &result)
            : traverse_sender(std::move(sender))
            , result(result)
        {
        }

        void set_value(
            monad::async::erased_connected_operation *const state,
            ResultType const res)
        {
            if (!res) {
                result.traverse_success = false;
            }
            else {
                traverse_sender.traverse_root = res.assume_value();
                // issue async traverse
                auto *traverse_state = new auto(monad::async::connect(
                    std::move(traverse_sender), TraverseReceiver{result}));
                traverse_state->initiate();
            }
            delete state;
        }
    };

    // async traverse on valid block
    std::deque<TraverseResult> results;
    for (auto i = 0; i < 10; ++i) {
        auto &result_holder = results.emplace_back(TraverseResult{});
        auto machine = std::make_unique<DummyTraverseMachine>(
            result_holder.num_leaves_traversed);

        auto *state = new auto(monad::async::connect(
            make_get_node_sender(ctx.get(), NibblesView{}, block_id),
            GetNodeReceiver{
                make_traverse_sender(
                    ctx.get(), {}, std::move(machine), block_id),
                result_holder}));
        state->initiate();
    }
    ctx->aux.io->flush();
    for (auto const &r : results) {
        EXPECT_TRUE(r.traverse_success);
        EXPECT_EQ(r.num_leaves_traversed, nkeys);
    }

    // look up invalid block
    TraverseResult expect_failure;
    auto *state = new auto(monad::async::connect(
        make_get_node_sender(ctx.get(), NibblesView{}, block_id + 1),
        GetNodeReceiver{
            make_traverse_sender(
                ctx.get(),
                {},
                std::make_unique<DummyTraverseMachine>(
                    expect_failure.num_leaves_traversed),
                block_id),
            expect_failure}));
    state->initiate();
    ctx->aux.io->flush();
    EXPECT_FALSE(expect_failure.traverse_success);
    EXPECT_EQ(expect_failure.num_leaves_traversed, 0);
}

TEST(DbTest, out_of_order_upserts_to_nonexist_earlier_version)
{
    auto const dbname = create_temp_file(2); // 2Gb db
    auto const undb = monad::make_scope_exit(
        [&]() noexcept { std::filesystem::remove(dbname); });
    OnDiskDbConfig const config{
        .compaction = true,
        .sq_thread_cpu{std::nullopt},
        .dbname_path = dbname,
        .fixed_history_length = MPT_TEST_HISTORY_LENGTH};
    Db db{std::make_unique<StateMachineAlwaysEmpty>(), config};

    AsyncIOContext io_ctx{ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
    Db rodb{io_ctx};

    constexpr size_t total_keys = 10000;
    auto [bytes_alloc, updates_alloc] = prepare_random_updates(total_keys);

    UpdateList ls;
    for (unsigned i = 0; i < total_keys; ++i) {
        ls.push_front(updates_alloc[i]);
    }
    db.upsert(nullptr, std::move(ls), 0);
    constexpr uint64_t start_version = 1000;

    db.move_trie_version_forward(0, start_version);
    EXPECT_EQ(rodb.get_earliest_version(), start_version);
    EXPECT_EQ(rodb.get_latest_version(), start_version);
    EXPECT_EQ(rodb.get_history_length(), MPT_TEST_HISTORY_LENGTH);

    // upsert one key in reverse order
    constexpr uint64_t min_version = 900;
    for (uint64_t v = start_version - 1; v >= min_version; --v) {
        UpdateList ls;
        ls.push_front(updates_alloc.front());
        db.upsert(nullptr, std::move(ls), v);
        EXPECT_EQ(rodb.get_earliest_version(), v);
        EXPECT_EQ(rodb.get_latest_version(), start_version);
    }

    uint64_t const max_version = 2000;
    for (uint64_t v = start_version + 1; v <= max_version; ++v) {
        // upsert on top of v-1
        UpdateList ls;
        ls.push_front(updates_alloc.front());
        db.upsert(db.load_root_for_version(v - 1), std::move(ls), v);
        EXPECT_EQ(
            rodb.get_earliest_version(),
            std::max(v - MPT_TEST_HISTORY_LENGTH + 1, min_version));
        EXPECT_EQ(rodb.get_latest_version(), v);
    }

    // lookup
    auto const ro_root = rodb.load_root_for_version(max_version);
    for (auto const &k : bytes_alloc) {
        auto res = db_get(rodb, ro_root, k, max_version);
        ASSERT_TRUE(res.has_value());
        EXPECT_EQ(res.value(), k);
    }
}

TEST(DbTest, out_of_order_upserts_with_compaction)
{
    auto const dbname = create_temp_file(3); // 3Gb db
    auto const undb = monad::make_scope_exit(
        [&]() noexcept { std::filesystem::remove(dbname); });
    OnDiskDbConfig const config{
        .compaction = true,
        .sq_thread_cpu{std::nullopt},
        .dbname_path = dbname,
        .fixed_history_length = MPT_TEST_HISTORY_LENGTH};
    Db db{std::make_unique<StateMachineAlwaysMerkle>(), config};
    AsyncIOContext io_ctx{ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
    Db rodb{io_ctx};

    auto get_release_offsets = [](monad::byte_string_view const bytes)
        -> std::pair<uint32_t, uint32_t> {
        MONAD_ASSERT(bytes.size() == 8);
        return {
            // copy size is implicitly part of the `unaligned_load` call
            // NOLINTNEXTLINE(bugprone-suspicious-stringview-data-usage)
            monad::unaligned_load<uint32_t>(bytes.data()),
            monad::unaligned_load<uint32_t>(bytes.data() + sizeof(uint32_t))};
    };

    auto const prefix = 0x00_bytes;
    constexpr unsigned keys_per_version = 5;
    uint64_t block_id = 0;
    uint64_t n = 0;

    Node::SharedPtr root = nullptr;
    for (block_id = 0; block_id < 1000; ++block_id) {
        std::deque<monad::byte_string> kv_alloc;
        for (unsigned i = 0; i < keys_per_version; ++i) {
            kv_alloc.emplace_back(keccak_int_to_string(n++));
        }
        // upsert N on top of N-1
        root = upsert_updates_flat_list(
            block_id == 0 ? nullptr : db.load_root_for_version(block_id - 1),
            db,
            prefix,
            block_id,
            make_update(kv_alloc[0], kv_alloc[0]),
            make_update(kv_alloc[1], kv_alloc[1]),
            make_update(kv_alloc[2], kv_alloc[2]),
            make_update(kv_alloc[3], kv_alloc[3]),
            make_update(kv_alloc[4], kv_alloc[4]));
        if (block_id == 0) {
            continue;
        }
        auto const result_n =
            db_get(rodb, rodb.load_root_for_version(block_id), {}, block_id);
        ASSERT_TRUE(result_n.has_value());
        auto const [fast_n, slow_n] = get_release_offsets(result_n.value());
        auto const res = db_get(
            rodb, rodb.load_root_for_version(block_id - 1), {}, block_id - 1);
        ASSERT_TRUE(res.has_value());
        auto const &result_before = res.value();
        auto const [fast_n_1, slow_n_1] = get_release_offsets(result_before);
        EXPECT_GE(fast_n, fast_n_1);
        EXPECT_GE(slow_n, slow_n_1);

        // upsert existing block N-1
        root = upsert_updates_flat_list(
            db.load_root_for_version(block_id - 1),
            db,
            prefix,
            block_id - 1,
            make_update(kv_alloc[0], kv_alloc[0]),
            make_update(kv_alloc[1], kv_alloc[1]),
            make_update(kv_alloc[2], kv_alloc[2]),
            make_update(kv_alloc[3], kv_alloc[3]),
            make_update(kv_alloc[4], kv_alloc[4]));
        auto const ro_root_n_1 = rodb.load_root_for_version(block_id - 1);
        auto const result_after = db_get(rodb, ro_root_n_1, {}, block_id - 1);
        ASSERT_TRUE(result_after.has_value());
        // offsets remain the same after the second upsert
        EXPECT_EQ(result_before, result_after.value());
        // convert to byte_string so that both data are in scope
        auto const data_n_1 =
            db_get_data(rodb, ro_root_n_1, {prefix}, block_id - 1);
        auto const data_n = db_get_data(
            rodb, rodb.load_root_for_version(block_id), {prefix}, block_id);
        EXPECT_EQ(data_n_1, data_n) << block_id;
    }

    ASSERT_EQ(n, block_id * keys_per_version);
    auto const ro_root = rodb.load_root_for_version(block_id - 1);
    auto const result_n = db_get(rodb, ro_root, {}, block_id - 1);
    ASSERT_TRUE(result_n.has_value());
    auto const [fast_n, slow_n] = get_release_offsets(result_n.value());
    EXPECT_EQ(
        db_get_data(rodb, ro_root, {prefix}, block_id - 1).value(),
        0x03786bcd10037502a4e08158de71f8078a40ce46c93ba13db90cb11841679f5e_bytes);
    EXPECT_GT(fast_n, 0);
}

TYPED_TEST(DbTest, simple_with_same_prefix)
{
    auto const &kv = fixed_updates::kv;

    auto const prefix = 0x00_bytes;
    uint64_t const block_id = 0x123;

    {
        auto u1 = make_update(kv[0].first, kv[0].second);
        auto u2 = make_update(kv[1].first, kv[1].second);
        UpdateList ul;
        ul.push_front(u1);
        ul.push_front(u2);

        auto u_prefix = Update{
            .key = prefix,
            .value = monad::byte_string_view{},
            .incarnation = false,
            .next = std::move(ul)};
        UpdateList ul_prefix;
        ul_prefix.push_front(u_prefix);

        this->root = this->db.upsert(
            std::move(this->root), std::move(ul_prefix), block_id);
    }

    EXPECT_EQ(
        db_get(this->db, this->root, prefix + kv[0].first, block_id).value(),
        kv[0].second);
    EXPECT_EQ(
        db_get(this->db, this->root, prefix + kv[1].first, block_id).value(),
        kv[1].second);
    EXPECT_EQ(
        db_get_data(this->db, this->root, prefix, block_id).value(),
        0x05a697d6698c55ee3e4d472c4907bca2184648bcfdd0e023e7ff7089dc984e7e_bytes);

    {
        auto u1 = make_update(kv[2].first, kv[2].second);
        auto u2 = make_update(kv[3].first, kv[3].second);
        UpdateList ul;
        ul.push_front(u1);
        ul.push_front(u2);

        auto u_prefix = Update{
            .key = prefix,
            .value = monad::byte_string_view{},
            .incarnation = false,
            .next = std::move(ul)};
        UpdateList ul_prefix;
        ul_prefix.push_front(u_prefix);

        this->root = this->db.upsert(
            std::move(this->root), std::move(ul_prefix), block_id);
    }

    // test get with both apis
    EXPECT_EQ(
        db_get(this->db, this->root, prefix + kv[2].first, block_id).value(),
        kv[2].second);
    EXPECT_EQ(
        db_get(this->db, this->root, prefix + kv[3].first, block_id).value(),
        kv[3].second);
    EXPECT_EQ(
        db_get_data(this->db, this->root, prefix, block_id).value(),
        0x22f3b7fc4b987d8327ec4525baf4cb35087a75d9250a8a3be45881dd889027ad_bytes);

    auto res = this->db.find(this->root, prefix, block_id);
    ASSERT_TRUE(res.has_value());
    NodeCursor const &root_under_prefix = res.value();
    EXPECT_EQ(
        this->db.find(root_under_prefix, kv[2].first, block_id)
            .value()
            .node->value(),
        kv[2].second);
    EXPECT_EQ(
        this->db.find(root_under_prefix, kv[3].first, block_id)
            .value()
            .node->value(),
        kv[3].second);
    EXPECT_EQ(
        db_get_data(this->db, root_under_prefix, {}, block_id).value(),
        0x22f3b7fc4b987d8327ec4525baf4cb35087a75d9250a8a3be45881dd889027ad_bytes);
    EXPECT_EQ(
        db_get_data(this->db, this->root, prefix, block_id).value(),
        0x22f3b7fc4b987d8327ec4525baf4cb35087a75d9250a8a3be45881dd889027ad_bytes);

    EXPECT_FALSE(this->db.find(this->root, 0x01_bytes, block_id).has_value());
    EXPECT_EQ(this->db.find(this->root, {}, block_id).value().node, this->root);
}

TYPED_TEST(DbTest, simple_with_increasing_block_id_prefix)
{
    auto const &kv = fixed_updates::kv;

    auto const prefix = 0x00_bytes;
    uint64_t block_id = 0x123;

    this->root = upsert_updates_flat_list(
        std::move(this->root),
        this->db,
        prefix,
        block_id,
        make_update(kv[0].first, kv[0].second),
        make_update(kv[1].first, kv[1].second));
    EXPECT_EQ(
        db_get(this->db, this->root, prefix + kv[0].first, block_id).value(),
        kv[0].second);
    EXPECT_EQ(
        db_get(this->db, this->root, prefix + kv[1].first, block_id).value(),
        kv[1].second);
    EXPECT_EQ(
        db_get_data(this->db, this->root, prefix, block_id).value(),
        0x05a697d6698c55ee3e4d472c4907bca2184648bcfdd0e023e7ff7089dc984e7e_bytes);

    ++block_id;
    this->root = upsert_updates_flat_list(
        std::move(this->root),
        this->db,
        prefix,
        block_id,
        make_update(kv[2].first, kv[2].second),
        make_update(kv[3].first, kv[3].second));

    EXPECT_EQ(
        db_get(this->db, this->root, prefix + kv[2].first, block_id).value(),
        kv[2].second);
    EXPECT_EQ(
        db_get(this->db, this->root, prefix + kv[3].first, block_id).value(),
        kv[3].second);
    EXPECT_EQ(
        db_get_data(this->db, this->root, prefix, block_id).value(),
        0x22f3b7fc4b987d8327ec4525baf4cb35087a75d9250a8a3be45881dd889027ad_bytes);

    auto res = this->db.find(this->root, NibblesView{prefix}, block_id);
    ASSERT_TRUE(res.has_value());
    NodeCursor const &root_under_prefix = res.value();
    EXPECT_EQ(
        this->db.find(root_under_prefix, kv[2].first, block_id)
            .value()
            .node->value(),
        kv[2].second);
    EXPECT_EQ(
        this->db.find(root_under_prefix, kv[3].first, block_id)
            .value()
            .node->value(),
        kv[3].second);
    EXPECT_EQ(
        db_get_data(this->db, root_under_prefix, {}, block_id).value(),
        0x22f3b7fc4b987d8327ec4525baf4cb35087a75d9250a8a3be45881dd889027ad_bytes);
    EXPECT_EQ(
        db_get_data(this->db, this->root, NibblesView{prefix}, block_id)
            .value(),
        0x22f3b7fc4b987d8327ec4525baf4cb35087a75d9250a8a3be45881dd889027ad_bytes);

    EXPECT_FALSE(this->db.find(this->root, 0x01_bytes, block_id).has_value());
}

template <typename TFixture>
struct DbTraverseTest : public TFixture
{
};

using DbTraverseTypes = ::testing::Types<
    DbTraverseFixture<InMemoryDbFixture>, DbTraverseFixture<OnDiskDbFixture>>;
TYPED_TEST_SUITE(DbTraverseTest, DbTraverseTypes);

TYPED_TEST(DbTraverseTest, traverse)
{
    struct SimpleTraverse : public TraverseMachine
    {
        size_t &num_leaves;
        size_t index{0};
        size_t num_up{0};

        explicit SimpleTraverse(size_t &num_leaves)
            : num_leaves(num_leaves)
        {
        }

        virtual bool down(unsigned char const branch, Node const &node) override
        {
            if (node.has_value() && branch != INVALID_BRANCH) {
                ++num_leaves;
            }
            if (branch == INVALID_BRANCH) {
                // root is always a leaf
                EXPECT_TRUE(node.has_value());
                EXPECT_EQ(node.path_nibbles_len(), 0);
                EXPECT_GT(node.mask, 0);
            }
            else if (branch == 0) { // immediate node under root
                EXPECT_EQ(node.mask, 0b10);
                EXPECT_TRUE(node.has_value());
                EXPECT_EQ(node.value(), monad::byte_string_view{});
                EXPECT_TRUE(node.has_path());
                EXPECT_EQ(node.path_nibble_view(), make_nibbles({0x0}));
            }
            else if (branch == 1) {
                EXPECT_EQ(node.number_of_children(), 2);
                EXPECT_EQ(node.mask, 0b11000);
                EXPECT_FALSE(node.has_value());
                EXPECT_TRUE(node.has_path());
                EXPECT_EQ(node.path_nibble_view(), make_nibbles({0x2}));
            }
            else if (branch == 3) {
                EXPECT_EQ(node.number_of_children(), 2);
                EXPECT_EQ(node.mask, 0b1100000);
                EXPECT_FALSE(node.has_value());
                EXPECT_TRUE(node.has_path());
                EXPECT_EQ(node.path_nibble_view(), make_nibbles({0x4}));
            }
            else if (branch == 4) {
                EXPECT_EQ(node.number_of_children(), 0);
                EXPECT_EQ(node.mask, 0);
                EXPECT_TRUE(node.has_value());
                EXPECT_EQ(node.value(), 0xdeadbabe_bytes);
                EXPECT_TRUE(node.has_path());
                EXPECT_EQ(
                    node.path_nibble_view(),
                    make_nibbles({0x4, 0x5, 0x6, 0x7, 0x8}));
            }
            else if (branch == 5) {
                EXPECT_EQ(node.number_of_children(), 0);
                EXPECT_EQ(node.mask, 0);
                EXPECT_TRUE(node.has_value());
                EXPECT_EQ(node.value(), 0xcafebabe_bytes);
                EXPECT_TRUE(node.has_path());
                EXPECT_EQ(
                    node.path_nibble_view(), make_nibbles({0x6, 0x7, 0x8}));
            }
            else if (branch == 6) {
                EXPECT_EQ(node.number_of_children(), 0);
                EXPECT_EQ(node.mask, 0);
                EXPECT_TRUE(node.has_value());
                EXPECT_EQ(node.value(), 0xdeadbeef_bytes);
                EXPECT_TRUE(node.has_path());
                EXPECT_EQ(
                    node.path_nibble_view(), make_nibbles({0x6, 0x7, 0x8}));
            }
            else {
                MONAD_ASSERT(false);
            }
            ++index;
            return true;
        }

        virtual void up(unsigned char const, Node const &) override
        {
            ++num_up;
        }

        virtual std::unique_ptr<TraverseMachine> clone() const override
        {
            return std::make_unique<SimpleTraverse>(*this);
        }

        Nibbles make_nibbles(std::initializer_list<uint8_t> const nibbles)
        {
            Nibbles ret{nibbles.size()};
            for (auto const *it = nibbles.begin(); it < nibbles.end(); ++it) {
                MONAD_ASSERT(*it <= 0xf);
                ret.set(
                    static_cast<unsigned>(std::distance(nibbles.begin(), it)),
                    *it);
            }
            return ret;
        }
    };

    {
        size_t num_leaves = 0;
        SimpleTraverse traverse{num_leaves};
        ASSERT_TRUE(this->db.traverse(this->root, traverse, this->block_id));
        EXPECT_EQ(num_leaves, 4);
    }

    {
        size_t num_leaves = 0;
        SimpleTraverse traverse{num_leaves};
        ASSERT_TRUE(
            this->db.traverse_blocking(this->root, traverse, this->block_id));
        EXPECT_EQ(traverse.num_up, 7);
        EXPECT_EQ(num_leaves, 4);
    }
}

TYPED_TEST(DbTraverseTest, trimmed_traverse)
{
    // Trimmed traversal
    struct TrimmedTraverse : public TraverseMachine
    {
        unsigned curr_level{0};
        size_t &num_leaves;

        explicit TrimmedTraverse(size_t &num_leaves)
            : num_leaves(num_leaves)
        {
        }

        virtual bool down(unsigned char const branch, Node const &node) override
        {
            if (node.path_nibbles_len() == 3 && branch == 5) {
                // trim one leaf
                return false;
            }
            if (node.has_value()) {
                ++num_leaves;
            }
            ++curr_level;
            return true;
        }

        virtual void up(unsigned char const, Node const &) override
        {
            --curr_level;
        }

        virtual std::unique_ptr<TraverseMachine> clone() const override
        {
            return std::make_unique<TrimmedTraverse>(*this);
        }

        virtual bool
        should_visit(Node const &, unsigned char const branch) override
        {
            // trim the right most leaf
            return branch != 4;
        }
    };

    auto res_cursor = this->db.find(this->root, this->prefix, this->block_id);
    ASSERT_TRUE(res_cursor.has_value());
    ASSERT_TRUE(res_cursor.value().is_valid());
    {
        size_t num_leaves = 0;
        TrimmedTraverse traverse{num_leaves};
        ASSERT_TRUE(
            this->db.traverse(res_cursor.value(), traverse, this->block_id));
        ASSERT_EQ(traverse.curr_level, 0);
        EXPECT_EQ(num_leaves, 2);
    }
    {
        size_t num_leaves = 0;
        TrimmedTraverse traverse{num_leaves};
        ASSERT_TRUE(this->db.traverse_blocking(
            res_cursor.value(), traverse, this->block_id));
        ASSERT_EQ(traverse.curr_level, 0);
        EXPECT_EQ(num_leaves, 2);
    }
}

TYPED_TEST(DbTraverseTest, traverse_blocking_custom_children_iterator)
{
    // Recording machine: collects the sequence of branches passed to down().
    struct RecordingTraverse : public TraverseMachine
    {
        std::vector<unsigned char> &branches;

        explicit RecordingTraverse(std::vector<unsigned char> &branches)
            : branches(branches)
        {
        }

        virtual bool down(unsigned char const branch, Node const &) override
        {
            if (branch != INVALID_BRANCH) {
                branches.push_back(branch);
            }
            return true;
        }

        virtual void up(unsigned char const, Node const &) override {}

        virtual std::unique_ptr<TraverseMachine> clone() const override
        {
            return std::make_unique<RecordingTraverse>(*this);
        }
    };

    // Custom factory: returns the node's children in descending branch order,
    // i.e. the reverse of the default NodeChildrenRange traversal.
    struct ReverseChildrenRange
    {
        std::vector<std::pair<uint8_t, unsigned char>>
        operator()(uint16_t const mask) const
        {
            std::vector<std::pair<uint8_t, unsigned char>> children;
            for (auto const &p : NodeChildrenRange(mask)) {
                children.push_back(p);
            }
            std::reverse(children.begin(), children.end());
            return children;
        }
    };

    /*
        Fixture tree (see DbTraverseFixture):

                root (branch 0)
                 |
                 12  (branch 1)
               /    \
             34      445678  (branches 3, 4)
            / \
         5678  6678          (branches 5, 6)

        Default child iteration visits branches in ascending order, so the
        sequence reaching down() is {0, 1, 3, 5, 6, 4}. With the reverse
        iterator, sibling pairs (3,4) and (5,6) flip, giving
        {0, 1, 4, 3, 6, 5}.
    */

    // Default iterator: ascending branch order.
    {
        std::vector<unsigned char> branches;
        RecordingTraverse traverse{branches};
        ASSERT_TRUE(
            this->db.traverse_blocking(this->root, traverse, this->block_id));

        std::vector<unsigned char> const expected{0, 1, 3, 5, 6, 4};
        EXPECT_EQ(branches, expected);
    }

    // Custom iterator: descending branch order.
    {
        std::vector<unsigned char> branches;
        RecordingTraverse traverse{branches};
        ASSERT_TRUE(this->db.traverse_blocking(
            this->root, traverse, this->block_id, ReverseChildrenRange{}));

        std::vector<unsigned char> const expected{0, 1, 4, 3, 6, 5};
        EXPECT_EQ(branches, expected);
    }
}

TEST(RangedGetTest, path_exceeds_min_prefix)
{
    Db db{std::make_unique<StateMachineAlwaysVarLen>()};
    Node::SharedPtr root;

    Nibbles const min{0x0124_bytes};
    Nibbles const max{0x1234_bytes};

    // in range: longer than min
    Nibbles const k_in_long{0x10000000_bytes};
    Nibbles const k_in_long_2{0x02000000_bytes};
    // in range: shorter than min (0x02 > 0x0124)
    Nibbles const k_in_short{0x02_bytes};
    // in range: equals min (inclusive)
    Nibbles const k_in_at_min{0x0124_bytes};
    // out of range: above max (long)
    Nibbles const k_out_long{0x20000000_bytes};
    // out of range: above max (short)
    Nibbles const k_out_short{0x13_bytes};
    // out of range: equals max (exclusive)
    Nibbles const k_out_at_max{0x1234_bytes};
    auto const val = 0xdeadbeef_bytes;

    uint64_t const block_id = 0;
    auto u1 = make_update(k_in_long, val);
    auto u2 = make_update(k_in_long_2, val);
    auto u3 = make_update(k_in_short, val);
    auto u4 = make_update(k_in_at_min, val);
    auto u5 = make_update(k_out_long, val);
    auto u6 = make_update(k_out_at_max, val);
    auto u7 = make_update(k_out_short, val);
    UpdateList ul;
    ul.push_front(u1);
    ul.push_front(u2);
    ul.push_front(u3);
    ul.push_front(u4);
    ul.push_front(u5);
    ul.push_front(u6);
    ul.push_front(u7);
    root = db.upsert(std::move(root), std::move(ul), block_id);

    size_t num_results = 0;
    RangedGetMachine range_machine{
        min,
        max,
        [&num_results](NibblesView const, monad::byte_string_view const) {
            ++num_results;
        }};
    ASSERT_TRUE(db.traverse(root, range_machine, block_id));
    EXPECT_EQ(num_results, 4);
}

TEST(RangedGetTest, path_longer_than_min_and_max)
{
    Db db{std::make_unique<StateMachineAlwaysVarLen>()};
    Node::SharedPtr root;

    // Very short bounds: all keys will have paths longer than both min and max.
    Nibbles const min{0x03_bytes};
    Nibbles const max{0x05_bytes};

    Nibbles const k_in_1{0x03000000_bytes};
    Nibbles const k_in_2{0x04ffffff_bytes};
    Nibbles const k_out_below{0x02ffffff_bytes};
    Nibbles const k_out_at_max{0x05000000_bytes};
    Nibbles const k_out_above{0x06000000_bytes};
    auto const val = 0xdeadbeef_bytes;

    uint64_t const block_id = 0;
    UpdateList ul;
    auto u1 = make_update(k_in_1, val);
    auto u2 = make_update(k_in_2, val);
    auto u3 = make_update(k_out_below, val);
    auto u4 = make_update(k_out_at_max, val);
    auto u5 = make_update(k_out_above, val);
    ul.push_front(u1);
    ul.push_front(u2);
    ul.push_front(u3);
    ul.push_front(u4);
    ul.push_front(u5);
    root = db.upsert(std::move(root), std::move(ul), block_id);

    size_t num_results = 0;
    RangedGetMachine range_machine{
        min,
        max,
        [&num_results](NibblesView const, monad::byte_string_view const) {
            ++num_results;
        }};
    ASSERT_TRUE(db.traverse(root, range_machine, block_id));
    EXPECT_EQ(num_results, 2);
}

TEST(RangedGetTest, sibling_after_rejected_child_keeps_its_path)
{
    Db db{std::make_unique<StateMachineAlwaysVarLen>()};
    Node::SharedPtr root;

    // Under 0x123 the children are branches 4 and 5. Branch 4 passes
    // should_visit (0x1234 is a prefix of min) but its full key is below min,
    // so its down() rejects it; branch 5 is in range. All nodes are in memory,
    // so both children are visited by the same machine.
    Nibbles const min{0x123456_bytes};
    Nibbles const max{0x124000_bytes};
    Nibbles const k_rejected{0x12340000_bytes};
    Nibbles const k_in{0x12350000_bytes};
    Nibbles const k_other{0x90000000_bytes};
    auto const val = 0xdeadbeef_bytes;

    uint64_t const block_id = 0;
    UpdateList ul;
    auto u1 = make_update(k_rejected, val);
    auto u2 = make_update(k_in, val);
    auto u3 = make_update(k_other, val);
    ul.push_front(u1);
    ul.push_front(u2);
    ul.push_front(u3);
    root = db.upsert(std::move(root), std::move(ul), block_id);

    std::vector<Nibbles> keys;
    RangedGetMachine range_machine{
        min,
        max,
        [&keys](NibblesView const key, monad::byte_string_view const) {
            keys.emplace_back(key);
        }};
    ASSERT_TRUE(db.traverse(root, range_machine, block_id));
    ASSERT_EQ(keys.size(), 1);
    EXPECT_EQ(NibblesView{keys.front()}, NibblesView{k_in});
}

TEST_F(OnDiskDbFixture, rw_query_old_version)
{
    auto const &kv = fixed_updates::kv;

    auto const prefix = 0x00_bytes;
    uint64_t const block_id = 0;

    auto write = [&](monad::byte_string_view k,
                     monad::byte_string_view v,
                     uint64_t const upsert_block_id) {
        auto u = make_update(k, v);
        UpdateList ul;
        ul.push_front(u);

        auto u_prefix = Update{
            .key = prefix,
            .value = monad::byte_string_view{},
            .incarnation = false,
            .next = std::move(ul)};
        UpdateList ul_prefix;
        ul_prefix.push_front(u_prefix);

        this->root = this->db.upsert(
            std::move(this->root), std::move(ul_prefix), upsert_block_id);
    };

    // Write first block_id
    write(kv[0].first, kv[0].second, block_id);
    EXPECT_EQ(
        db_get(this->db, this->root, prefix + kv[0].first, block_id).value(),
        kv[0].second);

    size_t i;
    for (i = 1; i < this->db.get_history_length(); ++i) {
        // Write next block_id
        write(kv[1].first, kv[1].second, block_id + i);
        // can still query earlier block_id from rw
        EXPECT_EQ(
            db_get(
                this->db,
                this->db.load_root_for_version(block_id),
                prefix + kv[0].first,
                block_id)
                .value(),
            kv[0].second);
        // New block is written too...
        EXPECT_EQ(
            db_get(this->db, this->root, prefix + kv[1].first, block_id + i)
                .value(),
            kv[1].second);
    }

    // This will exceed the ring buffer capacity, kicking out the first
    write(kv[1].first, kv[1].second, block_id + i);
    auto bad_read = this->db.find(prefix + kv[0].first, block_id);
    ASSERT_TRUE(bad_read.has_error());
    EXPECT_EQ(bad_read.error(), DbError::version_no_longer_exist);
}

TEST(DbTest, auto_expire_large_set)
{
    auto const dbname = create_temp_file(8);
    auto const undb = monad::make_scope_exit(
        [&]() noexcept { std::filesystem::remove(dbname); });
    using ExpireMachine = StateMachineAlways<
        EmptyCompute,
        StateMachineConfig{.expire = true, .cache_depth = 3}>;
    constexpr auto history_len = 20;
    OnDiskDbConfig const config{
        .compaction = true,
        .sq_thread_cpu{std::nullopt},
        .dbname_path = dbname,
        .fixed_history_length = history_len};
    Db db{std::make_unique<ExpireMachine>(), config};
    Node::SharedPtr root;

    auto const prefix = 0x00_bytes;
    monad::byte_string const value(256 * 1024, 0);
    std::vector<monad::byte_string> keys;
    std::vector<monad::byte_string> const values;
    constexpr unsigned keys_per_block = 5;
    constexpr uint64_t blocks = 1000;
    keys.reserve(blocks * keys_per_block);

    // randomize keys; reject duplicates so an expired key cannot reappear in a
    // later block and spuriously pass a lookup that should fail
    auto const seed = static_cast<uint32_t>(time(nullptr));
    std::cout << "seed to reproduce: " << seed << std::endl;
    monad::small_prng rand(seed);
    std::unordered_set<uint64_t> seen;
    seen.reserve(blocks * keys_per_block);
    for (uint64_t block_id = 0; block_id < blocks; ++block_id) {
        for (unsigned i = 0; i < keys_per_block; ++i) {
            auto &key = keys.emplace_back(32, 0);
            uint64_t raw;
            do {
                raw = (static_cast<uint64_t>(rand()) << 32) |
                      static_cast<uint64_t>(rand());
            }
            while (!seen.insert(raw).second);
            monad_keccak256((unsigned char const *)&raw, 8, key.data());
        }
        uint64_t const index = keys_per_block * block_id;
        root = upsert_updates_flat_list(
            std::move(root),
            db,
            prefix,
            block_id,
            make_update(keys[index], value, false, UpdateList{}, block_id),
            make_update(keys[index + 1], value, false, UpdateList{}, block_id),
            make_update(keys[index + 2], value, false, UpdateList{}, block_id),
            make_update(keys[index + 3], value, false, UpdateList{}, block_id),
            make_update(keys[index + 4], value, false, UpdateList{}, block_id));
        if (block_id >= history_len) {
            // query keys of block before (block_id - history_length + 1) should
            // fail
            auto index = (unsigned)(block_id - history_len) * keys_per_block;
            for (unsigned i = 0; i < keys_per_block; ++i) {
                EXPECT_FALSE(db.find(root, prefix + keys[index], block_id))
                    << "Expect failed look up of key = keccak(" << index
                    << ") at block " << block_id;
                ++index;
            }
            for (; index < keys_per_block * block_id; ++index) {
                EXPECT_TRUE(db.find(root, prefix + keys[index], block_id))
                    << "Expect successful look up of key = keccak(" << index
                    << ") at block " << block_id;
            }
        }
    }
}

TEST(DbTest, auto_expire)
{
    auto const dbname = create_temp_file(8);
    auto const undb = monad::make_scope_exit(
        [&]() noexcept { std::filesystem::remove(dbname); });
    using ExpireMachine = StateMachineAlways<
        EmptyCompute,
        StateMachineConfig{.expire = true, .cache_depth = 3}>;
    OnDiskDbConfig const config{
        .compaction = true,
        .sq_thread_cpu{std::nullopt},
        .dbname_path = dbname,
        .fixed_history_length = 5};
    Db db{std::make_unique<ExpireMachine>(), config};
    Node::SharedPtr root;

    auto const prefix = 0x00_bytes;
    // insert 10 keys
    std::vector<monad::byte_string> keys;
    keys.reserve(10);
    for (uint64_t i = 0; i < 10; ++i) {
        keys.emplace_back(serialize_as_big_endian<8>(i));
    }

    for (uint64_t block_id = 0; block_id < 10; ++block_id) {
        root = upsert_updates_flat_list(
            std::move(root),
            db,
            prefix,
            block_id,
            make_update(
                keys[block_id], keys[block_id], false, UpdateList{}, block_id));
        EXPECT_TRUE(
            db.find(root, prefix + keys[block_id], block_id).has_value())
            << block_id;
    }

    uint64_t latest_block_id = db.get_latest_version();
    uint64_t earliest_block_id = db.get_earliest_version();
    for (unsigned i = 0; i <= latest_block_id; ++i) {
        auto const res = db_get(db, root, prefix + keys[i], latest_block_id);
        if (i < earliest_block_id) { // keys 0-4 are expired
            EXPECT_FALSE(res.has_value()) << i;
        }
        else {
            EXPECT_TRUE(res.has_value()) << i;
            EXPECT_EQ(res.value(), keys[i]);
        }
    }

    // insert 5 more keys, branch out at an earlier nibble
    constexpr uint64_t offset = 0x100;
    for (uint64_t i = 0; i < 5; ++i) {
        keys.emplace_back(serialize_as_big_endian<8>(i + offset));
    }
    for (uint64_t block_id = latest_block_id + 1;
         block_id <= 5 + latest_block_id;
         ++block_id) {
        root = upsert_updates_flat_list(
            std::move(root),
            db,
            prefix,
            block_id,
            make_update(
                keys[block_id], keys[block_id], false, UpdateList{}, block_id));
        EXPECT_TRUE(db.find(prefix + keys[block_id], block_id).has_value())
            << block_id;
    }

    latest_block_id = db.get_latest_version(); // 14
    earliest_block_id = db.get_earliest_version(); // 10
    for (unsigned i = 0; i <= latest_block_id; ++i) {
        auto const res = db_get(db, root, prefix + keys[i], latest_block_id);
        if (i < earliest_block_id) { // keys 0-9 are expired
            EXPECT_FALSE(res.has_value()) << i;
        }
        else {
            EXPECT_TRUE(res.has_value()) << i;
            EXPECT_EQ(res.value(), keys[i]);
        }
    }
}

TEST_F(OnDiskDbFixture, metadata)
{
    EXPECT_EQ(db.get_latest_finalized_version(), INVALID_BLOCK_NUM);
    EXPECT_EQ(db.get_latest_verified_version(), INVALID_BLOCK_NUM);

    db.update_finalized_version(100);
    EXPECT_EQ(db.get_latest_finalized_version(), 100);

    db.update_verified_version(100);
    EXPECT_EQ(db.get_latest_verified_version(), 100);

    monad::bytes32_t const voted_block_id{10};
    db.update_voted_metadata(101, voted_block_id);
    EXPECT_EQ(db.get_latest_voted_version(), 101);
    EXPECT_EQ(db.get_latest_voted_block_id(), voted_block_id);

    monad::bytes32_t const proposed_block_id{12};
    db.update_proposed_metadata(102, proposed_block_id);
    EXPECT_EQ(db.get_latest_proposed_version(), 102);
    EXPECT_EQ(db.get_latest_proposed_block_id(), proposed_block_id);
}

TEST_F(OnDiskDbFixture, copy_trie_from_to_same_version)
{
    // insert random updates under a src prefix
    constexpr unsigned nkeys = 20;
    auto [kv_alloc, updates_alloc] = prepare_random_updates(nkeys);
    auto const src_prefix = 0x00_bytes;
    auto const dest_prefix = 0x01_bytes;
    auto const dest_prefix2 = 0x02_bytes;
    auto const long_dest_prefix = 0x1010_bytes;
    uint64_t const version = 0;
    UpdateList ls;
    for (auto &u : updates_alloc) {
        ls.push_front(u);
    }
    UpdateList updates;
    Update top_update{
        .key = src_prefix,
        .value = monad::byte_string_view{},
        .incarnation = true,
        .next = std::move(ls),
        .version = version};
    updates.push_front(top_update);
    root = db.upsert(std::move(root), std::move(updates), version);
    auto const src_prefix_data =
        db_get_data(db, root, src_prefix, version).value();

    auto verify_dest_state = [&](Db &db, monad::byte_string const prefix) {
        EXPECT_EQ(db.get_latest_version(), version);
        auto const root = db.load_root_for_version(version);
        auto const data_res = db_get_data(db, root, prefix, version);
        EXPECT_TRUE(data_res.has_value()) << NibblesView{prefix};
        EXPECT_EQ(src_prefix_data, data_res.value()) << NibblesView{prefix};
        // look up from prefix, assert same data as src trie
        for (unsigned i = 0; i < nkeys; ++i) {
            // appears to be a bug in the checker
            // NOLINTNEXTLINE(clang-analyzer-core.CallAndMessage)
            auto const res = db_get(db, root, prefix + kv_alloc[i], version);
            EXPECT_TRUE(res.has_value()) << NibblesView{prefix};
            EXPECT_EQ(res.value(), kv_alloc[i]) << NibblesView{prefix};
        }
    };
    // copy to dest prefix in the same version
    root = db.copy_trie(root, src_prefix, root, dest_prefix, version);
    verify_dest_state(db, src_prefix);
    verify_dest_state(db, dest_prefix);

    root = db.copy_trie(root, src_prefix, root, dest_prefix2, version);
    verify_dest_state(db, src_prefix);
    verify_dest_state(db, dest_prefix);
    verify_dest_state(db, dest_prefix2);

    // copy from src to an existing prefix
    root = db.copy_trie(root, src_prefix, root, dest_prefix, version);
    verify_dest_state(db, src_prefix);
    verify_dest_state(db, dest_prefix);

    // copy from dest2 to longer prefix
    root = db.copy_trie(root, dest_prefix2, root, long_dest_prefix, version);
    verify_dest_state(db, src_prefix);
    verify_dest_state(db, dest_prefix2);
    verify_dest_state(db, long_dest_prefix);
}

TEST_F(OnDiskDbFixture, copy_trie_to_dest_with_ancestor_prefix)
{
    auto const prefix = 0x0012_bytes;

    uint64_t const src_version = 0;
    std::deque<monad::byte_string> kv_alloc;
    for (size_t i = 0; i < 10; ++i) {
        kv_alloc.emplace_back(keccak_int_to_string(i));
    }
    monad::byte_string const kv = keccak_int_to_string(0);
    root = upsert_updates_flat_list(
        std::move(root), db, prefix, src_version, make_update(kv, kv));

    Node::SharedPtr dest_root = nullptr;
    uint64_t const dest_version = 1;
    UpdateList dest_prefix_updates;
    Update update{
        .key = prefix,
        .value = kv,
        .incarnation = false,
        .next = UpdateList{},
        .version = dest_version};
    dest_prefix_updates.push_front(update);
    dest_root = db.upsert(
        std::move(dest_root), std::move(dest_prefix_updates), dest_version);
    EXPECT_TRUE(db.find(prefix, dest_version).has_value());

    // copy path to dest where ancestor prefix pre-exists
    auto const key = concat(NibblesView{prefix}, NibblesView{kv});
    dest_root = db.copy_trie(root, key, dest_root, key, dest_version, true);

    EXPECT_GT(root->value_len, 0);
    EXPECT_EQ(root->value(), dest_root->value());
    EXPECT_TRUE(db.find(prefix, dest_version).has_value());
    EXPECT_TRUE(db.find(key, dest_version).has_value());
}

TEST_F(OnDiskDbWithFileFixture, copy_trie_to_different_version_modify_state)
{
    std::deque<monad::byte_string> kv_alloc;
    for (size_t i = 0; i < 10; ++i) {
        kv_alloc.emplace_back(keccak_int_to_string(i));
    }
    auto const prefix = 0x0012_bytes;
    auto const prefix0 = 0x001233_bytes;
    auto const prefix1 = 0x001235_bytes;
    auto const prefix2 = 0x001239_bytes;
    auto const last_prefix = 0x10_bytes;
    uint64_t const block_id = 0;
    root = upsert_updates_flat_list(
        std::move(root),
        db,
        prefix,
        block_id,
        make_update(kv_alloc[0], kv_alloc[0]));

    AsyncIOContext io_ctx{ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
    Db rodb{io_ctx};

    // copy trie to a new version
    // read: can't read new dest version until upserting
    root = db.copy_trie(
        std::move(root),
        prefix,
        db.load_root_for_version(block_id + 1),
        prefix0,
        block_id + 1,
        false); // do not write root
    EXPECT_FALSE(rodb.load_root_for_version(block_id + 1));
    root = db.upsert(std::move(root), {}, block_id + 1);

    root = db.copy_trie(
        db.load_root_for_version(block_id),
        prefix,
        std::move(root),
        prefix1,
        block_id + 1);
    root = upsert_updates_flat_list(
        std::move(root),
        db,
        prefix1,
        block_id + 1,
        make_update(kv_alloc[1], kv_alloc[1]));

    auto verify_before1 = [&](int const invoke_count) {
        auto res = db_get(rodb, root, prefix1 + kv_alloc[0], block_id + 1);
        ASSERT_TRUE(res.has_value()) << invoke_count;
        EXPECT_EQ(res.value(), kv_alloc[0]);
        res = db_get(rodb, root, prefix1 + kv_alloc[1], block_id + 1);
        ASSERT_TRUE(res.has_value()) << invoke_count;
        EXPECT_EQ(res.value(), kv_alloc[1]);
        ASSERT_FALSE(db_get(rodb, root, prefix1 + kv_alloc[2], block_id + 1))
            << invoke_count;

        res = db_get(rodb, root, prefix0 + kv_alloc[0], block_id + 1);
        ASSERT_TRUE(res.has_value()) << invoke_count;
        EXPECT_EQ(res.value(), kv_alloc[0]);
        ASSERT_FALSE(db_get(rodb, root, prefix0 + kv_alloc[1], block_id + 1))
            << invoke_count;
        ASSERT_FALSE(db_get(rodb, root, prefix0 + kv_alloc[2], block_id + 1))
            << invoke_count;
    };
    int invoke_count = 0;
    verify_before1(invoke_count++);

    root = db.copy_trie(
        db.load_root_for_version(block_id),
        prefix,
        std::move(root),
        prefix2,
        block_id + 1);
    root = upsert_updates_flat_list(
        std::move(root),
        db,
        prefix2,
        block_id + 1,
        make_update(kv_alloc[2], kv_alloc[2]));

    auto verify_before2 = [&](int const invoke_count) {
        auto res = db_get(rodb, root, prefix2 + kv_alloc[0], block_id + 1);
        ASSERT_TRUE(res.has_value()) << invoke_count;
        EXPECT_EQ(res.value(), kv_alloc[0]);
        res = db_get(rodb, root, prefix2 + kv_alloc[2], block_id + 1);
        ASSERT_TRUE(res.has_value()) << invoke_count;
        EXPECT_EQ(res.value(), kv_alloc[2]);
        ASSERT_FALSE(db_get(rodb, root, prefix2 + kv_alloc[1], block_id + 1))
            << invoke_count;

        verify_before1(invoke_count);
    };
    verify_before2(invoke_count++);

    // copy trie to a different prefix within the same version
    root = db.copy_trie(root, prefix1, root, last_prefix, block_id + 1, false);
    EXPECT_FALSE(rodb.find(last_prefix, block_id + 1).has_value());
    root = upsert_updates_flat_list(
        std::move(root),
        db,
        last_prefix,
        block_id + 1,
        make_update(kv_alloc[3], kv_alloc[3]));
    {
        auto res = db_get(rodb, root, last_prefix + kv_alloc[0], block_id + 1);
        ASSERT_TRUE(res.has_value());
        EXPECT_EQ(res.value(), kv_alloc[0]);
        res = db_get(rodb, root, last_prefix + kv_alloc[1], block_id + 1);
        ASSERT_TRUE(res.has_value());
        EXPECT_EQ(res.value(), kv_alloc[1]);
        res = db_get(rodb, root, last_prefix + kv_alloc[3], block_id + 1);
        ASSERT_TRUE(res.has_value());
        EXPECT_EQ(res.value(), kv_alloc[3]);
        ASSERT_FALSE(
            db_get(rodb, root, last_prefix + kv_alloc[2], block_id + 1));

        verify_before2(invoke_count++);
    }
}

TEST(DbTest, move_trie_version_forward_history_ring_wrap_around)
{
    auto const dbname = create_temp_file(2);
    auto const undb = monad::make_scope_exit(
        [&]() noexcept { std::filesystem::remove(dbname); });
    OnDiskDbConfig const config{
        .compaction = true,
        .sq_thread_cpu{std::nullopt},
        .dbname_path = dbname};
    Db db{std::make_unique<StateMachineAlwaysEmpty>(), config};
    Node::SharedPtr root;

    uint64_t const root_offsets_ring_capacity =
        test::DbAccessor::aux(db).metadata_ctx().root_offsets().capacity();

    auto const prefix = 0x0012_bytes;
    monad::byte_string const kv = keccak_int_to_string(10);

    // fill version 0-100
    for (uint64_t version = 0; version <= 100; ++version) {
        root = upsert_updates_flat_list(
            std::move(root), db, prefix, version, make_update(kv, kv));
        EXPECT_TRUE(db.find(root, prefix + kv, version).has_value());
        EXPECT_EQ(db.get_earliest_version(), 0);
        EXPECT_EQ(db.get_latest_version(), version);
    }

    // move version 100 to root_offsets_ring_capacity
    db.move_trie_version_forward(
        db.get_latest_version(), root_offsets_ring_capacity - 1);
    EXPECT_EQ(db.get_latest_version(), root_offsets_ring_capacity - 1);
    EXPECT_TRUE(
        db.find(root, prefix + kv, root_offsets_ring_capacity - 1).has_value());

    // fill more versions to cause the ring buffer to wrap around
    for (uint64_t version = root_offsets_ring_capacity;
         version < root_offsets_ring_capacity + 10;
         ++version) {
        root = upsert_updates_flat_list(
            std::move(root), db, prefix, version, make_update(kv, kv));
        EXPECT_TRUE(db.find(root, prefix + kv, version).has_value());
        EXPECT_EQ(
            db.get_earliest_version(),
            version - root_offsets_ring_capacity + 1);
        EXPECT_EQ(db.get_latest_version(), version);
    }

    uint64_t const dest_version = root_offsets_ring_capacity + 60;
    db.move_trie_version_forward(db.get_latest_version(), dest_version);
    EXPECT_EQ(
        db.get_earliest_version(),
        dest_version - root_offsets_ring_capacity + 1);
    EXPECT_TRUE(
        db.find(root, prefix + kv, db.get_earliest_version()).has_value());
    EXPECT_EQ(db.get_latest_version(), dest_version);
    EXPECT_TRUE(
        db.find(root, prefix + kv, db.get_latest_version()).has_value());

    uint64_t const new_dest_version =
        db.get_latest_version() + root_offsets_ring_capacity;
    db.move_trie_version_forward(db.get_latest_version(), new_dest_version);
    EXPECT_EQ(db.get_latest_version(), new_dest_version);
    EXPECT_EQ(db.get_earliest_version(), new_dest_version);
    EXPECT_TRUE(
        db.find(root, prefix + kv, db.get_latest_version()).has_value());
}

TEST_F(OnDiskDbWithFileFixture, history_ring_buffer_wrap_around)
{
    auto const prefix = 0x0012_bytes;
    std::deque<monad::byte_string> kv_alloc;
    for (size_t i = 0; i < 10; ++i) {
        kv_alloc.emplace_back(keccak_int_to_string(i));
    }

    uint64_t const root_offsets_ring_capacity =
        test::DbAccessor::aux(db).metadata_ctx().root_offsets().capacity();
    std::cout << root_offsets_ring_capacity << std::endl;

    auto const version_begin = root_offsets_ring_capacity * 2;
    for (auto version = version_begin; version < version_begin + 100;
         ++version) {
        root = upsert_updates_flat_list(
            std::move(root),
            db,
            prefix,
            version,
            make_update(kv_alloc[0], kv_alloc[0]));
        EXPECT_TRUE(db.find(root, prefix + kv_alloc[0], version).has_value());
        EXPECT_EQ(db.get_earliest_version(), version_begin);
        EXPECT_EQ(db.get_latest_version(), version);
    }

    auto const new_version_begin =
        db.get_latest_version() + root_offsets_ring_capacity + 100;
    db.move_trie_version_forward(db.get_latest_version(), new_version_begin);
    root = db.load_root_for_version(new_version_begin);
    for (auto version = new_version_begin; version < new_version_begin + 100;
         ++version) {
        root = upsert_updates_flat_list(
            std::move(root),
            db,
            prefix,
            version,
            make_update(kv_alloc[0], kv_alloc[0]));
        EXPECT_TRUE(db.find(root, prefix + kv_alloc[0], version).has_value());
        EXPECT_EQ(db.get_earliest_version(), new_version_begin);
        EXPECT_EQ(db.get_latest_version(), version);
    }
}

TEST_F(OnDiskDbWithFileFixture, move_trie_causes_discontinuous_history)
{
    EXPECT_EQ(db.get_history_length(), MPT_TEST_HISTORY_LENGTH);
    AsyncIOContext io_ctx{ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
    Db ro_db{io_ctx};
    EXPECT_EQ(ro_db.get_history_length(), MPT_TEST_HISTORY_LENGTH);

    // continuous upsert() and move_trie_version_forward() leads to
    // discontinuity in history
    auto const &kv = fixed_updates::kv;
    auto const prefix = 0x00_bytes;
    uint64_t block_id = 0;

    // Upsert the same data in block 0 - 10
    for (; block_id <= 10; ++block_id) {
        root = upsert_updates_flat_list(
            std::move(root),
            db,
            prefix,
            block_id,
            make_update(kv[0].first, kv[0].second),
            make_update(kv[1].first, kv[1].second));
        EXPECT_TRUE(db.find(prefix + kv[0].first, block_id).has_value());
        EXPECT_TRUE(db.find(prefix + kv[1].first, block_id).has_value());

        // ro_db
        auto const ro_root = ro_db.load_root_for_version(block_id);
        EXPECT_EQ(
            db_get(ro_db, ro_root, prefix + kv[0].first, block_id).value(),
            kv[0].second);
        EXPECT_EQ(
            db_get(ro_db, ro_root, prefix + kv[1].first, block_id).value(),
            kv[1].second);
        EXPECT_EQ(
            db_get_data(ro_db, ro_root, prefix, block_id).value(),
            0x05a697d6698c55ee3e4d472c4907bca2184648bcfdd0e023e7ff7089dc984e7e_bytes);
    }
    block_id = 10;
    EXPECT_EQ(ro_db.get_earliest_version(), 0);
    EXPECT_EQ(ro_db.get_latest_version(), block_id);

    // Upsert again at block 10
    root = upsert_updates_flat_list(
        std::move(root),
        db,
        prefix,
        block_id,
        make_update(kv[2].first, kv[2].second),
        make_update(kv[3].first, kv[3].second));
    {
        auto const ro_root = ro_db.load_root_for_version(block_id);
        EXPECT_EQ(
            db_get(ro_db, ro_root, prefix + kv[2].first, block_id).value(),
            kv[2].second);
        EXPECT_EQ(
            db_get(ro_db, ro_root, prefix + kv[3].first, block_id).value(),
            kv[3].second);
        EXPECT_EQ(
            db_get_data(ro_db, ro_root, prefix, block_id).value(),
            0x22f3b7fc4b987d8327ec4525baf4cb35087a75d9250a8a3be45881dd889027ad_bytes);
    }
    EXPECT_EQ(ro_db.get_earliest_version(), 0);
    EXPECT_EQ(ro_db.get_latest_version(), block_id);

    // Move trie version to a later dest_block_id, which invalidates some
    // but not all history versions
    uint64_t const dest_block_id = ro_db.get_history_length() + 5;
    db.move_trie_version_forward(block_id, dest_block_id);

    // Now valid version are 6-9, 1005 (MPT_TEST_HISTORY_LENGTH+5)
    EXPECT_EQ(ro_db.get_latest_version(), dest_block_id);
    EXPECT_EQ(
        ro_db.get_earliest_version(),
        dest_block_id - ro_db.get_history_length() + 1);

    // src block 10 should be invalid
    EXPECT_TRUE(ro_db.find(prefix, block_id).has_error());

    // block before earliest block id should be invalid
    for (uint64_t i = 0; i < ro_db.get_earliest_version(); ++i) {
        EXPECT_TRUE(ro_db.find(prefix, i).has_error());
    }

    // block before `block_id` that being moved from should still work
    for (auto i = ro_db.get_earliest_version(); i < block_id; ++i) {
        auto const ro_root = ro_db.load_root_for_version(i);
        EXPECT_EQ(
            db_get(ro_db, ro_root, prefix + kv[0].first, i).value(),
            kv[0].second);
        EXPECT_EQ(
            db_get(ro_db, ro_root, prefix + kv[1].first, i).value(),
            kv[1].second);
        EXPECT_EQ(
            db_get_data(ro_db, ro_root, prefix, i).value(),
            0x05a697d6698c55ee3e4d472c4907bca2184648bcfdd0e023e7ff7089dc984e7e_bytes);
    }

    // More empty upserts to invalidate the version at front
    block_id = dest_block_id;
    root = db.load_root_for_version(dest_block_id);
    for (auto lower_bound = db.get_earliest_version(); lower_bound <= 10;
         ++lower_bound) {
        ++block_id;
        root = upsert_updates_flat_list(std::move(root), db, prefix, block_id);
    }
    auto const max_block_id = block_id;
    EXPECT_EQ(
        db_get_data(
            ro_db,
            ro_db.load_root_for_version(max_block_id),
            prefix,
            max_block_id)
            .value(),
        0x22f3b7fc4b987d8327ec4525baf4cb35087a75d9250a8a3be45881dd889027ad_bytes);
    EXPECT_EQ(ro_db.get_earliest_version(), dest_block_id);
    EXPECT_EQ(ro_db.get_latest_version(), max_block_id);

    // Jump way far ahead, which erases all histories
    uint64_t const far_dest_block_id = ro_db.get_history_length() * 3;
    db.move_trie_version_forward(db.get_latest_version(), far_dest_block_id);
    root = db.load_root_for_version(far_dest_block_id);
    EXPECT_EQ(
        db_get(db, root, prefix + kv[2].first, far_dest_block_id).value(),
        kv[2].second);
    EXPECT_EQ(
        db_get(db, root, prefix + kv[3].first, far_dest_block_id).value(),
        kv[3].second);
    EXPECT_EQ(
        db_get_data(db, root, prefix, far_dest_block_id).value(),
        0x22f3b7fc4b987d8327ec4525baf4cb35087a75d9250a8a3be45881dd889027ad_bytes);

    // only history version
    EXPECT_EQ(ro_db.get_latest_version(), far_dest_block_id);
    EXPECT_EQ(ro_db.get_earliest_version(), far_dest_block_id);
}

TEST_F(OnDiskDbWithFileFixture, move_trie_version_forward_within_history_range)
{
    EXPECT_EQ(db.get_history_length(), MPT_TEST_HISTORY_LENGTH);
    AsyncIOContext io_ctx{ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
    Db const ro_db{io_ctx};
    EXPECT_EQ(ro_db.get_history_length(), MPT_TEST_HISTORY_LENGTH);

    auto const &kv = fixed_updates::kv;
    auto const prefix = 0x00_bytes;
    uint64_t block_id = 0;
    uint64_t const max_block_id = 10;

    // Upsert the same data in block 0 - 10
    for (; block_id <= max_block_id; ++block_id) {
        root = upsert_updates_flat_list(
            std::move(root),
            db,
            prefix,
            block_id,
            make_update(kv[0].first, kv[0].second),
            make_update(kv[1].first, kv[1].second));
        EXPECT_TRUE(db.find(root, prefix + kv[0].first, block_id).has_value());
        EXPECT_TRUE(db.find(root, prefix + kv[1].first, block_id).has_value());
    }
    EXPECT_EQ(ro_db.get_latest_version(), max_block_id);
    EXPECT_EQ(ro_db.get_earliest_version(), 0);

    // Move trie version within history length, which will not invalidate any
    // versions
    uint64_t const dest_block_id = max_block_id + 5;
    db.move_trie_version_forward(max_block_id, dest_block_id);

    EXPECT_EQ(ro_db.get_latest_version(), dest_block_id);
    EXPECT_EQ(ro_db.get_earliest_version(), 0);
    EXPECT_TRUE(ro_db.find({}, max_block_id).has_error());
    EXPECT_TRUE(ro_db.find({}, dest_block_id).has_value());
}

TEST_F(
    OnDiskDbWithFileFixture,
    move_trie_version_forward_clear_history_versions_out_of_range)
{
    EXPECT_EQ(db.get_history_length(), MPT_TEST_HISTORY_LENGTH);
    AsyncIOContext io_ctx{ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
    Db const ro_db{io_ctx};
    EXPECT_EQ(ro_db.get_history_length(), MPT_TEST_HISTORY_LENGTH);

    auto const &kv = fixed_updates::kv;
    auto const prefix = 0x00_bytes;
    uint64_t block_id = 0;

    // Upsert the same data in block 0 - 10
    for (; block_id <= 10; ++block_id) {
        root = upsert_updates_flat_list(
            std::move(root),
            db,
            prefix,
            block_id,
            make_update(kv[0].first, kv[0].second),
            make_update(kv[1].first, kv[1].second));
        EXPECT_TRUE(db.find(root, prefix + kv[0].first, block_id).has_value());
        EXPECT_TRUE(db.find(root, prefix + kv[1].first, block_id).has_value());
    }

    // Move trie version to a later dest_block_id, which invalidates some
    // but not all history versions
    uint64_t const dest_block_id = ro_db.get_history_length() + 5;
    db.move_trie_version_forward(db.get_latest_version(), dest_block_id);

    // Now valid version are 6-9, 1005 (MPT_TEST_HISTORY_LENGTH+5)
    EXPECT_EQ(ro_db.get_latest_version(), dest_block_id);
    auto const earliest_block_id = ro_db.get_earliest_version();
    EXPECT_EQ(
        earliest_block_id, dest_block_id - ro_db.get_history_length() + 1);

    // src block 10 should be invalid
    EXPECT_TRUE(ro_db.find(prefix, block_id).has_error());

    // recreate db with longer history length to simulate dynamic history length
    // adjustment, verify earliest db version remains unchanged
    db.~Db();
    auto new_config = this->config;
    new_config.fixed_history_length = 65536;
    new_config.append = true;
    new (&db) Db(std::make_unique<StateMachineAlwaysMerkle>(), new_config);
    EXPECT_EQ(ro_db.get_latest_version(), dest_block_id);
    EXPECT_EQ(ro_db.get_earliest_version(), earliest_block_id);
}

TEST_F(OnDiskDbWithFileFixture, reset_history_length_concurrent)
{
    std::atomic<bool> done{false};
    AsyncIOContext io_ctx{ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
    Db ro_db{io_ctx};
    auto const prefix = 0x00_bytes;

    // fille rwdb with some blocks
    auto const &kv = fixed_updates::kv;
    for (uint64_t block_id = 0; block_id < MPT_TEST_HISTORY_LENGTH;
         ++block_id) {
        root = upsert_updates_flat_list(
            std::move(root),
            db,
            prefix,
            block_id,
            make_update(kv[0].first, kv[0].second));
    }

    EXPECT_EQ(ro_db.get_history_length(), MPT_TEST_HISTORY_LENGTH);
    EXPECT_EQ(ro_db.get_latest_version(), MPT_TEST_HISTORY_LENGTH - 1);
    auto const res = ro_db.find(prefix + kv[0].first, 0);
    ASSERT_TRUE(res.has_value());
    EXPECT_EQ(res.value().node->value(), kv[0].second);

    uint64_t const end_history_length =
        MPT_TEST_HISTORY_LENGTH - MPT_TEST_HISTORY_LENGTH / 2;
    uint64_t const expected_earliest_block =
        MPT_TEST_HISTORY_LENGTH - end_history_length;

    // ro db starts reading from block 0, increment read block id when fail
    // reading current block
    auto ro_query = [&] {
        uint64_t read_block_id = 0;
        while (!done.load(std::memory_order_acquire)) {
            auto const get_res =
                ro_db.find(prefix + kv[0].first, read_block_id);
            if (get_res.has_error()) {
                ++read_block_id;
            }
            else {
                EXPECT_EQ(get_res.value().node->value(), kv[0].second);
            }
        } // update has finished
        EXPECT_EQ(ro_db.get_earliest_version(), expected_earliest_block);
        std::cout << "Reader thread finished. Currently reading block "
                  << read_block_id << ". Earliest block number is "
                  << ro_db.get_earliest_version() << std::endl;
        EXPECT_LE(read_block_id, ro_db.get_earliest_version());

        while (ro_db.find(prefix + kv[0].first, read_block_id).has_error()) {
            ++read_block_id;
        }
        EXPECT_EQ(read_block_id, expected_earliest_block);
        EXPECT_EQ(ro_db.get_history_length(), end_history_length);
    };

    // start read thread
    std::thread reader(ro_query);

    // current thread starts to shorten history
    config.append = true;
    while (config.fixed_history_length > end_history_length) {
        config.fixed_history_length = *config.fixed_history_length - 1;
        Db const new_db{std::make_unique<StateMachineAlwaysMerkle>(), config};
        EXPECT_EQ(new_db.get_history_length(), config.fixed_history_length);
        EXPECT_EQ(new_db.get_latest_version(), MPT_TEST_HISTORY_LENGTH - 1);
    }

    EXPECT_EQ(ro_db.get_history_length(), end_history_length);
    EXPECT_EQ(ro_db.get_earliest_version(), expected_earliest_block);

    done.store(true, std::memory_order_release);
    reader.join();
    std::cout << "Writer finished. History length is shortened to "
              << db.get_history_length() << ". Max version in rwdb is "
              << db.get_latest_version() << ", min version in rwdb is "
              << db.get_earliest_version() << std::endl;
}

TEST_F(OnDiskDbWithFileFixture, rwdb_reset_history_length)
{
    EXPECT_EQ(db.get_history_length(), MPT_TEST_HISTORY_LENGTH);

    // Insert more than history length number of blocks
    auto const &kv = fixed_updates::kv;
    auto const prefix = 0x00_bytes;
    uint64_t const max_block_id = MPT_TEST_HISTORY_LENGTH + 10;
    for (uint64_t block_id = 0; block_id <= max_block_id; ++block_id) {
        root = upsert_updates_flat_list(
            std::move(root),
            db,
            prefix,
            block_id,
            make_update(kv[0].first, kv[0].second),
            make_update(kv[1].first, kv[1].second));
    }

    EXPECT_TRUE(db.find(prefix + kv[1].first, 0).has_error());
    EXPECT_TRUE(db.find(prefix + kv[1].first, max_block_id).has_value());
    auto const min_block_num_before =
        max_block_id - MPT_TEST_HISTORY_LENGTH + 1;
    EXPECT_EQ(db.get_earliest_version(), min_block_num_before);
    EXPECT_TRUE(
        db.find(prefix + kv[1].first, min_block_num_before).has_value());

    AsyncIOContext io_ctx{ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
    Db const ro_db{io_ctx};
    EXPECT_EQ(ro_db.get_history_length(), MPT_TEST_HISTORY_LENGTH);
    EXPECT_TRUE(ro_db.find(prefix + kv[1].first, 0).has_error());
    EXPECT_TRUE(ro_db.find(prefix + kv[1].first, max_block_id).has_value());
    EXPECT_EQ(
        ro_db.get_earliest_version(),
        max_block_id - MPT_TEST_HISTORY_LENGTH + 1);
    EXPECT_TRUE(ro_db.find(prefix + kv[1].first, ro_db.get_earliest_version())
                    .has_value());

    // Reopen rwdb with a shorter history length
    config.fixed_history_length = MPT_TEST_HISTORY_LENGTH / 2;
    config.append = true;
    {
        Db const new_rw{std::make_unique<StateMachineAlwaysMerkle>(), config};
        EXPECT_EQ(new_rw.get_history_length(), config.fixed_history_length);
        EXPECT_EQ(new_rw.get_latest_version(), max_block_id);
    }
    EXPECT_EQ(ro_db.get_history_length(), config.fixed_history_length);
    EXPECT_EQ(ro_db.get_latest_version(), max_block_id);
    EXPECT_TRUE(ro_db.find(prefix + kv[1].first, max_block_id).has_value());
    EXPECT_TRUE(
        ro_db.find(prefix + kv[1].first, min_block_num_before).has_error());
    auto const min_block_num_after =
        max_block_id - *config.fixed_history_length + 1;
    EXPECT_EQ(ro_db.get_earliest_version(), min_block_num_after);
    EXPECT_TRUE(
        ro_db.find(prefix + kv[1].first, min_block_num_after).has_value());
    EXPECT_TRUE(
        ro_db.find(prefix + kv[1].first, min_block_num_after - 1).has_error());

    // Reopen rwdb with a longer history length
    config.fixed_history_length = MPT_TEST_HISTORY_LENGTH;
    Db const new_rw{std::make_unique<StateMachineAlwaysMerkle>(), config};
    EXPECT_EQ(new_rw.get_history_length(), config.fixed_history_length);
    EXPECT_EQ(new_rw.get_earliest_version(), min_block_num_after);
    EXPECT_EQ(ro_db.get_history_length(), config.fixed_history_length);
    EXPECT_EQ(ro_db.get_earliest_version(), min_block_num_after);
    EXPECT_EQ(ro_db.get_latest_version(), max_block_id);
    EXPECT_TRUE(
        ro_db.find(prefix + kv[1].first, min_block_num_before).has_error());
    // Inserts more blocks
    auto const new_max_block_id =
        min_block_num_after + *config.fixed_history_length - 1;
    for (uint64_t block_id = max_block_id + 1; block_id <= new_max_block_id;
         ++block_id) {
        root = upsert_updates_flat_list(
            std::move(root),
            db,
            prefix,
            block_id,
            make_update(kv[0].first, kv[0].second),
            make_update(kv[1].first, kv[1].second));
    }
    EXPECT_EQ(ro_db.get_latest_version(), new_max_block_id);
    EXPECT_EQ(ro_db.get_earliest_version(), min_block_num_after);
}

TYPED_TEST(DbTest, scalability)
{
    static constexpr size_t COUNT = 1000000;
    static constexpr size_t MAX_CONCURRENCY = 32;
    static constexpr uint64_t BLOCK_ID = 0x123;
    std::vector<monad::byte_string> keys;
    {
        std::vector<monad::mpt::Update> updates;
        keys.reserve(COUNT);
        updates.reserve(COUNT);
        monad::small_prng rand;
        UpdateList ul;
        for (size_t n = 0; n < COUNT; n++) {
            monad::byte_string key(16, 0);
            auto *key_ = (uint32_t *)key.data();
            key_[0] = rand();
            key_[1] = rand();
            key_[2] = rand();
            key_[3] = rand();
            keys.emplace_back(std::move(key));
            updates.emplace_back(make_update(keys.back(), keys.back()));
            ul.push_front(updates.back());
        }
        this->root =
            this->db.upsert(std::move(this->root), std::move(ul), BLOCK_ID);
    }
    std::vector<std::thread> threads;
    std::vector<::boost::fibers::fiber> fibers;
    threads.reserve(MAX_CONCURRENCY);
    fibers.reserve(MAX_CONCURRENCY);
    for (size_t n = 1; n <= MAX_CONCURRENCY; n <<= 1) {
        std::cout << "\n   Testing " << n
                  << " kernel threads concurrently doing Db::find() ..."
                  << std::endl;
        threads.clear();
        std::atomic<size_t> latch(0);
        std::atomic<uint32_t> ops(0);
        for (size_t i = 0; i < n; i++) {
            threads.emplace_back(
                [&](size_t myid) {
                    monad::small_prng rand{uint32_t(myid)};
                    latch++;
                    while (latch != 0) {
                        ::boost::this_fiber::yield();
                    }
                    while (latch.load(std::memory_order_relaxed) == 0) {
                        size_t const idx = rand() % COUNT;
                        auto const r =
                            this->db.find(this->root, keys[idx], BLOCK_ID);
                        MONAD_ASSERT(r);
                        ops.fetch_add(1, std::memory_order_relaxed);
                        ::boost::this_fiber::yield();
                    }
                    latch++;
                },
                i);
        }
        while (latch < n) {
            ::boost::this_fiber::yield();
        }
        auto begin = std::chrono::steady_clock::now();
        latch = 0;
        {
            auto const deadline =
                std::chrono::steady_clock::now() + std::chrono::seconds(5);
            while (std::chrono::steady_clock::now() < deadline) {
                ::boost::this_fiber::yield();
            }
        }
        latch = 1;
        auto end = std::chrono::steady_clock::now();
        std::cout << "      Did "
                  << (1000000.0 * ops /
                      double(
                          std::chrono::duration_cast<std::chrono::microseconds>(
                              end - begin)
                              .count()))
                  << " ops/sec." << std::endl;
        std::cout << "      Awaiting threads to exit ..." << std::endl;
        while (latch < n + 1) {
            ::boost::this_fiber::yield();
        }
        std::cout << "      Joining ..." << std::endl;
        for (auto &i : threads) {
            i.join();
        }

        std::cout << "   Testing " << n
                  << " fibers concurrently doing Db::find() ..." << std::endl;
        fibers.clear();
        latch = 0;
        ops = 0;
        for (size_t i = 0; i < n; i++) {
            fibers.emplace_back(
                [&](size_t myid) {
                    monad::small_prng rand{uint32_t(myid)};
                    latch++;
                    while (latch != 0) {
                        ::boost::this_fiber::yield();
                    }
                    while (latch.load(std::memory_order_relaxed) == 0) {
                        size_t const idx = rand() % COUNT;
                        auto const r =
                            this->db.find(this->root, keys[idx], BLOCK_ID);
                        MONAD_ASSERT(r);
                        ops.fetch_add(1, std::memory_order_relaxed);
                        ::boost::this_fiber::yield();
                    }
                    latch++;
                },
                i);
        }
        while (latch < n) {
            ::boost::this_fiber::yield();
        }
        begin = std::chrono::steady_clock::now();
        latch = 0;
        {
            auto const deadline =
                std::chrono::steady_clock::now() + std::chrono::seconds(5);
            while (std::chrono::steady_clock::now() < deadline) {
                ::boost::this_fiber::yield();
            }
        }
        latch = 1;
        end = std::chrono::steady_clock::now();
        std::cout << "      Did "
                  << (1000000.0 * ops /
                      double(
                          std::chrono::duration_cast<std::chrono::microseconds>(
                              end - begin)
                              .count()))
                  << " ops/sec." << std::endl;
        std::cout << "      Awaiting fibers to exit ..." << std::endl;
        while (latch < n + 1) {
            ::boost::this_fiber::yield();
        }
        std::cout << "      Joining ..." << std::endl;
        for (auto &i : fibers) {
            ::boost::this_fiber::yield();
            i.join();
        }
    }
}

TEST_F(OnDiskDbWithFileFixture, move_trie_version_forward_updates_auto_expire)
{
    // After upsert at version 0 and move_trie_version_forward
    // to 1000, auto_expire_version_metadata should be updated to 1000 (not
    // remain at 0).
    auto const prefix = 0x00_bytes;
    auto const key0 = 0x0000000000000000_bytes;

    root = upsert_updates_flat_list(
        nullptr, db, prefix, 0, make_update(key0, key0));

    // After upsert at version 0, auto_expire_version_metadata should be 0
    EXPECT_EQ(
        test::DbAccessor::aux(db)
            .metadata_ctx()
            .get_auto_expire_version_metadata(monad::mpt::timeline_id::primary),
        0);

    // Move trie from version 0 to version 1000
    constexpr uint64_t start_version = 1000;
    db.move_trie_version_forward(0, start_version);

    // After move, auto_expire_version_metadata should be updated to 1000
    EXPECT_EQ(
        test::DbAccessor::aux(db)
            .metadata_ctx()
            .get_auto_expire_version_metadata(monad::mpt::timeline_id::primary),
        start_version)
        << "auto_expire_version_metadata should be moved forward with "
           "move_trie_version_forward";
}

TEST_F(OnDiskDbWithFileFixture, timeline_lifecycle_activate_deactivate)
{
    // Insert data on primary timeline
    auto const k1 = 0x12345678_bytes;
    auto u1 = make_update(k1, k1);
    UpdateList ul;
    ul.push_front(u1);
    root = db.upsert(std::move(root), std::move(ul), 0);
    ASSERT_NE(root, nullptr);

    // Initially only primary is active
    EXPECT_TRUE(db.timeline_active(timeline_id::primary));
    EXPECT_FALSE(db.timeline_active(timeline_id::secondary));

    // Activate secondary timeline (starts empty; first upsert seeds it)
    {
        auto const secondary_db = db.activate_secondary_timeline(
            std::make_unique<StateMachineAlwaysEmpty>());
        EXPECT_TRUE(db.timeline_active(timeline_id::secondary));
    }

    // Deactivate
    db.deactivate_secondary_timeline();
    EXPECT_FALSE(db.timeline_active(timeline_id::secondary));
}

TEST_F(OnDiskDbWithFileFixture, timeline_lifecycle_dual_upsert)
{
    // Insert data on primary timeline
    auto const k1 = 0x12345678_bytes;
    auto u1 = make_update(k1, k1);
    UpdateList ul;
    ul.push_front(u1);
    root = db.upsert(std::move(root), std::move(ul), 0);
    ASSERT_NE(root, nullptr);

    // Activate secondary with a different compute
    auto secondary_db = db.activate_secondary_timeline(
        std::make_unique<StateMachineAlwaysEmpty>());

    // Upsert the same data on secondary timeline
    auto const k2 = 0x22345678_bytes;
    auto u2 = make_update(k2, k2);
    UpdateList ul2;
    ul2.push_front(u2);

    // Upsert to primary
    auto const primary_root = db.upsert(root, std::move(ul2), 1);
    ASSERT_NE(primary_root, nullptr);

    // Upsert same data to secondary
    auto u3 = make_update(k2, k2);
    UpdateList ul3;
    ul3.push_front(u3);
    Node::SharedPtr secondary_root;
    secondary_root =
        secondary_db.upsert(std::move(secondary_root), std::move(ul3), 1);
    ASSERT_NE(secondary_root, nullptr);

    // Both roots should exist
    EXPECT_NE(primary_root.get(), secondary_root.get());

    // Cleanup: destroy secondary Db first, then deactivate
    {
        Db const moved_out = std::move(secondary_db);
        (void)moved_out;
    }
    db.deactivate_secondary_timeline();
}

TEST(OnDiskDb, every_upsert_publishes_to_the_configured_stats_sidecar)
{
    auto const path = MONAD_ASYNC_NAMESPACE::working_temporary_directory() /
                      ("monad_db_stats_ondisk_" + std::to_string(::getpid()));
    std::filesystem::remove(path);
    auto const remove_sidecar = monad::make_scope_exit(
        [&]() noexcept { std::filesystem::remove(path); });

    Db db{
        std::make_unique<StateMachineAlwaysMerkle>(),
        OnDiskDbConfig{
            .fixed_history_length = MPT_TEST_HISTORY_LENGTH,
            .stats_file_path = path}};
    auto const reader = DbStatsReader::open(path);
    ASSERT_TRUE(reader.has_value());

    auto const upsert_and_read = [&](uint64_t const version,
                                     Node::SharedPtr root) {
        auto [bytes_alloc, updates_alloc] =
            prepare_random_updates(10, static_cast<unsigned>(version) * 10);
        UpdateList ls;
        for (auto &u : updates_alloc) {
            ls.push_front(u);
        }
        root = db.upsert(std::move(root), std::move(ls), version);
        auto const published = reader->read_update_stats();
        EXPECT_TRUE(published.has_value());
        return std::make_pair(
            std::move(root),
            published ? published->nodes_created_or_updated : 0);
    };

    auto [root, after_first] = upsert_and_read(0, Node::SharedPtr{});
    ASSERT_NE(root, nullptr);
    auto const [root2, after_second] = upsert_and_read(1, std::move(root));

    // Growth across two upserts, not just a non-zero reading: a publish that
    // only ran on the first upsert, or that wrote a constant, passes the
    // weaker check.
    EXPECT_GE(after_first, 10u);
    EXPECT_GT(after_second, after_first);
}

TEST(OnDiskDb, opens_when_the_stats_sidecar_cannot_be_created)
{
    // The sidecar is observability; a path the db cannot write must cost the
    // operator their metrics and nothing else.
    Db db{
        std::make_unique<StateMachineAlwaysMerkle>(),
        OnDiskDbConfig{
            .fixed_history_length = MPT_TEST_HISTORY_LENGTH,
            .stats_file_path = "/nonexistent-directory/monad_db_stats"}};

    auto [bytes_alloc, updates_alloc] = prepare_random_updates(10);
    UpdateList ls;
    for (auto &u : updates_alloc) {
        ls.push_front(u);
    }
    auto const root = db.upsert({}, std::move(ls), 0);
    EXPECT_NE(root, nullptr);
    EXPECT_FALSE(DbStatsReader::open("/nonexistent-directory/monad_db_stats")
                     .has_value());
}

namespace
{
    std::optional<monad::mpt::detail::ThreadIdleSlot>
    thread_idle_slot(DbStatsReader const &reader, char const *const name)
    {
        auto const section = reader.read_thread_idle();
        if (!section.has_value()) {
            return std::nullopt;
        }
        for (uint32_t i = 0; i < section->count; ++i) {
            if (std::strcmp(section->slots[i].name, name) == 0) {
                return section->slots[i];
            }
        }
        return std::nullopt;
    }

    std::optional<monad::mpt::detail::ThreadIdleSlot>
    await_thread_idle_slot(DbStatsReader const &reader, char const *const name)
    {
        auto const deadline =
            std::chrono::steady_clock::now() + std::chrono::seconds(3);
        auto slot = thread_idle_slot(reader, name);
        while (!slot.has_value() &&
               std::chrono::steady_clock::now() < deadline) {
            std::this_thread::sleep_for(std::chrono::milliseconds(10));
            slot = thread_idle_slot(reader, name);
        }
        return slot;
    }

    // The writer creates the section empty before its first publish.
    std::optional<monad::mpt::detail::ThreadIdleSection>
    await_thread_idle_publish(DbStatsReader const &reader)
    {
        auto const deadline =
            std::chrono::steady_clock::now() + std::chrono::seconds(3);
        auto section = reader.read_thread_idle();
        while ((!section.has_value() || section->count == 0) &&
               std::chrono::steady_clock::now() < deadline) {
            std::this_thread::sleep_for(std::chrono::milliseconds(10));
            section = reader.read_thread_idle();
        }
        return section;
    }

    std::filesystem::path stats_sidecar_path()
    {
        auto path = MONAD_ASYNC_NAMESPACE::working_temporary_directory() /
                    ("monad_db_stats_idle_" + std::to_string(::getpid()));
        std::filesystem::remove(path);
        return path;
    }

    OnDiskDbConfig
    sqpoll_db_config(std::filesystem::path const &stats_file_path)
    {
        return OnDiskDbConfig{
            .sq_thread_cpu = 0,
            .fixed_history_length = MPT_TEST_HISTORY_LENGTH,
            .stats_file_path = stats_file_path};
    }

    bool kernel_reports_sqpoll_times()
    {
        return monad::io::Ring{monad::io::RingConfig{2, 0}}
            .sqpoll_times()
            .has_value();
    }

    void expect_idle_advances_while_db_is_idle(char const *const slot_name)
    {
        auto const path = stats_sidecar_path();
        auto const remove_sidecar = monad::make_scope_exit(
            [&]() noexcept { std::filesystem::remove(path); });
        Db const db{
            std::make_unique<StateMachineAlwaysMerkle>(),
            sqpoll_db_config(path)};
        auto const reader = DbStatsReader::open(path);
        ASSERT_TRUE(reader.has_value());

        auto const first = await_thread_idle_slot(*reader, slot_name);
        ASSERT_TRUE(first.has_value())
            << "no " << slot_name << " publish within 3 s";

        // Blocks stop arriving exactly when the node is idlest; a value frozen
        // until the next upsert would read as fully busy.
        //
        // Poll for the advance instead of sleeping a fixed time. A sleeping
        // worker publishes late, so publishes can be almost two intervals
        // apart, and the first two differ by slightly less than one interval
        // because the first value is sampled after the instant the interval
        // is timed from. A read that overlaps a publish comes back empty;
        // poll past those too.
        auto const advance_deadline =
            std::chrono::steady_clock::now() + std::chrono::seconds(30);
        auto second = thread_idle_slot(*reader, slot_name);
        while ((!second.has_value() ||
                second->idle_ns - first->idle_ns < 1'000'000'000u) &&
               std::chrono::steady_clock::now() < advance_deadline) {
            std::this_thread::sleep_for(std::chrono::milliseconds(10));
            second = thread_idle_slot(*reader, slot_name);
        }
        ASSERT_TRUE(second.has_value());
        EXPECT_EQ(second->registered_at_ns, first->registered_at_ns);
        EXPECT_GE(second->idle_ns - first->idle_ns, 1'000'000'000u)
            << "published " << slot_name
            << " idle time did not advance by 1 s within 30 s";
    }
}

TEST(OnDiskDb, thread_idle_is_published_without_any_upserts)
{
    expect_idle_advances_while_db_is_idle("triedb rw");
}

TEST(OnDiskDb, sqpoll_thread_idle_is_published)
{
    if (!kernel_reports_sqpoll_times()) {
        GTEST_SKIP() << "kernel does not report SQPOLL thread times";
    }
    expect_idle_advances_while_db_is_idle("triedb sqpoll");
}

TEST(OnDiskDb, sqpoll_thread_idle_is_left_out_of_a_full_section)
{
    if (!kernel_reports_sqpoll_times()) {
        GTEST_SKIP() << "kernel does not report SQPOLL thread times";
    }
    std::vector<monad::ThreadIdleRegistry::Registration> fillers;
    while (true) {
        auto reg = monad::ThreadIdleRegistry::global().claim("filler");
        if (reg.counter() == nullptr) {
            break;
        }
        fillers.push_back(std::move(reg));
    }

    auto const path = stats_sidecar_path();
    auto const remove_sidecar = monad::make_scope_exit(
        [&]() noexcept { std::filesystem::remove(path); });
    Db const db{
        std::make_unique<StateMachineAlwaysMerkle>(), sqpoll_db_config(path)};
    auto const reader = DbStatsReader::open(path);
    ASSERT_TRUE(reader.has_value());

    auto const section = await_thread_idle_publish(*reader);
    ASSERT_TRUE(section.has_value()) << "no thread idle publish within 3 s";
    EXPECT_EQ(section->count, monad::ThreadIdleRegistry::MAX_THREADS);
    EXPECT_FALSE(thread_idle_slot(*reader, "triedb sqpoll").has_value());
}
