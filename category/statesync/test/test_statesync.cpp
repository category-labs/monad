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

#include <category/async/config.hpp>
#include <category/async/util.hpp>
#include <category/core/address.hpp>
#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/hex.hpp>
#include <category/core/keccak.hpp>
#include <category/crypto/keccak.h>
#include <category/execution/ethereum/chain/ethereum_mainnet.hpp>
#include <category/execution/ethereum/chain/genesis_state.hpp>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/rlp/block_rlp.hpp>
#include <category/execution/ethereum/core/rlp/bytes_rlp.hpp>
#include <category/execution/ethereum/db/db.hpp>
#include <category/execution/ethereum/db/state_machine_init.hpp>
#include <category/execution/ethereum/db/test/commit_simple.hpp>
#include <category/execution/ethereum/db/trie_db.hpp>
#include <category/execution/ethereum/db/util.hpp>
#include <category/execution/ethereum/rlp/encode2.hpp>
#include <category/execution/ethereum/state2/state_deltas.hpp>
#include <category/execution/ethereum/types/incarnation.hpp>
#include <category/execution/monad/db/state_machine_init.hpp>
#include <category/execution/monad/db/storage_page.hpp>
#include <category/mpt/db.hpp>
#include <category/mpt/db_metadata_context.hpp>
#include <category/mpt/detail/timeline.hpp>
#include <category/mpt/nibbles_view.hpp>
#include <category/mpt/ondisk_db_config.hpp>
#include <category/mpt/state_machine_kind.hpp>
#include <category/mpt/trie.hpp>
#include <category/mpt/util.hpp>
#include <category/statesync/statesync_client.h>
#include <category/statesync/statesync_client_context.hpp>
#include <category/statesync/statesync_cursor.hpp>
#include <category/statesync/statesync_messages.h>
#include <category/statesync/statesync_protocol.hpp>
#include <category/statesync/statesync_server.h>
#include <category/statesync/statesync_server_context.hpp>
#include <category/statesync/statesync_version.h>
#include <category/vm/code.hpp>
#include <test_resource_data.h>

#include <gtest/gtest.h>

#include <algorithm>
#include <compare>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <deque>
#include <filesystem>
#include <initializer_list>
#include <limits>
#include <memory>
#include <optional>
#include <ostream>
#include <semaphore>
#include <stdlib.h>
#include <string>
#include <sys/sysinfo.h>
#include <thread>
#include <unistd.h>
#include <utility>
#include <vector>

using namespace monad;
using namespace monad::mpt;
using namespace monad::test;

namespace monad::mpt::test
{
    // Friend-of-Db accessor: lets the temp-db helper stamp the persisted
    // state_machine_kind on a fresh pool, simulating what monad-mpt --create
    // --state-machine monad does in production.
    struct DbAccessor
    {
        static UpdateAux &aux(Db &db)
        {
            return const_cast<UpdateAux &>(db.aux());
        }
    };
}

struct monad_statesync_client
{
    std::deque<monad_sync_request> rqs{};
    bool success{true};
};

struct monad_statesync_server_network
{
    monad_statesync_client *client;
    monad_statesync_client_context *cctx;
    byte_string buf;
    // Set: serve each pass the client asks for in segments within this
    // budget.
    std::optional<monad_sync_budget> segment_budget{};
    uint32_t segment_version{MONAD_STATESYNC_VERSION_1_4};
    // where the pass at the front of client->rqs resumes
    std::optional<monad_sync_cursor> resume{};
    bool in_segment{false};
    // The upserts of the segment in progress, or else of the last one; the
    // harness applies none of them until the segment has ended.
    std::vector<std::pair<monad_sync_type, byte_string>> segment{};
    std::optional<monad_sync_segment_done> segment_done{};
    size_t segments_served{0};
    size_t pushes_served{0};
};

namespace
{
    GenesisState const GENESIS_STATE = EthereumMainnet{}.get_genesis_state();

    std::filesystem::path tmp_dbname()
    {
        std::filesystem::path dbname(
            MONAD_ASYNC_NAMESPACE::working_temporary_directory() /
            "monad_statesync_test_XXXXXX");
        int const fd = ::mkstemp((char *)dbname.native().data());
        MONAD_ASSERT(fd != -1);
        MONAD_ASSERT(
            -1 !=
            ::ftruncate(fd, static_cast<off_t>(8ULL * 1024 * 1024 * 1024)));
        ::close(fd);
        char const *const path = dbname.c_str();
        // Stamp the kind so a later open via Db(OnDiskDbConfig const&), which
        // monad_statesync_client_context uses internally, finds a valid kind.
        mpt::Db db{
            std::make_unique<MonadOnDiskMachine>(),
            mpt::OnDiskDbConfig{
                .append = false, .dbname_path = path, .chunk_capacity = 24}};
        monad::mpt::test::DbAccessor::aux(db)
            .metadata_ctx()
            .set_state_machine_kind(
                timeline_id::primary, state_machine_kind::monad);
        return dbname;
    }

    void statesync_send_request(
        monad_statesync_client *const client, monad_sync_request const rq)
    {
        EXPECT_EQ(rq.until, rq.target);
        client->rqs.push_back(rq);
    }

    void handle_target(
        monad_statesync_client_context *const ctx, BlockHeader const &hdr)
    {
        auto const rlp = rlp::encode_block_header(hdr);
        monad_statesync_client_handle_target(ctx, rlp.data(), rlp.size());
    }

    // A peer below 1.3 cannot decode the page records a segment carries.
    bool serves_in_segments(
        monad_statesync_server_network const &net, monad_sync_request const &rq)
    {
        return net.segment_budget.has_value() &&
               rq.version >= MONAD_STATESYNC_VERSION_1_3;
    }

    ssize_t statesync_server_recv(
        monad_statesync_server_network *const net, unsigned char *const buf,
        size_t const len)
    {
        MONAD_ASSERT(!net->client->rqs.empty());
        auto const &rq = net->client->rqs.front();
        bool const segmented = serves_in_segments(*net, rq);
        if (len == 1) {
            auto const type =
                segmented ? SYNC_TYPE_SEGMENT_REQUEST : SYNC_TYPE_REQUEST;
            std::memcpy(buf, &type, 1);
        }
        else if (segmented) {
            EXPECT_EQ(len, sizeof(monad_sync_segment_request));
            monad_sync_segment_request srq{
                .request = rq,
                .cursor = net->resume.value_or(start_cursor()),
                .budget = net->segment_budget.value()};
            srq.request.version = net->segment_version;
            std::memcpy(buf, &srq, sizeof(srq));
            net->in_segment = true;
            net->segment.clear();
        }
        else {
            EXPECT_EQ(len, sizeof(monad_sync_request));
            std::memcpy(buf, &rq, sizeof(monad_sync_request));
            net->client->rqs.pop_front();
            ++net->pushes_served;
        }
        return static_cast<ssize_t>(len);
    }

    void statesync_server_send_upsert(
        monad_statesync_server_network *const net, monad_sync_type const type,
        unsigned char const *const v1, uint64_t const size1,
        unsigned char const *const v2, uint64_t const size2)
    {
        net->buf.clear();
        if (v1 != nullptr) {
            net->buf.append(v1, size1);
        }
        if (v2 != nullptr) {
            net->buf.append(v2, size2);
        }
        if (net->in_segment) {
            net->segment.emplace_back(type, net->buf);
            return;
        }
        // TODO: prefixes have different protocols
        MONAD_ASSERT(monad_statesync_client_handle_upsert(
            net->cctx, 0, type, net->buf.data(), net->buf.size()));
    }

    void statesync_server_send_done(
        monad_statesync_server_network *const net, monad_sync_done const done)
    {
        net->client->success &= done.success;
        if (done.success) {
            monad_statesync_client_handle_done(net->cctx, done);
        }
    }

    // A segment's first upsert may exceed the budget on its own; any further
    // upsert must fit.
    void expect_within_budget(
        std::vector<std::pair<monad_sync_type, byte_string>> const &segment,
        monad_sync_budget const &budget)
    {
        if (segment.size() <= 1) {
            return;
        }
        EXPECT_LE(segment.size(), budget.upserts);
        uint64_t bytes = 0;
        for (auto const &[type, value] : segment) {
            bytes += value.size();
        }
        EXPECT_LE(bytes, budget.bytes);
    }

    void statesync_server_send_segment_done(
        monad_statesync_server_network *const net,
        monad_sync_segment_done const done)
    {
        MONAD_ASSERT(net->in_segment);
        net->in_segment = false;
        net->segment_done = done;
        ++net->segments_served;
        auto &rqs = net->client->rqs;
        auto const fail_pass = [net, &rqs] {
            net->client->success = false;
            rqs.pop_front();
            net->resume.reset();
        };
        if (done.status != SYNC_SEGMENT_MORE &&
            done.status != SYNC_SEGMENT_LAST) {
            fail_pass();
            return;
        }
        if (done.status == SYNC_SEGMENT_MORE) {
            auto const from = net->resume.value_or(start_cursor());
            if (!monad_statesync_client_cursor_advances(
                    &rqs.front(), &from, &done.next)) {
                ADD_FAILURE() << "segment did not move its pass forward";
                fail_pass();
                return;
            }
        }
        expect_within_budget(net->segment, net->segment_budget.value());
        for (auto const &[type, value] : net->segment) {
            MONAD_ASSERT(monad_statesync_client_handle_upsert(
                net->cctx, 0, type, value.data(), value.size()));
        }
        if (done.status == SYNC_SEGMENT_MORE) {
            net->resume = done.next;
            return;
        }
        auto const rq = rqs.front();
        rqs.pop_front();
        net->resume.reset();
        monad_statesync_client_handle_done(
            net->cctx,
            monad_sync_done{
                .success = true, .prefix = rq.prefix, .n = rq.until});
    }

    // Page-encoded server and client, each a single timeline.
    struct StateSyncHarness
    {
        std::filesystem::path cdbname;
        monad_statesync_client client;
        monad_statesync_client_context *cctx;
        std::filesystem::path sdbname;
        mpt::Db sdb;
        TrieDb stdb;
        monad_statesync_server_context sctx;
        mpt::AsyncIOContext io_ctx;
        mpt::Db ro;
        monad_statesync_server_network net;
        monad_statesync_server *server{};
        std::optional<monad_sync_budget> segment_budget{};
        uint32_t peer_version{};

        StateSyncHarness()
            : cdbname{tmp_dbname()}
            , cctx{nullptr}
            , sdbname{tmp_dbname()}
            , sdb{std::make_unique<MonadOnDiskMachine>(),
                  OnDiskDbConfig{
                      .append = true,
                      .dbname_path = sdbname,
                      .chunk_capacity = 24}}
            , stdb{sdb}
            , sctx{stdb}
            , io_ctx{mpt::ReadOnlyOnDiskDbConfig{.dbname_path = sdbname}}
            , ro{io_ctx}
        {
            MONAD_ASSERT(stdb.is_page_encoded());
            sctx.ro = &ro;
        }

        void init(uint32_t const peer_version = monad_statesync_version())
        {
            this->peer_version = peer_version;
            // Production C ABI (monad_statesync_client_context_create) does
            // this; tests that bypass the C ABI and call the C++ ctor
            // directly must populate the registry themselves.
            monad::register_ethereum_state_machines();
            monad::register_monad_state_machines();
            cctx = new monad_statesync_client_context{
                {cdbname},
                std::make_optional(static_cast<unsigned>(get_nprocs() - 1)),
                4,
                &client,
                &statesync_send_request};
            net = {
                .client = &client,
                .cctx = cctx,
                .segment_budget = segment_budget};
            for (size_t i = 0; i < monad_statesync_client_prefixes(); ++i) {
                monad_statesync_client_handle_new_peer(cctx, i, peer_version);
            }
            server = monad_statesync_server_create(
                &sctx,
                &net,
                &statesync_server_recv,
                &statesync_server_send_upsert,
                &statesync_server_send_done,
                &statesync_server_send_segment_done);
        }

        void run()
        {
            while (!client.rqs.empty()) {
                monad_statesync_server_run_once(server);
            }
        }

        ~StateSyncHarness()
        {
            monad_statesync_client_context_destroy(cctx);
            monad_statesync_server_destroy(server);
            std::filesystem::remove(cdbname);
            std::filesystem::remove(sdbname);
        }
    };

    struct ServeMode
    {
        std::string name;
        std::optional<monad_sync_budget> segment_budget;

        friend void PrintTo(ServeMode const &mode, std::ostream *const os)
        {
            *os << mode.name;
        }
    };

    constexpr uint64_t UNLIMITED = std::numeric_limits<uint64_t>::max();

    // One-item segments put a cursor at every item of a pass; small ones end
    // on each of the limits.
    ServeMode const SERVE_MODES[] = {
        {"push", std::nullopt},
        {"one_item_segments",
         monad_sync_budget{
             .bytes = UNLIMITED, .upserts = UNLIMITED, .work = 1}},
        {"small_segments",
         monad_sync_budget{.bytes = 256, .upserts = 3, .work = 8}},
        {"whole_pass_segments",
         monad_sync_budget{
             .bytes = UNLIMITED, .upserts = UNLIMITED, .work = UNLIMITED}},
    };

    struct StateSyncFixture
        : public StateSyncHarness
        , public ::testing::TestWithParam<ServeMode>
    {
        StateSyncFixture()
        {
            segment_budget = GetParam().segment_budget;
        }

        // A segment mode that quietly fell back to push would still pass.
        void TearDown() override
        {
            if (segment_budget.has_value() &&
                peer_version >= MONAD_STATESYNC_VERSION_1_3) {
                EXPECT_EQ(net.pushes_served, 0);
            }
        }

        // In a segment mode the request goes out as a segment, which the
        // server must refuse.
        void expect_invalid_segment() const
        {
            if (segment_budget.has_value()) {
                ASSERT_TRUE(net.segment_done.has_value());
                EXPECT_EQ(
                    net.segment_done->status, SYNC_SEGMENT_INVALID_REQUEST);
            }
        }
    };

    struct SegmentFixture
        : public StateSyncHarness
        , public ::testing::Test
    {
        SegmentFixture()
        {
            segment_budget = monad_sync_budget{
                .bytes = UNLIMITED, .upserts = UNLIMITED, .work = 1};
        }

        // Serves one segment of `rq` from `cursor`.
        monad_sync_segment_status
        serve(monad_sync_request const &rq, monad_sync_cursor const &cursor)
        {
            client.rqs.clear();
            client.rqs.push_back(rq);
            client.rqs.back().version = monad_statesync_version();
            net.resume = cursor;
            monad_statesync_server_run_once(server);
            return net.segment_done.value().status;
        }

        void commit_empty_blocks(uint64_t const n)
        {
            bytes32_t parent_hash{NULL_HASH};
            for (uint64_t i = 0; i < n; ++i) {
                if (i > 0) {
                    stdb.set_block_and_prefix(i - 1);
                }
                commit_sequential(
                    stdb,
                    StateDeltas({}),
                    {},
                    BlockHeader{.parent_hash = parent_hash, .number = i});
                parent_hash = to_bytes(keccak256(
                    rlp::encode_block_header(stdb.read_eth_header())));
            }
        }
    };

    // Statesyncs a new database to `tgrt` from `source`, as a node joining
    // the network does.
    std::filesystem::path statesync_into_new_db(
        monad_statesync_server_context &source, BlockHeader const &tgrt)
    {
        auto dbname = tmp_dbname();
        monad_statesync_client client;
        auto *const cctx = new monad_statesync_client_context{
            dbname, std::nullopt, 4, &client, &statesync_send_request};
        monad_statesync_server_network net{.client = &client, .cctx = cctx};
        for (size_t i = 0; i < monad_statesync_client_prefixes(); ++i) {
            monad_statesync_client_handle_new_peer(
                cctx, i, monad_statesync_version());
        }
        auto *const server = monad_statesync_server_create(
            &source,
            &net,
            &statesync_server_recv,
            &statesync_server_send_upsert,
            &statesync_server_send_done,
            &statesync_server_send_segment_done);
        handle_target(cctx, tgrt);
        while (!client.rqs.empty()) {
            monad_statesync_server_run_once(server);
        }
        MONAD_ASSERT(client.success);
        MONAD_ASSERT(monad_statesync_client_finalize(cctx));
        monad_statesync_server_destroy(server);
        monad_statesync_client_context_destroy(cctx);
        return dbname;
    }

    // A server whose state came from statesync rather than from executing
    // every block, so its leaves carry versions of its own. It serves on a
    // thread of its own: a thread holds at most one AsyncIO, and the test's
    // thread holds the other server's.
    struct SyncedServer
    {
        std::filesystem::path dbname;
        mpt::Db db;
        TrieDb tdb;
        monad_statesync_server_context sctx;
        monad_statesync_server *server;
        std::binary_semaphore serve{0};
        std::binary_semaphore served{0};
        bool stop{false};
        std::thread thread;

        SyncedServer(
            monad_statesync_server_context &source, BlockHeader const &tgrt,
            monad_statesync_server_network &net)
            : dbname{statesync_into_new_db(source, tgrt)}
            , db{std::make_unique<MonadOnDiskMachine>(),
                 OnDiskDbConfig{
                     .append = true,
                     .dbname_path = dbname,
                     .chunk_capacity = 24}}
            , tdb{db}
            , sctx{tdb}
            , server{monad_statesync_server_create(
                  &sctx, &net, &statesync_server_recv,
                  &statesync_server_send_upsert, &statesync_server_send_done,
                  &statesync_server_send_segment_done)}
            , thread{[this] { serve_until_stopped(); }}
        {
            tdb.set_block_and_prefix(tgrt.number);
        }

        SyncedServer(SyncedServer const &) = delete;
        SyncedServer &operator=(SyncedServer const &) = delete;

        ~SyncedServer()
        {
            stop = true;
            serve.release();
            thread.join();
            monad_statesync_server_destroy(server);
            std::filesystem::remove(dbname);
        }

        void run_once()
        {
            serve.release();
            served.acquire();
        }

    private:
        void serve_until_stopped()
        {
            mpt::AsyncIOContext io_ctx{
                mpt::ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
            mpt::Db ro{io_ctx};
            sctx.ro = &ro;
            for (serve.acquire(); !stop; serve.acquire()) {
                monad_statesync_server_run_once(server);
                served.release();
            }
        }
    };
}

INSTANTIATE_TEST_SUITE_P(
    Serve, StateSyncFixture, ::testing::ValuesIn(SERVE_MODES),
    [](auto const &info) { return info.param.name; });

TEST_P(StateSyncFixture, sync_from_latest)
{
    constexpr auto N = 1'000'000;
    bytes32_t parent_hash{NULL_HASH};
    {
        mpt::Db db{
            std::make_unique<MonadOnDiskMachine>(),
            OnDiskDbConfig{
                .append = true,
                .dbname_path = this->cdbname,
                .chunk_capacity = 24}};
        TrieDb tdb{db};
        uint64_t const block_number = N - 257;
        load_header(
            db.load_root_for_version(block_number),
            db,
            BlockHeader{.number = block_number});
        for (size_t i = N - 256; i < N; ++i) {
            BlockHeader const hdr{.parent_hash = parent_hash, .number = i};
            tdb.set_block_and_prefix(i - 1);
            commit_sequential(tdb, StateDeltas({}), {}, hdr);
            parent_hash = to_bytes(
                keccak256(rlp::encode_block_header(tdb.read_eth_header())));
        }
        load_db(tdb, N);
        // a pending proposal at N+1 (not finalized)
        commit_simple(
            tdb,
            StateDeltas({}),
            {},
            bytes32_t{N + 1},
            BlockHeader{.number = N + 1});
        init();
    }
    handle_target(
        cctx,
        BlockHeader{
            .parent_hash = parent_hash,
            .state_root =
                0x3438aff12a8d7d87cfae57d462e250c2dd03b5b06a5fa50a2eb3c8d397877e79_bytes32,
            .number = N});
    EXPECT_TRUE(monad_statesync_client_has_reached_target(cctx));
    EXPECT_TRUE(monad_statesync_client_finalize(cctx));
}

// V2 is the version deployed peers run, so it is the one the old-stream gate
// has to be tested against.
TEST_P(StateSyncFixture, deployed_peer_selects_v1_protocol)
{
    init(MONAD_STATESYNC_VERSION_1_2);
    handle_target(
        cctx, BlockHeader{.state_root = stdb.state_root(), .number = 1});
    ASSERT_FALSE(client.rqs.empty());
    EXPECT_EQ(client.rqs.front().version, MONAD_STATESYNC_VERSION_1_2);
}

TEST_P(StateSyncFixture, request_carries_requester_version)
{
    init();
    handle_target(
        cctx, BlockHeader{.state_root = stdb.state_root(), .number = 1});
    ASSERT_FALSE(client.rqs.empty());
    EXPECT_EQ(client.rqs.front().version, MONAD_STATESYNC_VERSION_1_3);
}

TEST_P(StateSyncFixture, sync_from_empty)
{
    constexpr auto N = 1'000'000;
    bytes32_t parent_hash{NULL_HASH};
    {
        uint64_t const block_number = N - 257;
        load_header(
            sdb.load_root_for_version(block_number),
            sdb,
            BlockHeader{.number = block_number});
        for (size_t i = N - 256; i < N; ++i) {
            stdb.set_block_and_prefix(i - 1);
            commit_sequential(
                stdb,
                StateDeltas({}),
                {},
                BlockHeader{.parent_hash = parent_hash, .number = i});
            parent_hash = to_bytes(
                keccak256(rlp::encode_block_header(stdb.read_eth_header())));
        }
        load_db(stdb, N);
        init();
    }
    BlockHeader const tgrt{
        .parent_hash = parent_hash,
        .state_root =
            0x3438aff12a8d7d87cfae57d462e250c2dd03b5b06a5fa50a2eb3c8d397877e79_bytes32,
        .number = N};
    handle_target(cctx, tgrt);
    run();
    EXPECT_TRUE(monad_statesync_client_has_reached_target(cctx));
    EXPECT_TRUE(monad_statesync_client_finalize(cctx));

    mpt::Db cdb{
        std::make_unique<MonadOnDiskMachine>(),
        mpt::OnDiskDbConfig{
            .append = true, .dbname_path = cdbname, .chunk_capacity = 24}};
    TrieDb ctdb{cdb};
    ctdb.set_block_and_prefix(cdb.get_latest_finalized_version());
    EXPECT_EQ(ctdb.get_block_number(), 1'000'000);
    EXPECT_TRUE(ctdb.read_account(ADDR_A).has_value());
    auto const a_icode = ctdb.read_code(A_CODE_HASH);
    EXPECT_EQ(byte_string_view(a_icode->code(), a_icode->size()), A_CODE);
    auto const b_icode = ctdb.read_code(B_CODE_HASH);
    EXPECT_EQ(byte_string_view(b_icode->code(), b_icode->size()), B_CODE);
    auto const c_icode = ctdb.read_code(C_CODE_HASH);
    EXPECT_EQ(byte_string_view(c_icode->code(), c_icode->size()), C_CODE);
    auto const d_icode = ctdb.read_code(D_CODE_HASH);
    EXPECT_EQ(byte_string_view(d_icode->code(), d_icode->size()), D_CODE);
    auto const e_icode = ctdb.read_code(E_CODE_HASH);
    EXPECT_EQ(byte_string_view(e_icode->code(), e_icode->size()), E_CODE);
    auto const h_icode = ctdb.read_code(H_CODE_HASH);
    EXPECT_EQ(byte_string_view(h_icode->code(), h_icode->size()), H_CODE);

    auto find_res = cdb.find(
        cdb.load_root_for_version(N),
        concat(FINALIZED_NIBBLE, BLOCKHEADER_NIBBLE),
        N);
    ASSERT_TRUE(find_res.has_value());
    auto raw = find_res.value().node->value();
    auto const hdr = rlp::decode_block_header(raw);
    ASSERT_TRUE(hdr.has_value());
    EXPECT_EQ(hdr.value(), tgrt);
}

TEST_P(StateSyncFixture, sync_from_some)
{
    {
        mpt::Db db{
            std::make_unique<MonadOnDiskMachine>(),
            OnDiskDbConfig{
                .append = true,
                .dbname_path = this->cdbname,
                .chunk_capacity = 24}};
        TrieDb tdb{db};
        load_genesis_state(GENESIS_STATE, tdb);
        // commit some proposal to client db
        commit_simple(
            tdb,
            StateDeltas({}),
            {},
            NULL_HASH_BLAKE3,
            BlockHeader{.number = 1});
        load_genesis_state(GENESIS_STATE, stdb);
        init();
    }

    ASSERT_TRUE(stdb.get_root() != nullptr);
    auto const res = sdb.find(
        stdb.get_root(), concat(FINALIZED_NIBBLE, BLOCKHEADER_NIBBLE), 0);
    ASSERT_TRUE(res.has_value() && res.value().is_valid());
    // Commit a server block, then capture its committed header.
    bytes32_t parent_hash = to_bytes(keccak256(res.value().node->value()));
    auto const commit_server_block_update_parent_hash =
        [&](StateDeltas const &deltas,
            Code const &code,
            uint64_t const number) {
            commit_sequential(
                sctx,
                deltas,
                code,
                BlockHeader{.parent_hash = parent_hash, .number = number});
            BlockHeader const committed = stdb.read_eth_header();
            parent_hash =
                to_bytes(keccak256(rlp::encode_block_header(committed)));
            return committed;
        };

    // existing accounts in genesis
    constexpr auto ADDR1 = 0x000d836201318ec6899a67540690382780743280_address;
    constexpr auto ADDR2 = 0x02d4a30968a39e2b3498c3a6a4ed45c1c6646822_address;
    // new account address
    constexpr auto ADDR3 = 0x5353535353535353535353535353535353535353_address;

    // delete existing account ADDR1
    auto const acct1 = stdb.read_account(ADDR1);
    MONAD_ASSERT(acct1.has_value());
    auto const hdr1 = commit_server_block_update_parent_hash(
        StateDeltas({{ADDR1, {.account = {acct1, std::nullopt}}}}), Code{}, 1);

    // new storage to existing account ADDR2
    auto acct2 = stdb.read_account(ADDR2);
    auto const hdr2 = commit_server_block_update_parent_hash(
        StateDeltas(
            {{ADDR2,
              {.account = {acct2, acct2},
               .storage =
                   {{0x00000000000000000000000000000000000000000000000000000000cafebabe_bytes32,
                     {{},
                      0x0000000000000013370000000000000000000000000000000000000000000003_bytes32}}}}}}),
        Code{},
        2);

    // add new smart contract ADDR3
    auto const code =
        from_hex("7ffffffffffffffffffffffffffffffffffffffffffffffffffffff"
                 "fffffffffff7fffffffffffffffffffffffffffffffffffffffffff"
                 "ffffffffffffffffffffff0160005500")
            .value();
    auto const code_hash = to_bytes(keccak256(code));
    auto const icode = vm::make_shared_intercode(code);
    auto const hdr3 = commit_server_block_update_parent_hash(
        StateDeltas(
            {{ADDR3,
              {.account =
                   {std::nullopt,
                    Account{
                        .balance = 1337,
                        .code_hash = code_hash,
                        .nonce = 1,
                        .incarnation = Incarnation{3, 0}}},
               .storage =
                   {{0x00000000000000000000000000000000000000000000000000000000cafebabe_bytes32,
                     {{},
                      0x0000000000000013370000000000000000000000000000000000000000000003_bytes32}}}}}}),
        Code{{code_hash, icode}},
        3);

    // delete storage in account ADDR2
    acct2 = stdb.read_account(ADDR2);
    auto const hdr4 = commit_server_block_update_parent_hash(
        StateDeltas(
            {{ADDR2,
              {.account = {acct2, acct2},
               .storage =
                   {{0x00000000000000000000000000000000000000000000000000000000cafebabe_bytes32,
                     {0x0000000000000013370000000000000000000000000000000000000000000003_bytes32,
                      {}}}}}}}),
        Code{},
        4);

    // account incarnation for ADDR2
    auto const old = stdb.read_account(ADDR2);
    acct2 = old;
    acct2->incarnation = Incarnation{5, 0};
    auto const hdr5 = commit_server_block_update_parent_hash(
        StateDeltas(
            {{ADDR2,
              {.account = {old, acct2},
               .storage =
                   {{0x00000000000000000000000000000000000000000000000000000000cafebabe_bytes32,
                     {{},
                      0x0000000000000013370000000000000000000000000000000000000000000003_bytes32}}}}}}),
        Code{},
        5);

    // delete smart contract at ADDR3
    auto const acct3 = stdb.read_account(ADDR3);
    MONAD_ASSERT(acct3.has_value());
    auto const hdr6 = commit_server_block_update_parent_hash(
        StateDeltas({{ADDR3, {.account = {acct3, std::nullopt}}}}), Code{}, 6);

    handle_target(cctx, hdr1);
    run();

    handle_target(cctx, hdr2);
    run();

    handle_target(cctx, hdr3);
    run();

    handle_target(cctx, hdr4);
    run();

    handle_target(cctx, hdr5);
    run();

    handle_target(cctx, hdr6);
    run();

    EXPECT_TRUE(monad_statesync_client_finalize(cctx));

    // find transaction trie
    mpt::Db const cdb{ReadOnlyOnDiskDbConfig{.dbname_path = this->cdbname}};
    for (auto const nibble :
         {RECEIPT_NIBBLE,
          TRANSACTION_NIBBLE,
          WITHDRAWAL_NIBBLE,
          OMMER_NIBBLE,
          TX_HASH_NIBBLE,
          BLOCK_HASH_NIBBLE,
          CALL_FRAME_NIBBLE}) {
        EXPECT_FALSE(cdb.find(concat(FINALIZED_NIBBLE, nibble), hdr6.number)
                         .has_value());
    }
}

TEST_P(StateSyncFixture, deletion_proposal)
{
    {
        mpt::Db db{
            std::make_unique<MonadOnDiskMachine>(),
            OnDiskDbConfig{
                .append = true,
                .dbname_path = this->cdbname,
                .chunk_capacity = 24}};
        TrieDb tdb{db};
        load_genesis_state(GENESIS_STATE, tdb);

        load_genesis_state(GENESIS_STATE, stdb);
        init();
    }
    ASSERT_TRUE(stdb.get_root() != nullptr);
    auto const res = sdb.find(
        stdb.get_root(), concat(FINALIZED_NIBBLE, BLOCKHEADER_NIBBLE), 0);
    ASSERT_TRUE(res.has_value() && res.value().is_valid());
    // delete ADDR1 on one fork
    {
        constexpr auto ADDR1 =
            0x000d836201318ec6899a67540690382780743280_address;
        auto const acct = sctx.read_account(ADDR1);
        ASSERT_TRUE(acct.has_value());
        StateDeltas deltas{{ADDR1, {.account = {acct, std::nullopt}}}};
        sctx.set_block_and_prefix(0);
        commit_simple(
            sctx,
            StateDeltas(std::move(deltas)),
            Code{},
            bytes32_t{1},
            BlockHeader{.number = 1});
    }
    // delete ADDR2 on another
    {
        constexpr auto ADDR2 =
            0x001762430ea9c3a26e5749afdb70da5f78ddbb8c_address;
        auto const acct = sctx.read_account(ADDR2);
        ASSERT_TRUE(acct.has_value());
        StateDeltas deltas{{ADDR2, {.account = {acct, std::nullopt}}}};
        sctx.set_block_and_prefix(0);
        commit_simple(
            sctx,
            StateDeltas(std::move(deltas)),
            Code{},
            bytes32_t{2},
            BlockHeader{.number = 1});
    }
    sctx.finalize(1, bytes32_t{2});

    sctx.set_block_and_prefix(1, bytes32_t{1});
    auto const bad_header = sctx.read_eth_header();

    sctx.set_block_and_prefix(1, bytes32_t{2});
    auto const finalized_header = sctx.read_eth_header();

    EXPECT_NE(finalized_header.state_root, bad_header.state_root);
    handle_target(cctx, finalized_header);
    run();

    EXPECT_TRUE(monad_statesync_client_finalize(cctx));
}

TEST_P(StateSyncFixture, sync_one_account)
{
    constexpr auto N = 1'000'000;
    bytes32_t parent_hash{NULL_HASH};
    load_header(
        sdb.load_root_for_version(N - 257),
        sdb,
        BlockHeader{.number = N - 257});
    for (size_t i = N - 256; i < N; ++i) {
        stdb.set_block_and_prefix(i - 1);
        commit_sequential(
            stdb,
            StateDeltas({}),
            {},
            BlockHeader{.parent_hash = parent_hash, .number = i});
        parent_hash = to_bytes(
            keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    }
    commit_sequential(
        stdb,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {std::nullopt, Account{.balance = 100}},
                  .storage = {}}}}),
        Code{},
        BlockHeader{.number = N});
    init();
    handle_target(
        cctx,
        BlockHeader{
            .parent_hash = parent_hash,
            .state_root = stdb.state_root(),
            .number = N});
    run();
    EXPECT_TRUE(monad_statesync_client_finalize(cctx));
}

TEST_P(StateSyncFixture, retry_after_failed_root_validation)
{
    constexpr auto N = 1'000'000;
    bytes32_t parent_hash{NULL_HASH};
    load_header(
        sdb.load_root_for_version(N - 257),
        sdb,
        BlockHeader{.number = N - 257});
    for (size_t i = N - 256; i < N; ++i) {
        stdb.set_block_and_prefix(i - 1);
        commit_sequential(
            stdb,
            StateDeltas({}),
            {},
            BlockHeader{.parent_hash = parent_hash, .number = i});
        parent_hash = to_bytes(
            keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    }
    commit_sequential(
        stdb,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {std::nullopt, Account{.balance = 100}},
                  .storage = {}}}}),
        Code{},
        BlockHeader{.number = N});
    init();
    BlockHeader const tgrt{
        .parent_hash = parent_hash,
        .state_root = stdb.state_root(),
        .number = N};
    handle_target(cctx, tgrt);
    // A syntactically valid account the server never sent corrupts the synced
    // state: the sync completes normally but the root comparison in finalize
    // must fail against the honest target.
    auto const corrupt = encode_account_db(
        0x00000000000000000000000000000000cafebabe_address,
        Account{.balance = 42});
    EXPECT_TRUE(monad_statesync_client_handle_upsert(
        cctx, 0, SYNC_TYPE_UPSERT_ACCOUNT, corrupt.data(), corrupt.size()));
    run();
    EXPECT_TRUE(monad_statesync_client_has_reached_target(cctx));
    EXPECT_FALSE(monad_statesync_client_finalize(cctx));

    monad_statesync_client_context_destroy(cctx);
    cctx = nullptr;
    monad_statesync_server_destroy(server);
    server = nullptr;

    // The failed validation must not have recorded the corrupt target as
    // finalized: that is the baseline a restarted client rewinds to.
    {
        mpt::Db const cdb{
            std::make_unique<MonadOnDiskMachine>(),
            mpt::OnDiskDbConfig{
                .append = true, .dbname_path = cdbname, .chunk_capacity = 24}};
        EXPECT_EQ(cdb.get_latest_finalized_version(), INVALID_BLOCK_NUM);
    }

    // A restarted client syncing the same honest target must succeed rather
    // than inherit the corrupt state as its sync baseline.
    init();
    handle_target(cctx, tgrt);
    run();
    EXPECT_TRUE(monad_statesync_client_finalize(cctx));
}

// Multi-slot pages: several slots share each server page leaf, and the client
// must rebuild the same pages.
TEST_P(StateSyncFixture, sync_multi_slot_pages)
{
    init();

    // ADDR_A holds five slots: 0x00/0x01/0x7f share one page, 0x80/0x81 a
    // second page, so the server holds genuine multi-slot pages to expand.
    constexpr auto slot_a = bytes32_t{uint64_t{0x00}};
    constexpr auto slot_b = bytes32_t{uint64_t{0x01}};
    constexpr auto slot_c = bytes32_t{uint64_t{0x7f}};
    constexpr auto slot_d = bytes32_t{uint64_t{0x80}};
    constexpr auto slot_e = bytes32_t{uint64_t{0x81}};
    constexpr auto val_a =
        0x00000000000000000000000000000000000000000000000000000000000000aa_bytes32;
    constexpr auto val_b =
        0x00000000000000000000000000000000000000000000000000000000000000bb_bytes32;
    constexpr auto val_c =
        0x00000000000000000000000000000000000000000000000000000000000000cc_bytes32;
    constexpr auto val_d =
        0x00000000000000000000000000000000000000000000000000000000000000dd_bytes32;
    constexpr auto val_e =
        0x00000000000000000000000000000000000000000000000000000000000000ee_bytes32;

    ASSERT_EQ(compute_page_key(slot_a), compute_page_key(slot_b));
    ASSERT_EQ(compute_page_key(slot_a), compute_page_key(slot_c));
    ASSERT_EQ(compute_page_key(slot_d), compute_page_key(slot_e));
    ASSERT_NE(compute_page_key(slot_a), compute_page_key(slot_d));

    constexpr auto N = 1'000'000;
    bytes32_t parent_hash{NULL_HASH};
    load_header(
        sdb.load_root_for_version(N - 257),
        sdb,
        BlockHeader{.number = N - 257});
    for (size_t i = N - 256; i < N; ++i) {
        stdb.set_block_and_prefix(i - 1);
        commit_sequential(
            stdb,
            StateDeltas({}),
            Code{},
            BlockHeader{.parent_hash = parent_hash, .number = i});
        parent_hash = to_bytes(
            keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    }

    StateDeltas const storage_deltas{
        {ADDR_A,
         StateDelta{
             .account = {std::nullopt, Account{.balance = 100}},
             .storage = {
                 {slot_a, {bytes32_t{}, val_a}},
                 {slot_b, {bytes32_t{}, val_b}},
                 {slot_c, {bytes32_t{}, val_c}},
                 {slot_d, {bytes32_t{}, val_d}},
                 {slot_e, {bytes32_t{}, val_e}}}}}};

    commit_sequential(stdb, storage_deltas, Code{}, BlockHeader{.number = N});

    handle_target(
        cctx,
        BlockHeader{
            .parent_hash = parent_hash,
            .state_root = stdb.state_root(),
            .number = N});
    run();

    EXPECT_TRUE(monad_statesync_client_finalize(cctx));

    // The client's page trie must match the server's.
    stdb.set_block_and_prefix(N);
    cctx->tdb.set_block_and_prefix(N);
    EXPECT_EQ(stdb.state_root(), cctx->tdb.state_root());
}

// A page-encoded server sends each page leaf verbatim, so the client builds
// the page from the record instead of reading it back to merge into.
TEST_P(StateSyncFixture, page_records_skip_page_reads)
{
    init();

    // 0x00/0x01/0x7f share one page, 0x80/0x81 a second.
    constexpr auto slot_a = bytes32_t{uint64_t{0x00}};
    constexpr auto slot_b = bytes32_t{uint64_t{0x01}};
    constexpr auto slot_c = bytes32_t{uint64_t{0x7f}};
    constexpr auto slot_d = bytes32_t{uint64_t{0x80}};
    constexpr auto slot_e = bytes32_t{uint64_t{0x81}};
    constexpr auto val_a =
        0x00000000000000000000000000000000000000000000000000000000000000aa_bytes32;
    constexpr auto val_b =
        0x00000000000000000000000000000000000000000000000000000000000000bb_bytes32;
    constexpr auto val_c =
        0x00000000000000000000000000000000000000000000000000000000000000cc_bytes32;
    constexpr auto val_d =
        0x00000000000000000000000000000000000000000000000000000000000000dd_bytes32;
    constexpr auto val_e =
        0x00000000000000000000000000000000000000000000000000000000000000ee_bytes32;

    ASSERT_EQ(compute_page_key(slot_a), compute_page_key(slot_c));
    ASSERT_NE(compute_page_key(slot_a), compute_page_key(slot_d));

    constexpr auto N = 1'000'000;
    bytes32_t parent_hash{NULL_HASH};
    load_header(
        sdb.load_root_for_version(N - 257),
        sdb,
        BlockHeader{.number = N - 257});
    for (size_t i = N - 256; i < N; ++i) {
        stdb.set_block_and_prefix(i - 1);
        commit_sequential(
            stdb,
            StateDeltas({}),
            Code{},
            BlockHeader{.parent_hash = parent_hash, .number = i});
        parent_hash = to_bytes(
            keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    }

    StateDeltas const storage_deltas{
        {ADDR_A,
         StateDelta{
             .account = {std::nullopt, Account{.balance = 100}},
             .storage = {
                 {slot_a, {bytes32_t{}, val_a}},
                 {slot_b, {bytes32_t{}, val_b}},
                 {slot_c, {bytes32_t{}, val_c}},
                 {slot_d, {bytes32_t{}, val_d}},
                 {slot_e, {bytes32_t{}, val_e}}}}}};

    commit_sequential(stdb, storage_deltas, Code{}, BlockHeader{.number = N});

    handle_target(
        cctx,
        BlockHeader{
            .parent_hash = parent_hash,
            .state_root = stdb.state_root(),
            .number = N});
    run();

    uint64_t const page_reads = cctx->tdb.storage_read_count();

    EXPECT_TRUE(monad_statesync_client_finalize(cctx));

    stdb.set_block_and_prefix(N);
    cctx->tdb.set_block_and_prefix(N);
    EXPECT_EQ(stdb.state_root(), cctx->tdb.state_root());

    // Both of ADDR_A's pages arrived whole, so neither was read back.
    EXPECT_EQ(page_reads, 0);
}

// The mirror of page_records_skip_page_reads: a peer at V2, the version
// deployed peers run, must get the old stream. A page record on that stream
// would be an unknown record the client rejects, aborting the syncing node, so
// the gate being stuck on is the direction that breaks deployed peers.
TEST_P(StateSyncFixture, deployed_peer_falls_back_to_page_reads)
{
    init(MONAD_STATESYNC_VERSION_1_2);

    constexpr auto slot_a = bytes32_t{uint64_t{0x00}};
    constexpr auto slot_b = bytes32_t{uint64_t{0x01}};
    constexpr auto slot_c = bytes32_t{uint64_t{0x7f}};
    constexpr auto slot_d = bytes32_t{uint64_t{0x80}};
    constexpr auto slot_e = bytes32_t{uint64_t{0x81}};
    constexpr auto val_a =
        0x00000000000000000000000000000000000000000000000000000000000000aa_bytes32;
    constexpr auto val_b =
        0x00000000000000000000000000000000000000000000000000000000000000bb_bytes32;
    constexpr auto val_c =
        0x00000000000000000000000000000000000000000000000000000000000000cc_bytes32;
    constexpr auto val_d =
        0x00000000000000000000000000000000000000000000000000000000000000dd_bytes32;
    constexpr auto val_e =
        0x00000000000000000000000000000000000000000000000000000000000000ee_bytes32;

    constexpr auto N = 1'000'000;
    bytes32_t parent_hash{NULL_HASH};
    load_header(
        sdb.load_root_for_version(N - 257),
        sdb,
        BlockHeader{.number = N - 257});
    for (size_t i = N - 256; i < N; ++i) {
        stdb.set_block_and_prefix(i - 1);
        commit_sequential(
            stdb,
            StateDeltas({}),
            Code{},
            BlockHeader{.parent_hash = parent_hash, .number = i});
        parent_hash = to_bytes(
            keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    }

    StateDeltas const storage_deltas{
        {ADDR_A,
         StateDelta{
             .account = {std::nullopt, Account{.balance = 100}},
             .storage = {
                 {slot_a, {bytes32_t{}, val_a}},
                 {slot_b, {bytes32_t{}, val_b}},
                 {slot_c, {bytes32_t{}, val_c}},
                 {slot_d, {bytes32_t{}, val_d}},
                 {slot_e, {bytes32_t{}, val_e}}}}}};

    commit_sequential(stdb, storage_deltas, Code{}, BlockHeader{.number = N});

    handle_target(
        cctx,
        BlockHeader{
            .parent_hash = parent_hash,
            .state_root = stdb.state_root(),
            .number = N});
    ASSERT_FALSE(client.rqs.empty());
    EXPECT_EQ(client.rqs.front().version, MONAD_STATESYNC_VERSION_1_2);
    run();

    uint64_t const page_reads = cctx->tdb.storage_read_count();

    EXPECT_TRUE(monad_statesync_client_finalize(cctx));

    stdb.set_block_and_prefix(N);
    cctx->tdb.set_block_and_prefix(N);
    EXPECT_EQ(stdb.state_root(), cctx->tdb.state_root());

    // No coverage without page records: each of ADDR_A's two pages is read
    // back once to merge into.
    EXPECT_EQ(page_reads, 2);
}

// The commit window is the one thing that can interleave with page coverage:
// with upserts_per_commit lowered, a commit lands between the two page records
// of one account, so the first page is already on disk when the second is built
// from an empty page. Nothing else in the tree sets upserts_per_commit, so this
// interleaving is otherwise unexercised.
TEST_P(StateSyncFixture, mid_stream_commits_preserve_pages)
{
    init();
    // Low enough that a commit lands after every page record.
    cctx->upserts_per_commit = 2;

    constexpr auto N = 1'000'000;
    bytes32_t parent_hash{NULL_HASH};
    load_header(
        sdb.load_root_for_version(N - 257),
        sdb,
        BlockHeader{.number = N - 257});
    for (size_t i = N - 256; i < N; ++i) {
        stdb.set_block_and_prefix(i - 1);
        commit_sequential(
            stdb,
            StateDeltas({}),
            Code{},
            BlockHeader{.parent_hash = parent_hash, .number = i});
        parent_hash = to_bytes(
            keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    }

    // Two pages per account: 0x00/0x01 on one, 0x80/0x81/0x82 on the next.
    auto const two_page_storage = [](uint8_t const seed) {
        return StateDelta{
            .account = {std::nullopt, Account{.balance = 100}},
            .storage = {
                {bytes32_t{uint64_t{0x00}},
                 {bytes32_t{}, bytes32_t{uint64_t{seed + 0u}}}},
                {bytes32_t{uint64_t{0x01}},
                 {bytes32_t{}, bytes32_t{uint64_t{seed + 1u}}}},
                {bytes32_t{uint64_t{0x80}},
                 {bytes32_t{}, bytes32_t{uint64_t{seed + 2u}}}},
                {bytes32_t{uint64_t{0x81}},
                 {bytes32_t{}, bytes32_t{uint64_t{seed + 3u}}}},
                {bytes32_t{uint64_t{0x82}},
                 {bytes32_t{}, bytes32_t{uint64_t{seed + 4u}}}}}};
    };

    ASSERT_EQ(
        compute_page_key(bytes32_t{uint64_t{0x00}}),
        compute_page_key(bytes32_t{uint64_t{0x01}}));
    ASSERT_NE(
        compute_page_key(bytes32_t{uint64_t{0x01}}),
        compute_page_key(bytes32_t{uint64_t{0x80}}));

    StateDeltas const storage_deltas{
        {ADDR_A, two_page_storage(0xa0)},
        {ADDR_B, two_page_storage(0xb0)},
        {ADDR_C, two_page_storage(0xc0)}};

    commit_sequential(stdb, storage_deltas, Code{}, BlockHeader{.number = N});

    handle_target(
        cctx,
        BlockHeader{
            .parent_hash = parent_hash,
            .state_root = stdb.state_root(),
            .number = N});
    run();

    uint64_t const page_reads = cctx->tdb.storage_read_count();

    EXPECT_TRUE(monad_statesync_client_finalize(cctx));

    stdb.set_block_and_prefix(N);
    cctx->tdb.set_block_and_prefix(N);
    EXPECT_EQ(stdb.state_root(), cctx->tdb.state_root());

    // Coverage is granted before the commit that consumes it, so no page is
    // read back even though commits land between records.
    EXPECT_EQ(page_reads, 0);
}

TEST_P(StateSyncFixture, sync_empty)
{
    constexpr auto N = 1'000'000;
    bytes32_t parent_hash{NULL_HASH};
    load_header(
        sdb.load_root_for_version(N - 257),
        sdb,
        BlockHeader{.number = N - 257});
    for (size_t i = N - 256; i < N; ++i) {
        stdb.set_block_and_prefix(i - 1);
        commit_sequential(
            stdb,
            StateDeltas({}),
            {},
            BlockHeader{.parent_hash = parent_hash, .number = i});
        parent_hash = to_bytes(
            keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    }
    commit_sequential(
        stdb, StateDeltas({}), Code{}, BlockHeader{.number = 1'000'000});
    init();
    handle_target(cctx, BlockHeader{.parent_hash = parent_hash, .number = N});
    run();
    EXPECT_TRUE(monad_statesync_client_finalize(cctx));
}

TEST_P(StateSyncFixture, sync_client_has_proposals)
{
    {
        // init client DB
        mpt::Db db{
            std::make_unique<MonadOnDiskMachine>(),
            OnDiskDbConfig{
                .append = true, .dbname_path = cdbname, .chunk_capacity = 24}};
        TrieDb tdb{db};
        tdb.reset_root(load_header({}, db, BlockHeader{.number = 0}), 0);
        for (uint64_t n = 1; n <= 249; ++n) {
            commit_simple(
                tdb,
                StateDeltas({}),
                {},
                bytes32_t{n},
                BlockHeader{.number = n});
        }
    }

    constexpr auto N = 300;
    bytes32_t parent_hash{NULL_HASH};
    {
        // init server db
        load_header(
            sdb.load_root_for_version(N - 257),
            sdb,
            BlockHeader{.number = N - 257});
        for (size_t i = N - 256; i < N; ++i) {
            BlockHeader const hdr{.parent_hash = parent_hash, .number = i};
            stdb.set_block_and_prefix(i - 1);
            commit_sequential(stdb, StateDeltas({}), {}, hdr);
            parent_hash = to_bytes(
                keccak256(rlp::encode_block_header(stdb.read_eth_header())));
        }
        load_db(stdb, N);
        init();
    }
    BlockHeader const tgrt{
        .parent_hash = parent_hash,
        .state_root =
            0x3438aff12a8d7d87cfae57d462e250c2dd03b5b06a5fa50a2eb3c8d397877e79_bytes32,
        .number = N};
    handle_target(cctx, tgrt);
    run();
    EXPECT_TRUE(monad_statesync_client_has_reached_target(cctx));
    EXPECT_TRUE(monad_statesync_client_finalize(cctx));
}

TEST_P(StateSyncFixture, account_updated_after_storage)
{
    bytes32_t parent_hash{NULL_HASH};
    for (size_t i = 0; i < 100; ++i) {
        BlockHeader const hdr{.parent_hash = parent_hash, .number = i};
        commit_sequential(stdb, StateDeltas({}), {}, hdr);
        parent_hash = to_bytes(
            keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    }
    BlockHeader hdr{.parent_hash = parent_hash, .number = 100};
    commit_sequential(
        sctx,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {std::nullopt, Account{.balance = 100}},
                  .storage =
                      {{0x00000000000000000000000000000000000000000000000000000000cafebabe_bytes32,
                        {bytes32_t{},
                         0x0000000000000013370000000000000000000000000000000000000000000003_bytes32}}}}}}),
        Code{},
        hdr);
    parent_hash =
        to_bytes(keccak256(rlp::encode_block_header(stdb.read_eth_header())));

    hdr = BlockHeader{.parent_hash = parent_hash, .number = 101};
    commit_sequential(sctx, StateDeltas({}), {}, hdr);
    parent_hash =
        to_bytes(keccak256(rlp::encode_block_header(stdb.read_eth_header())));

    hdr = BlockHeader{.parent_hash = parent_hash, .number = 102};
    commit_sequential(
        sctx,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {Account{.balance = 100}, Account{.balance = 200}},
                  .storage = {}}}}),
        Code{},
        hdr);
    init();
    hdr.state_root = stdb.state_root();
    handle_target(cctx, hdr);
    run();
    EXPECT_TRUE(monad_statesync_client_finalize(cctx));
}

TEST_P(StateSyncFixture, account_deleted_after_storage)
{
    bytes32_t parent_hash{NULL_HASH};
    for (size_t i = 0; i < 100; ++i) {
        BlockHeader const hdr{.parent_hash = parent_hash, .number = i};
        commit_sequential(stdb, StateDeltas({}), {}, hdr);
        parent_hash = to_bytes(
            keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    }
    BlockHeader hdr{.parent_hash = parent_hash, .number = 100};
    commit_sequential(
        sctx,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {std::nullopt, Account{.balance = 100}},
                  .storage =
                      {{0x00000000000000000000000000000000000000000000000000000000cafebabe_bytes32,
                        {bytes32_t{},
                         0x0000000000000013370000000000000000000000000000000000000000000003_bytes32}}}}}}),
        Code{},
        hdr);
    hdr.parent_hash =
        to_bytes(keccak256(rlp::encode_block_header(stdb.read_eth_header())));

    hdr.number = 101;
    commit_sequential(sctx, StateDeltas({}), {}, hdr);
    hdr.parent_hash =
        to_bytes(keccak256(rlp::encode_block_header(stdb.read_eth_header())));

    hdr.number = 102;
    commit_sequential(
        sctx,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {Account{.balance = 100}, std::nullopt},
                  .storage = {}}}}),
        Code{},
        hdr);
    EXPECT_EQ(sctx.state_root(), NULL_ROOT);
    init();
    hdr.state_root = NULL_ROOT;
    handle_target(cctx, hdr);
}

TEST_P(StateSyncFixture, account_deleted_and_prefix_skipped)
{
    init();
    BlockHeader hdr{.parent_hash = NULL_HASH};
    commit_sequential(sctx, StateDeltas({}), Code{}, hdr);
    hdr.parent_hash =
        to_bytes(keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    hdr.number = 1;
    hdr.state_root =
        0x7537c605448f37499129a14743eb442cd09e5b2ec50ef7e73a5e715ee82d0453_bytes32;
    commit_sequential(
        sctx,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {std::nullopt, Account{.balance = 100}},
                  .storage = {}}}}),
        Code{},
        hdr);
    EXPECT_EQ(sctx.state_root(), hdr.state_root);
    handle_target(cctx, hdr);
    run();

    hdr.parent_hash =
        to_bytes(keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    hdr.number = 2;
    hdr.state_root = NULL_ROOT;
    commit_sequential(
        sctx,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {Account{.balance = 100}, std::nullopt},
                  .storage = {}}}}),
        Code{},
        hdr);
    EXPECT_EQ(sctx.state_root(), hdr.state_root);
    handle_target(cctx, hdr);
    client.rqs.clear();

    hdr.parent_hash =
        to_bytes(keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    hdr.number = 3;
    hdr.state_root = NULL_ROOT;
    commit_sequential(sctx, StateDeltas({}), Code{}, hdr);
    EXPECT_EQ(sctx.state_root(), hdr.state_root);
    handle_target(cctx, hdr);
    run();
    EXPECT_TRUE(monad_statesync_client_finalize(cctx));
}

TEST_P(StateSyncFixture, delete_updated_account)
{
    init();
    BlockHeader hdr{.parent_hash = NULL_HASH};
    commit_sequential(sctx, StateDeltas({}), Code{}, hdr);

    Account const a{.balance = 100, .incarnation = Incarnation{1, 0}};

    hdr.parent_hash =
        to_bytes(keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    hdr.state_root =
        0x7537c605448f37499129a14743eb442cd09e5b2ec50ef7e73a5e715ee82d0453_bytes32;
    hdr.number = 1;
    commit_sequential(
        sctx,
        StateDeltas(
            {{ADDR_A,
              StateDelta{.account = {std::nullopt, a}, .storage = {}}}}),
        Code{},
        hdr);
    handle_target(cctx, hdr);
    run();

    hdr.parent_hash =
        to_bytes(keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    hdr.state_root =
        0x5c906b969120501ff89a0ba246bc366c458b0ee101b075a7b91791a3dcf79844_bytes32;
    hdr.number = 2;
    commit_sequential(
        sctx,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {a, a},
                  .storage = {{bytes32_t{}, {bytes32_t{}, bytes32_t{64}}}}}}}),
        Code{},
        hdr);
    handle_target(cctx, hdr);
    client.rqs.pop_front();
    while (!client.rqs.empty()) {
        monad_statesync_server_run_once(server);
    }

    hdr.parent_hash =
        to_bytes(keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    hdr.state_root = NULL_ROOT;
    hdr.number = 3;
    commit_sequential(
        sctx,
        StateDeltas(
            {{ADDR_A,
              StateDelta{.account = {a, std::nullopt}, .storage = {}}}}),
        Code{},
        hdr);
    handle_target(cctx, hdr);
    run();
    EXPECT_TRUE(monad_statesync_client_finalize(cctx));
}

TEST_P(StateSyncFixture, delete_storage_after_account_deletion)
{
    init();

    Account const a{.balance = 100, .incarnation = Incarnation{1, 0}};

    bytes32_t parent_hash{NULL_HASH};
    uint64_t const block_number = 1'000'000 - 257;
    load_header(
        sdb.load_root_for_version(block_number),
        sdb,
        BlockHeader{.number = block_number});
    for (size_t i = 1'000'000 - 256; i < 1'000'000; ++i) {
        stdb.set_block_and_prefix(i - 1);
        commit_sequential(
            stdb,
            StateDeltas({}),
            {},
            BlockHeader{.parent_hash = parent_hash, .number = i});
        parent_hash = to_bytes(
            keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    }

    BlockHeader hdr{
        .parent_hash = parent_hash,
        .state_root =
            0xe0e21f93c7b5e5f90cf3b93142153f9fdf312fd54ac8b898afc23b399f6881c0_bytes32,
        .number = 1'000'000};
    commit_sequential(
        sctx,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {std::nullopt, a},
                  .storage =
                      {{bytes32_t{}, {bytes32_t{}, bytes32_t{64}}},
                       {bytes32_t{1}, {bytes32_t{}, bytes32_t{64}}}}}}}),
        Code{},
        hdr);
    EXPECT_EQ(sctx.state_root(), hdr.state_root);
    handle_target(cctx, hdr);
    run();

    hdr.parent_hash =
        to_bytes(keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    hdr.number = 1'000'001;
    commit_sequential(
        sctx,
        StateDeltas(
            {{ADDR_A,
              StateDelta{.account = {a, std::nullopt}, .storage = {}}}}),
        Code{},
        hdr);
    hdr.parent_hash =
        to_bytes(keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    hdr.number = 1'000'002;
    commit_sequential(
        sctx,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {std::nullopt, a},
                  .storage = {{bytes32_t{}, {bytes32_t{}, bytes32_t{64}}}}}}}),
        Code{},
        hdr);
    hdr.parent_hash =
        to_bytes(keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    hdr.state_root =
        0x7537c605448f37499129a14743eb442cd09e5b2ec50ef7e73a5e715ee82d0453_bytes32;
    hdr.number = 1'000'003;
    commit_sequential(
        sctx,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {a, a},
                  .storage = {{bytes32_t{}, {bytes32_t{64}, bytes32_t{}}}}}}}),
        Code{},
        hdr);
    EXPECT_EQ(sctx.state_root(), hdr.state_root);
    handle_target(cctx, hdr);
    run();
    EXPECT_TRUE(monad_statesync_client_finalize(cctx));
}

TEST_P(StateSyncFixture, update_contract_twice)
{
    init();

    BlockHeader hdr{.parent_hash = NULL_HASH, .number = 0};
    commit_sequential(sctx, StateDeltas({}), Code{}, hdr);

    constexpr auto ADDR1 = 0x5353535353535353535353535353535353535353_address;
    hdr.parent_hash =
        to_bytes(keccak256(rlp::encode_block_header(stdb.read_eth_header())));

    auto const code =
        from_hex("7ffffffffffffffffffffffffffffffffffffffffffffffffffffff"
                 "fffffffffff7fffffffffffffffffffffffffffffffffffffffffff"
                 "ffffffffffffffffffffff0160005500")
            .value();
    auto const code_hash = to_bytes(keccak256(code));
    auto const icode = vm::make_shared_intercode(code);

    Account const a{
        .balance = 1337,
        .code_hash = code_hash,
        .nonce = 1,
        .incarnation = Incarnation{1, 0}};

    hdr.state_root =
        0x9b578b1731c41625e45949119ddcd5255e588ba02e17ff3d8a5a3e1b15a84cf8_bytes32;
    hdr.number = 1;
    commit_sequential(
        sctx,
        StateDeltas(
            {{ADDR1,
              {.account = {std::nullopt, a},
               .storage =
                   {{0x00000000000000000000000000000000000000000000000000000000cafebabe_bytes32,
                     {{},
                      0x0000000000000013370000000000000000000000000000000000000000000003_bytes32}}}}}

            }),
        Code{{code_hash, icode}},
        hdr);
    EXPECT_EQ(sctx.state_root(), hdr.state_root);
    handle_target(cctx, hdr);
    run();

    hdr.parent_hash =
        to_bytes(keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    hdr.state_root =
        0x9234ef997132f63682a40f6b4c74cf5f839c8346eec2759f88220f84b1f55361_bytes32;
    hdr.number = 2;
    commit_sequential(
        sctx,
        StateDeltas(
            {{ADDR1,
              {.account = {a, a},
               .storage =
                   {{0x0000000000000000000000000000000000000000000000000000000011110000_bytes32,
                     {{},
                      0x0000000000000013370000000000000000000000000000000000000000000003_bytes32}}}}}

            }),
        Code{},
        hdr);
    EXPECT_EQ(sctx.state_root(), hdr.state_root);
    handle_target(cctx, hdr);
    run();

    EXPECT_TRUE(monad_statesync_client_finalize(cctx));
}

TEST_P(StateSyncFixture, handle_request_from_bad_block)
{
    load_header(sdb.load_root_for_version(0), sdb, BlockHeader{.number = 0});
    load_header(sdb.load_root_for_version(1), sdb, BlockHeader{.number = 1});
    init();
    handle_target(cctx, BlockHeader{.number = 1});
    run();
    EXPECT_FALSE(client.success);
}

TEST_P(StateSyncFixture, benchmark)
{
    if (segment_budget.has_value() && segment_budget->work != UNLIMITED) {
        GTEST_SKIP() << "a million accounts take too many small segments";
    }
    constexpr auto N = 1'000'000;
    std::vector<std::pair<Address, StateDelta>> v;
    v.reserve(N);
    for (uint64_t i = 0; i < N; ++i) {
        v.emplace_back(
            i,
            StateDelta{
                .account = {std::nullopt, Account{.balance = i, .nonce = i}},
                .storage = {}});
    }

    bytes32_t parent_hash{NULL_HASH};
    uint64_t const block_number = 1'000'000 - 257;
    load_header(
        sdb.load_root_for_version(block_number),
        sdb,
        BlockHeader{.number = block_number});
    for (size_t i = 1'000'000 - 256; i < 1'000'000; ++i) {
        stdb.set_block_and_prefix(i - 1);
        commit_sequential(
            stdb,
            StateDeltas({}),
            {},
            BlockHeader{.parent_hash = parent_hash, .number = i});
        parent_hash = to_bytes(
            keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    }

    BlockHeader const hdr{
        .parent_hash = parent_hash,
        .state_root =
            0x50510e4f9ecc40a8cc5819bdc589a0e09c172ed268490d5f755dba939f7e8997_bytes32,
        .number = N};
    StateDeltas deltas{v.begin(), v.end()};
    commit_sequential(stdb, StateDeltas(std::move(deltas)), Code{}, hdr);
    init();
    handle_target(cctx, hdr);
    run();
    EXPECT_TRUE(monad_statesync_client_finalize(cctx));
    flush_logger();
}

// Within an address, storage deletions come before the account's own.
TEST(Deletions, order)
{
    std::vector<Deletion> const sorted{
        {.address = Address{1}, .key = bytes32_t{1}},
        {.address = Address{1}, .key = bytes32_t{2}},
        {.address = Address{1}},
        {.address = Address{2}, .key = bytes32_t{1}},
        {.address = Address{2}},
    };
    std::vector<size_t> order{0, 1, 2, 3, 4};
    do {
        std::vector<Deletion> deletions;
        deletions.reserve(order.size());
        for (size_t const i : order) {
            deletions.push_back(sorted[i]);
        }
        std::ranges::sort(deletions, deletion_precedes);
        EXPECT_EQ(deletions, sorted);
    }
    while (std::ranges::next_permutation(order).found);
}

TEST(Deletions, holds)
{
    FinalizedDeletions deletions;
    EXPECT_FALSE(deletions.holds(0, 0));
    for (uint64_t i = 5; i <= 9; ++i) {
        deletions.write(i, {});
    }
    EXPECT_TRUE(deletions.holds(5, 9));
    EXPECT_TRUE(deletions.holds(7, 7));
    EXPECT_FALSE(deletions.holds(4, 5));
    EXPECT_FALSE(deletions.holds(9, 10));
}

TEST(Deletions, history_length)
{
    auto const deletions = std::make_unique<FinalizedDeletions>();
    for (uint64_t i = 1; i <= MAX_ENTRIES + 1; ++i) {
        Deletion const deletion{.address = Address{i}};
        deletions->write(i, {deletion});
        auto const entry = deletions->find(i);
        ASSERT_NE(entry, nullptr);
        EXPECT_EQ(*entry, std::vector{deletion});
    }
    EXPECT_EQ(deletions->find(1), nullptr);
}

TEST(Deletions, max_deletions)
{
    auto const deletions = std::make_unique<FinalizedDeletions>();
    deletions->write(1, {});
    for (uint64_t i = 2; i <= 101; ++i) {
        Deletion const deletion{.address = Address{i}};
        deletions->write(i, {deletion});
    }
    std::vector<Deletion> to{MAX_DELETIONS - 100};
    for (uint64_t i = 0; i < to.size(); ++i) {
        to[i] = Deletion{.key = bytes32_t{i}};
    }
    deletions->write(102, to);

    // Check that everything fits
    auto entry = deletions->find(1);
    ASSERT_NE(entry, nullptr);
    EXPECT_TRUE(entry->empty());

    for (uint64_t i = 2; i <= 101; ++i) {
        entry = deletions->find(i);
        ASSERT_NE(entry, nullptr);
        EXPECT_EQ(*entry, std::vector{Deletion{.address = Address{i}}});
    }

    entry = deletions->find(102);
    ASSERT_NE(entry, nullptr);
    EXPECT_EQ(*entry, to);

    // now exceed the max and check that history is pruned
    std::vector<Deletion> to_103{10};
    for (uint64_t i = 0; i < to_103.size(); ++i) {
        to_103[i] = Deletion{.key = bytes32_t{i}};
    }
    deletions->write(103, to_103);

    for (uint64_t i = 1; i <= 11; ++i) {
        EXPECT_EQ(deletions->find(i), nullptr);
    }

    for (uint64_t i = 12; i <= 101; ++i) {
        entry = deletions->find(i);
        ASSERT_NE(entry, nullptr);
        EXPECT_EQ(*entry, std::vector{Deletion{.address = Address{i}}});
    }

    entry = deletions->find(102);
    ASSERT_NE(entry, nullptr);
    EXPECT_EQ(*entry, to);

    entry = deletions->find(103);
    ASSERT_NE(entry, nullptr);
    EXPECT_EQ(*entry, to_103);

    // now prune everything
    std::vector<Deletion> to_104{MAX_DELETIONS};
    for (uint64_t i = 0; i < to_104.size(); ++i) {
        to_104[i] = Deletion{.address = Address{i}};
    }
    deletions->write(104, to_104);
    for (uint64_t i = 1; i <= 103; ++i) {
        EXPECT_EQ(deletions->find(i), nullptr);
    }
    entry = deletions->find(104);
    ASSERT_NE(entry, nullptr);
    EXPECT_EQ(*entry, to_104);
}

TEST(Deletions, max_deletions_replenish)
{
    auto const deletions = std::make_unique<FinalizedDeletions>();

    // use 10 deletions
    uint64_t i = 1;
    for (; i <= 10; ++i) {
        Deletion const deletion{.address = Address{i}};
        deletions->write(i, {deletion});
    }
    for (; i <= MAX_ENTRIES; ++i) {
        deletions->write(i, {});
    }

    // overwriting replenishes 10 deletions
    for (; i <= MAX_ENTRIES + 10; ++i) {
        deletions->write(i, {});
    }

    // should be able to write all without pruning
    std::vector<Deletion> const to{MAX_DELETIONS};
    deletions->write(i, to);

    for (uint64_t j = i - MAX_ENTRIES + 1; j <= i; ++j) {
        EXPECT_NE(deletions->find(j), nullptr);
    }
}

TEST(Deletions, exceed_max_deletions)
{
    auto const deletions = std::make_unique<FinalizedDeletions>();
    for (uint64_t i = 1; i <= 10; ++i) {
        Deletion const deletion{.address = Address{i}};
        deletions->write(i, {deletion});
    }
    std::vector<Deletion> const to{MAX_DELETIONS + 1};
    deletions->write(11, to);

    // everything blown away
    for (uint64_t i = 1; i <= 11; ++i) {
        EXPECT_EQ(deletions->find(i), nullptr);
    }

    // write something
    std::vector<Deletion> const to2{MAX_DELETIONS};
    deletions->write(12, to2);

    EXPECT_NE(deletions->find(12), nullptr);
}

TEST(Deletions, found_entry_outlives_eviction)
{
    auto const deletions = std::make_unique<FinalizedDeletions>();
    std::vector<Deletion> const to{
        Deletion{.address = Address{1}},
        Deletion{.address = Address{2}, .key = bytes32_t{3}}};
    deletions->write(1, to);
    auto const entry = deletions->find(1);
    ASSERT_NE(entry, nullptr);

    // Takes the whole MAX_DELETIONS budget, so block 1 is evicted.
    deletions->write(
        2,
        std::vector<Deletion>(
            MAX_DELETIONS, Deletion{.address = Address{0xff}}));

    EXPECT_EQ(deletions->find(1), nullptr);
    EXPECT_EQ(*entry, to);
}

// Unit tests for request validation logic
TEST_P(StateSyncFixture, validation_prefix_bytes_too_large)
{
    // Set up a valid database state
    bytes32_t parent_hash{NULL_HASH};
    for (size_t i = 0; i < 100; ++i) {
        if (i > 0) {
            stdb.set_block_and_prefix(i - 1);
        }
        commit_sequential(
            stdb,
            StateDeltas({}),
            {},
            BlockHeader{.parent_hash = parent_hash, .number = i});
        parent_hash = to_bytes(
            keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    }
    init();

    monad_sync_request const rq{
        .prefix = 0,
        .prefix_bytes = 9, // exceeds maximum of 8 - INVALID
        .target = 99,
        .from = 0,
        .until = 99,
        .old_target = INVALID_BLOCK_NUM,
        .version = monad_statesync_version()};

    client.rqs.push_back(rq);
    monad_statesync_server_run_once(server);
    // Should fail due to validation, not due to missing data
    EXPECT_FALSE(client.success);
    expect_invalid_segment();
}

TEST_P(StateSyncFixture, validation_target_invalid)
{
    bytes32_t parent_hash{NULL_HASH};
    for (size_t i = 0; i < 100; ++i) {
        if (i > 0) {
            stdb.set_block_and_prefix(i - 1);
        }
        commit_sequential(
            stdb,
            StateDeltas({}),
            {},
            BlockHeader{.parent_hash = parent_hash, .number = i});
        parent_hash = to_bytes(
            keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    }
    init();

    monad_sync_request const rq{
        .prefix = 0,
        .prefix_bytes = 8,
        .target = INVALID_BLOCK_NUM, // invalid target
        .from = 0,
        .until = 99,
        .old_target = INVALID_BLOCK_NUM,
        .version = monad_statesync_version()};

    client.rqs.push_back(rq);
    monad_statesync_server_run_once(server);
    EXPECT_FALSE(client.success);
    expect_invalid_segment();
}

TEST_P(StateSyncFixture, validation_from_greater_than_until)
{
    bytes32_t parent_hash{NULL_HASH};
    for (size_t i = 0; i < 100; ++i) {
        if (i > 0) {
            stdb.set_block_and_prefix(i - 1);
        }
        commit_sequential(
            stdb,
            StateDeltas({}),
            {},
            BlockHeader{.parent_hash = parent_hash, .number = i});
        parent_hash = to_bytes(
            keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    }
    init();

    monad_sync_request const rq{
        .prefix = 0,
        .prefix_bytes = 8,
        .target = 99,
        .from = 50,
        .until = 40, // from > until - INVALID
        .old_target = INVALID_BLOCK_NUM,
        .version = monad_statesync_version()};

    client.rqs.push_back(rq);
    monad_statesync_server_run_once(server);
    EXPECT_FALSE(client.success);
    expect_invalid_segment();
}

TEST_P(StateSyncFixture, validation_until_greater_than_target)
{
    bytes32_t parent_hash{NULL_HASH};
    for (size_t i = 0; i < 100; ++i) {
        if (i > 0) {
            stdb.set_block_and_prefix(i - 1);
        }
        commit_sequential(
            stdb,
            StateDeltas({}),
            {},
            BlockHeader{.parent_hash = parent_hash, .number = i});
        parent_hash = to_bytes(
            keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    }
    init();

    monad_sync_request const rq{
        .prefix = 0,
        .prefix_bytes = 8,
        .target = 99,
        .from = 0,
        .until = 100, // until > target - INVALID
        .old_target = INVALID_BLOCK_NUM,
        .version = monad_statesync_version()};

    client.rqs.push_back(rq);
    monad_statesync_server_run_once(server);
    EXPECT_FALSE(client.success);
    expect_invalid_segment();
}

TEST_P(StateSyncFixture, validation_old_target_greater_than_target)
{
    bytes32_t parent_hash{NULL_HASH};
    for (size_t i = 0; i < 100; ++i) {
        if (i > 0) {
            stdb.set_block_and_prefix(i - 1);
        }
        commit_sequential(
            stdb,
            StateDeltas({}),
            {},
            BlockHeader{.parent_hash = parent_hash, .number = i});
        parent_hash = to_bytes(
            keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    }
    init();

    monad_sync_request const rq{
        .prefix = 0,
        .prefix_bytes = 8,
        .target = 50,
        .from = 0,
        .until = 50,
        .old_target = 51, // old_target > target - INVALID
        .version = monad_statesync_version()};

    client.rqs.push_back(rq);
    monad_statesync_server_run_once(server);
    EXPECT_FALSE(client.success);
    expect_invalid_segment();
}

TEST(SegmentCursor, order)
{
    auto const trie = [](std::initializer_list<unsigned char> const nibbles) {
        Nibbles path{nibbles.size()};
        unsigned i = 0;
        for (auto const nibble : nibbles) {
            path.set(i++, nibble);
        }
        return trie_cursor(path);
    };
    monad_sync_request const rq{
        .prefix = 0,
        .prefix_bytes = 1,
        .target = 6,
        .from = 0,
        .until = 6,
        .old_target = 4,
        .version = monad_statesync_version()};
    std::vector<monad_sync_cursor> const ascending{
        start_cursor(),
        deletions_cursor(5, 0),
        deletions_cursor(5, 3),
        deletions_cursor(6, 0),
        trie_cursor({}),
        trie({0}),
        trie({0, 0}),
        trie({0, 1}),
        trie({1}),
    };
    for (size_t i = 0; i < ascending.size(); ++i) {
        for (size_t j = 0; j < ascending.size(); ++j) {
            EXPECT_EQ(
                monad_statesync_client_cursor_advances(
                    &rq, &ascending[i], &ascending[j]),
                i < j)
                << i << " -> " << j;
        }
    }

    auto too_long = trie_cursor({});
    too_long.path_nibbles = MONAD_SYNC_CURSOR_MAX_NIBBLES + 1;
    auto unknown_phase = start_cursor();
    unknown_phase.phase = static_cast<monad_sync_cursor_phase>(3);
    for (auto const &next :
         {too_long,
          unknown_phase,
          deletions_cursor(rq.old_target, 0),
          deletions_cursor(rq.target + 1, 0)}) {
        EXPECT_FALSE(monad_statesync_client_cursor_advances(
            &rq, &ascending.front(), &next));
    }

    for (auto const old_target : {rq.target, INVALID_BLOCK_NUM}) {
        auto no_deletions = rq;
        no_deletions.old_target = old_target;
        auto const next = deletions_cursor(rq.target, 0);
        EXPECT_FALSE(monad_statesync_client_cursor_advances(
            &no_deletions, &ascending.front(), &next));
    }
}

TEST_F(SegmentFixture, invalid_requests)
{
    commit_empty_blocks(100);
    init();
    monad_sync_request const rq{
        .prefix = 0,
        .prefix_bytes = 1,
        .target = 99,
        .from = 51,
        .until = 99,
        .old_target = 50};

    auto too_long = trie_cursor({});
    too_long.path_nibbles = MONAD_SYNC_CURSOR_MAX_NIBBLES + 1;
    auto unknown_phase = start_cursor();
    unknown_phase.phase = static_cast<monad_sync_cursor_phase>(3);
    for (auto const &cursor :
         {too_long,
          unknown_phase,
          deletions_cursor(rq.old_target, 0),
          deletions_cursor(rq.target + 1, 0)}) {
        EXPECT_EQ(serve(rq, cursor), SYNC_SEGMENT_INVALID_REQUEST);
    }

    auto without_deletions = rq;
    without_deletions.from = 0;
    without_deletions.old_target = INVALID_BLOCK_NUM;
    EXPECT_EQ(
        serve(without_deletions, deletions_cursor(rq.old_target + 1, 0)),
        SYNC_SEGMENT_INVALID_REQUEST);

    auto ends_early = rq;
    ends_early.until = rq.target - 1;
    auto overlaps_old_target = rq;
    overlaps_old_target.from = rq.old_target;
    auto skips_a_block = rq;
    skips_a_block.from = rq.old_target + 2;
    auto fresh_from_later = without_deletions;
    fresh_from_later.from = 1;
    for (auto const &pass :
         {ends_early, overlaps_old_target, skips_a_block, fresh_from_later}) {
        EXPECT_EQ(serve(pass, start_cursor()), SYNC_SEGMENT_INVALID_REQUEST);
    }

    net.segment_version = MONAD_STATESYNC_VERSION_1_3;
    EXPECT_EQ(serve(rq, start_cursor()), SYNC_SEGMENT_INVALID_REQUEST);
}

// Whatever phase a segment resumes in, the server must hold the deletions of
// every block in (old_target, target].
TEST_F(SegmentFixture, unavailable_history)
{
    commit_empty_blocks(100);
    init();
    monad_sync_request const rq{
        .prefix = 0,
        .prefix_bytes = 1,
        .target = 99,
        .from = 51,
        .until = 99,
        .old_target = 50};

    // blocks committed outside the server context record no deletions
    for (auto const &cursor :
         {start_cursor(), deletions_cursor(rq.target, 0), trie_cursor({})}) {
        EXPECT_EQ(serve(rq, cursor), SYNC_SEGMENT_DELETIONS_UNAVAILABLE);
        EXPECT_TRUE(net.segment.empty());
    }

    auto past_latest = rq;
    past_latest.target = 100;
    past_latest.until = 100;
    EXPECT_EQ(
        serve(past_latest, start_cursor()), SYNC_SEGMENT_VERSION_UNAVAILABLE);
}

TEST_F(SegmentFixture, deletions_cursor_positions)
{
    load_genesis_state(GENESIS_STATE, stdb);
    init();
    constexpr auto ADDR1 = 0x000d836201318ec6899a67540690382780743280_address;
    auto const acct = sctx.read_account(ADDR1);
    ASSERT_TRUE(acct.has_value());
    sctx.set_block_and_prefix(0);
    commit_simple(
        sctx,
        StateDeltas{{ADDR1, {.account = {acct, std::nullopt}}}},
        Code{},
        bytes32_t{1},
        BlockHeader{.number = 1});
    sctx.finalize(1, bytes32_t{1});

    monad_sync_request const rq{
        .prefix = 0,
        .prefix_bytes = 0,
        .target = 1,
        .from = 1,
        .until = 1,
        .old_target = 0};

    ASSERT_EQ(serve(rq, deletions_cursor(1, 0)), SYNC_SEGMENT_MORE);
    ASSERT_EQ(net.segment.size(), 1);
    EXPECT_EQ(net.segment.front().first, SYNC_TYPE_UPSERT_ACCOUNT_DELETE);
    EXPECT_TRUE(
        std::is_eq(compare(net.segment_done->next, deletions_cursor(1, 1))));

    // just past the block's one deletion: stepping past the block takes the
    // segment's work, and the trie comes next
    ASSERT_EQ(serve(rq, deletions_cursor(1, 1)), SYNC_SEGMENT_MORE);
    EXPECT_TRUE(net.segment.empty());
    EXPECT_EQ(net.segment_done->next.phase, SYNC_CURSOR_TRIE);

    EXPECT_EQ(serve(rq, deletions_cursor(1, 2)), SYNC_SEGMENT_INVALID_REQUEST);
}

// A block's deletions come out sorted, so an index into them names the same
// deletion on every server, whatever order its state deltas iterate in.
TEST_F(SegmentFixture, finalized_deletions_are_sorted)
{
    load_genesis_state(GENESIS_STATE, stdb);
    init();
    Account const account{.balance = 1, .incarnation = Incarnation{1, 0}};
    constexpr uint64_t NUM_SLOTS = 8;
    StorageDeltas set_slots;
    StorageDeltas clear_slots;
    for (uint64_t i = 1; i <= NUM_SLOTS; ++i) {
        set_slots.emplace(
            bytes32_t{i}, StorageDelta{bytes32_t{}, bytes32_t{i}});
        clear_slots.emplace(
            bytes32_t{i}, StorageDelta{bytes32_t{i}, bytes32_t{}});
    }

    sctx.set_block_and_prefix(0);
    commit_simple(
        sctx,
        StateDeltas{
            {ADDR_A,
             StateDelta{
                 .account = {std::nullopt, account}, .storage = set_slots}},
            {ADDR_B, StateDelta{.account = {std::nullopt, account}}},
            {ADDR_C, StateDelta{.account = {std::nullopt, account}}}},
        Code{},
        bytes32_t{1},
        BlockHeader{.number = 1});
    sctx.finalize(1, bytes32_t{1});

    sctx.set_block_and_prefix(1);
    commit_simple(
        sctx,
        StateDeltas{
            {ADDR_A,
             StateDelta{.account = {account, account}, .storage = clear_slots}},
            {ADDR_B, StateDelta{.account = {account, std::nullopt}}},
            {ADDR_C, StateDelta{.account = {account, std::nullopt}}}},
        Code{},
        bytes32_t{2},
        BlockHeader{.number = 2});
    sctx.finalize(2, bytes32_t{2});

    auto const list = sctx.deletions.find(2);
    ASSERT_NE(list, nullptr);
    EXPECT_EQ(list->size(), NUM_SLOTS + 2);
    EXPECT_TRUE(std::ranges::is_sorted(*list, deletion_precedes));
}

// Segments can end inside a storage trie, and serving a cursor again gives
// the same segment, so a client can resend a lost one.
TEST_F(SegmentFixture, resend_inside_storage)
{
    init();
    constexpr auto slot_a = bytes32_t{uint64_t{0x00}};
    constexpr auto slot_b = bytes32_t{uint64_t{0x80}};
    ASSERT_NE(compute_page_key(slot_a), compute_page_key(slot_b));

    constexpr auto N = 1'000'000;
    bytes32_t parent_hash{NULL_HASH};
    load_header(
        sdb.load_root_for_version(N - 257),
        sdb,
        BlockHeader{.number = N - 257});
    for (size_t i = N - 256; i < N; ++i) {
        stdb.set_block_and_prefix(i - 1);
        commit_sequential(
            stdb,
            StateDeltas({}),
            Code{},
            BlockHeader{.parent_hash = parent_hash, .number = i});
        parent_hash = to_bytes(
            keccak256(rlp::encode_block_header(stdb.read_eth_header())));
    }
    commit_sequential(
        stdb,
        StateDeltas{
            {ADDR_A,
             StateDelta{
                 .account = {std::nullopt, Account{.balance = 100}},
                 .storage =
                     {{slot_a, {bytes32_t{}, bytes32_t{1}}},
                      {slot_b, {bytes32_t{}, bytes32_t{2}}}}}}},
        Code{},
        BlockHeader{.number = N});
    handle_target(
        cctx,
        BlockHeader{
            .parent_hash = parent_hash,
            .state_root = stdb.state_root(),
            .number = N});

    uint64_t const prefix = keccak256(ADDR_A.bytes).bytes[0];
    auto &rqs = client.rqs;
    std::optional<monad_sync_cursor> in_storage;
    while (!in_storage.has_value()) {
        std::ranges::rotate(
            rqs, std::ranges::find(rqs, prefix, &monad_sync_request::prefix));
        ASSERT_EQ(rqs.front().prefix, prefix);
        monad_statesync_server_run_once(server);
        auto const &done = net.segment_done.value();
        if (done.status == SYNC_SEGMENT_MORE &&
            done.next.phase == SYNC_CURSOR_TRIE &&
            done.next.path_nibbles == MONAD_SYNC_CURSOR_MAX_NIBBLES) {
            in_storage = done.next;
        }
    }

    monad_statesync_server_run_once(server);
    auto const segment = net.segment;
    auto const done = net.segment_done.value();
    ASSERT_EQ(segment.size(), 1);
    EXPECT_EQ(segment.front().first, SYNC_TYPE_UPSERT_STORAGE_PAGE);

    net.resume = in_storage;
    monad_statesync_server_run_once(server);
    EXPECT_EQ(net.segment, segment);
    ASSERT_EQ(net.segment_done->status, done.status);
    if (done.status == SYNC_SEGMENT_MORE) {
        EXPECT_TRUE(std::is_eq(compare(net.segment_done->next, done.next)));
    }

    run();
    EXPECT_TRUE(monad_statesync_client_finalize(cctx));
}

// A server that statesynced to old_target gave every leaf it took a version of
// its own, unlike one that executed every block. The segments of each pass
// after old_target move between the two, and must still bring the client to
// the target. The executed server serves every account and the synced server
// every node inside a storage trie, so the synced server resumes where the
// executed one stopped.
TEST_F(SegmentFixture, resume_across_servers)
{
    init();
    constexpr auto X = 0x5353535353535353535353535353535353535353_address;
    constexpr auto Y = 0x6464646464646464646464646464646464646464_address;
    constexpr auto slot_a = bytes32_t{uint64_t{0x00}};
    constexpr auto slot_b = bytes32_t{uint64_t{0x80}};
    constexpr auto init_a_slot =
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe_bytes32;
    constexpr uint64_t old_target = 3;
    constexpr uint64_t target = 6;

    std::vector<BlockHeader> headers;
    auto const execute = [&headers](
                             monad::Db &db,
                             TrieDb &tdb,
                             StateDeltas const &deltas,
                             Code const &code) {
        bytes32_t const parent_hash =
            headers.empty()
                ? NULL_HASH
                : to_bytes(keccak256(rlp::encode_block_header(headers.back())));
        commit_sequential(
            db,
            deltas,
            code,
            BlockHeader{.parent_hash = parent_hash, .number = headers.size()});
        return tdb.read_eth_header();
    };

    headers.push_back(execute(sctx, stdb, init_deltas(), init_code()));
    auto const b = stdb.read_account(ADDR_B);
    ASSERT_TRUE(b.has_value());
    auto richer_b = b;
    richer_b->balance += 1;
    headers.push_back(execute(
        sctx,
        stdb,
        StateDeltas{{ADDR_B, StateDelta{.account = {b, richer_b}}}},
        Code{}));
    headers.push_back(execute(
        sctx,
        stdb,
        StateDeltas{
            {X,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 1, .incarnation = Incarnation{2, 0}}},
                 .storage =
                     {{slot_a, {bytes32_t{}, bytes32_t{1}}},
                      {slot_b, {bytes32_t{}, bytes32_t{2}}}}}}},
        Code{}));
    auto const a = stdb.read_account(ADDR_A);
    headers.push_back(execute(
        sctx,
        stdb,
        StateDeltas{
            {ADDR_A,
             StateDelta{
                 .account = {a, a},
                 .storage = {{slot_b, {bytes32_t{}, bytes32_t{3}}}}}}},
        Code{}));
    ASSERT_EQ(headers.back().number, old_target);

    handle_target(cctx, headers.back());
    run();
    ASSERT_TRUE(client.success);

    SyncedServer synced{sctx, headers.back(), net};
    auto const b_key = concat(
        FINALIZED_NIBBLE,
        STATE_NIBBLE,
        NibblesView{keccak256({ADDR_B.bytes, sizeof(ADDR_B.bytes)})});
    auto const leaf_version = [&b_key](mpt::Db const &db) {
        auto const res = db.find(b_key, old_target);
        MONAD_ASSERT(res.has_value());
        return res.value().node->version;
    };
    EXPECT_EQ(leaf_version(sdb), 1);
    EXPECT_NE(leaf_version(synced.db), 1);
    // Each server reads the accounts it changes from its own state, as
    // execution does, so their incarnations differ.
    auto const later_block = [&](TrieDb &tdb, uint64_t const block) {
        auto const x = tdb.read_account(X);
        if (block == 4) {
            return StateDeltas{
                {X,
                 StateDelta{
                     .account = {x, x},
                     .storage = {{slot_a, {bytes32_t{1}, bytes32_t{4}}}}}}};
        }
        if (block == 5) {
            auto const acct_a = tdb.read_account(ADDR_A);
            return StateDeltas{
                {ADDR_A,
                 StateDelta{
                     .account = {acct_a, acct_a},
                     .storage = {{slot_a, {init_a_slot, bytes32_t{}}}}}},
                {Y,
                 StateDelta{.account = {std::nullopt, Account{.balance = 5}}}}};
        }
        auto const acct_b = tdb.read_account(ADDR_B);
        return StateDeltas{
            {ADDR_B, StateDelta{.account = {acct_b, std::nullopt}}},
            {X,
             StateDelta{
                 .account = {x, x},
                 .storage = {{slot_b, {bytes32_t{2}, bytes32_t{}}}}}}};
    };
    for (uint64_t block = old_target + 1; block <= target; ++block) {
        auto const header =
            execute(sctx, stdb, later_block(stdb, block), Code{});
        EXPECT_EQ(
            execute(
                synced.sctx,
                synced.tdb,
                later_block(synced.tdb, block),
                Code{}),
            header);
        headers.push_back(header);
    }

    handle_target(cctx, headers.back());
    // the state nibble, then the account hash
    constexpr size_t account_nibbles = 1 + 2 * KECCAK256_SIZE;
    auto const resume_nibbles = [this]() -> size_t {
        auto const &resume = net.resume;
        return resume.has_value() && resume->phase == SYNC_CURSOR_TRIE
                   ? resume->path_nibbles
                   : 0;
    };
    // One node per segment, so a segment that resumes at an account ends at
    // the account's first storage node in the pass.
    size_t storage_handovers = 0;
    bool executed_served_last = false;
    for (size_t i = 0; !client.rqs.empty(); ++i) {
        size_t const nibbles = resume_nibbles();
        bool const on_executed = nibbles == account_nibbles ||
                                 (nibbles < account_nibbles && i % 2 == 0);
        if (nibbles > account_nibbles && executed_served_last) {
            ++storage_handovers;
        }
        if (on_executed) {
            monad_statesync_server_run_once(server);
        }
        else {
            synced.run_once();
        }
        executed_served_last = on_executed;
    }
    EXPECT_GT(storage_handovers, 0);
    EXPECT_TRUE(client.success);
    EXPECT_TRUE(monad_statesync_client_finalize(cctx));
}

TEST(ProtocolValidation, storage_deletion_rejects_oversized_key)
{
    StatesyncProtocolV1_2 const proto{MONAD_STATESYNC_VERSION_1_2};

    Address const a{0xdeadbeef};
    byte_string const oversized_key(33, 0xff);

    byte_string buf{};
    buf += to_byte_string_view(a.bytes);
    buf += rlp::encode_string2(oversized_key);

    EXPECT_FALSE(proto.handle_upsert(
        nullptr, SYNC_TYPE_UPSERT_STORAGE_DELETE, buf.data(), buf.size()));
}

TEST(ProtocolValidation, upserts_reject_trailing_bytes)
{
    StatesyncProtocolV1_2 const proto{MONAD_STATESYNC_VERSION_1_2};

    auto const dbname = tmp_dbname();
    {
        monad::register_monad_state_machines();
        monad_statesync_client client;
        monad_statesync_client_context ctx{
            {dbname}, std::nullopt, 4, &client, &statesync_send_request};

        Address const a{0xdeadbeef};
        Account const acct{.balance = 1};
        bytes32_t const key{1};
        bytes32_t const val{2};

        auto account_buf = encode_account_db(a, acct);
        account_buf.push_back(0xff);
        EXPECT_FALSE(proto.handle_upsert(
            &ctx,
            SYNC_TYPE_UPSERT_ACCOUNT,
            account_buf.data(),
            account_buf.size()));

        byte_string storage_buf{};
        storage_buf += to_byte_string_view(a.bytes);
        storage_buf += encode_storage_db(key, val);
        storage_buf.push_back(0xff);
        EXPECT_FALSE(proto.handle_upsert(
            &ctx,
            SYNC_TYPE_UPSERT_STORAGE,
            storage_buf.data(),
            storage_buf.size()));

        byte_string account_delete_buf{};
        account_delete_buf += to_byte_string_view(a.bytes);
        account_delete_buf.push_back(0xff);
        EXPECT_FALSE(proto.handle_upsert(
            &ctx,
            SYNC_TYPE_UPSERT_ACCOUNT_DELETE,
            account_delete_buf.data(),
            account_delete_buf.size()));

        byte_string storage_delete_buf{};
        storage_delete_buf += to_byte_string_view(a.bytes);
        storage_delete_buf += rlp::encode_bytes32_compact(key);
        storage_delete_buf.push_back(0xff);
        EXPECT_FALSE(proto.handle_upsert(
            &ctx,
            SYNC_TYPE_UPSERT_STORAGE_DELETE,
            storage_delete_buf.data(),
            storage_delete_buf.size()));

        auto header_buf = rlp::encode_block_header(BlockHeader{.number = 1});
        header_buf.push_back(0xff);
        EXPECT_FALSE(proto.handle_upsert(
            &ctx,
            SYNC_TYPE_UPSERT_HEADER,
            header_buf.data(),
            header_buf.size()));
    }
    std::filesystem::remove(dbname);
}

namespace
{
    // addr followed by the page leaf, as SYNC_TYPE_UPSERT_STORAGE_PAGE carries
    // it; slots are given as (slot_key, value) so callers name real keys.
    byte_string page_record(
        Address const &addr,
        std::vector<std::pair<bytes32_t, bytes32_t>> const &slots)
    {
        MONAD_ASSERT(!slots.empty());
        auto const page_key = compute_page_key(slots.front().first);
        storage_page_t page;
        for (auto const &[slot_key, val] : slots) {
            MONAD_ASSERT(compute_page_key(slot_key) == page_key);
            page.set(compute_slot_offset(slot_key), val);
        }
        byte_string record{addr.bytes, sizeof(addr.bytes)};
        record.append(encode_storage_page_db(page_key, page));
        return record;
    }

    struct BareClient
    {
        std::filesystem::path dbname;
        monad_statesync_client client;
        monad_statesync_client_context ctx;

        explicit BareClient(uint32_t const peer_version)
            : dbname{tmp_dbname()}
            , client{}
            , ctx{{dbname}, std::nullopt, 4, &client, &statesync_send_request}
        {
            monad_statesync_client_handle_new_peer(&ctx, 0, peer_version);
        }

        ~BareClient()
        {
            std::filesystem::remove(dbname);
        }
    };
}

// A peer at V2, the version deployed peers run, has no
// SYNC_TYPE_UPSERT_STORAGE_PAGE in its vocabulary. A server that sends one
// anyway -- by mistake, or a hostile/mismatched peer -- must fail the record
// rather than reach an assert, since this is unauthenticated wire input.
TEST(ProtocolValidation, page_record_rejected_by_deployed_peer)
{
    monad::register_monad_state_machines();
    BareClient c{MONAD_STATESYNC_VERSION_1_2};

    auto const record = page_record(
        ADDR_A, {{bytes32_t{uint64_t{0x00}}, bytes32_t{uint64_t{0xaa}}}});
    EXPECT_FALSE(monad_statesync_client_handle_upsert(
        &c.ctx,
        0,
        SYNC_TYPE_UPSERT_STORAGE_PAGE,
        record.data(),
        record.size()));
}

// The page leaf comes off the wire, so every way it can fail to decode has to
// fail the record rather than abort: no address, no leaf, a truncated leaf,
// trailing bytes past a well-formed one, and a page key compute_page_key cannot
// produce, whose coverage no applied slot would ever map back to.
TEST(ProtocolValidation, malformed_page_record_rejected)
{
    monad::register_monad_state_machines();
    BareClient c{monad_statesync_version()};

    auto const send = [&c](byte_string const &record) {
        return monad_statesync_client_handle_upsert(
            &c.ctx,
            0,
            SYNC_TYPE_UPSERT_STORAGE_PAGE,
            record.data(),
            record.size());
    };

    auto const record = page_record(
        ADDR_A,
        {{bytes32_t{uint64_t{0x00}}, bytes32_t{uint64_t{0xaa}}},
         {bytes32_t{uint64_t{0x01}}, bytes32_t{uint64_t{0xbb}}}});
    ASSERT_GT(record.size(), sizeof(Address) + 1);

    EXPECT_FALSE(send(byte_string{ADDR_A.bytes, sizeof(ADDR_A.bytes) - 1}));
    EXPECT_FALSE(send(byte_string{ADDR_A.bytes, sizeof(ADDR_A.bytes)}));
    EXPECT_FALSE(send(record.substr(0, record.size() - 1)));

    byte_string trailing{record};
    trailing.push_back(0xff);
    EXPECT_FALSE(send(trailing));

    storage_page_t page;
    page.set(0, bytes32_t{uint64_t{0xaa}});
    byte_string non_canonical{ADDR_A.bytes, sizeof(ADDR_A.bytes)};
    non_canonical.append(encode_storage_page_db(
        0x0200000000000000000000000000000000000000000000000000000000000000_bytes32,
        page));
    EXPECT_FALSE(send(non_canonical));

    EXPECT_FALSE(c.ctx.covered_pages.contains(ADDR_A));
    EXPECT_TRUE(send(record));
    EXPECT_TRUE(c.ctx.covered_pages.contains(ADDR_A));
}

// Both storage record types name their key with an unbounded RLP string, and
// the decoder converts it with to_bytes, which asserts on more than 32 bytes.
// A record built by hand -- page_record() derives its key with
// compute_page_key and so cannot express this -- must be rejected instead.
TEST(ProtocolValidation, oversized_storage_key_rejected)
{
    monad::register_monad_state_machines();
    BareClient c{monad_statesync_version()};

    auto const send =
        [&c](monad_sync_type const type, byte_string const &record) {
            return monad_statesync_client_handle_upsert(
                &c.ctx, 0, type, record.data(), record.size());
        };

    byte_string const oversized(sizeof(bytes32_t) + 1, 0xff);
    auto const prefixed = [](byte_string const &leaf) {
        byte_string record{ADDR_A.bytes, sizeof(ADDR_A.bytes)};
        record.append(leaf);
        return record;
    };

    storage_page_t page;
    page.set(0, bytes32_t{uint64_t{0xaa}});
    EXPECT_FALSE(send(
        SYNC_TYPE_UPSERT_STORAGE_PAGE,
        prefixed(rlp::encode_list2(
            rlp::encode_string2(oversized),
            rlp::encode_string2(encode_storage_page(page))))));

    bytes32_t const val{uint64_t{0xaa}};
    EXPECT_FALSE(send(
        SYNC_TYPE_UPSERT_STORAGE,
        prefixed(rlp::encode_list2(
            rlp::encode_string2(oversized),
            rlp::encode_bytes32_compact(val)))));
    EXPECT_FALSE(send(
        SYNC_TYPE_UPSERT_STORAGE,
        prefixed(rlp::encode_list2(
            rlp::encode_bytes32_compact(val),
            rlp::encode_string2(oversized)))));

    EXPECT_FALSE(c.ctx.covered_pages.contains(ADDR_A));
    EXPECT_TRUE(c.ctx.deltas.empty());
    EXPECT_TRUE(c.ctx.buffered.empty());
}

// An empty page decodes fine but carries no slot, so accepting it would grant
// coverage that no slot backs. A slot-granular delete on that page in the same
// commit window would then rebuild it from empty and delete the whole page
// entry, dropping every slot held on disk for it.
TEST(ProtocolValidation, empty_page_record_rejected)
{
    monad::register_monad_state_machines();
    BareClient c{monad_statesync_version()};

    byte_string record{ADDR_A.bytes, sizeof(ADDR_A.bytes)};
    record.append(encode_storage_page_db(bytes32_t{}, storage_page_t{}));

    EXPECT_FALSE(monad_statesync_client_handle_upsert(
        &c.ctx,
        0,
        SYNC_TYPE_UPSERT_STORAGE_PAGE,
        record.data(),
        record.size()));
    EXPECT_FALSE(c.ctx.covered_pages.contains(ADDR_A));
}

// The commit window bounds slot deltas held, not records seen: a page record
// carrying n slots advances it by n, and the window closes on reaching the
// threshold rather than on an exact multiple of it, which a record worth more
// than one delta can step over.
TEST(ProtocolValidation, commit_window_counts_page_slots)
{
    monad::register_monad_state_machines();
    BareClient c{monad_statesync_version()};

    c.ctx.upserts_per_commit = 3;

    auto const send = [&c](byte_string const &record) {
        return monad_statesync_client_handle_upsert(
            &c.ctx,
            0,
            SYNC_TYPE_UPSERT_STORAGE_PAGE,
            record.data(),
            record.size());
    };

    ASSERT_TRUE(send(page_record(
        ADDR_A,
        {{bytes32_t{uint64_t{0x00}}, bytes32_t{uint64_t{0xaa}}},
         {bytes32_t{uint64_t{0x01}}, bytes32_t{uint64_t{0xbb}}}})));
    EXPECT_EQ(c.ctx.n_upserts, 2);
    EXPECT_TRUE(c.ctx.covered_pages.contains(ADDR_A));

    ASSERT_TRUE(send(page_record(
        ADDR_A,
        {{bytes32_t{uint64_t{0x80}}, bytes32_t{uint64_t{0xcc}}},
         {bytes32_t{uint64_t{0x81}}, bytes32_t{uint64_t{0xdd}}}})));
    EXPECT_EQ(c.ctx.n_upserts, 0);
    EXPECT_FALSE(c.ctx.covered_pages.contains(ADDR_A));
}

// Coverage is only ever valid for the delta set it was granted against, so it
// must not survive the commit that flushes those deltas. Without the clear, a
// later storage delete on a covered page rebuilds it from scratch and drops
// every slot the delete did not mention.
TEST(ProtocolValidation, coverage_does_not_survive_commit)
{
    monad::register_monad_state_machines();
    BareClient c{monad_statesync_version()};

    auto const record = page_record(
        ADDR_A, {{bytes32_t{uint64_t{0x00}}, bytes32_t{uint64_t{0xaa}}}});
    ASSERT_TRUE(monad_statesync_client_handle_upsert(
        &c.ctx,
        0,
        SYNC_TYPE_UPSERT_STORAGE_PAGE,
        record.data(),
        record.size()));
    ASSERT_TRUE(c.ctx.covered_pages.contains(ADDR_A));

    c.ctx.commit();
    EXPECT_FALSE(c.ctx.covered_pages.contains(ADDR_A));
}

// Deleting an account voids its pending storage without committing, so the
// coverage granted against those slots must go with them -- otherwise a later
// partial page for the same account is built from scratch and loses the rest.
TEST(ProtocolValidation, coverage_dropped_when_account_deleted)
{
    monad::register_monad_state_machines();
    BareClient c{monad_statesync_version()};

    auto const record = page_record(
        ADDR_A, {{bytes32_t{uint64_t{0x00}}, bytes32_t{uint64_t{0xaa}}}});
    ASSERT_TRUE(monad_statesync_client_handle_upsert(
        &c.ctx,
        0,
        SYNC_TYPE_UPSERT_STORAGE_PAGE,
        record.data(),
        record.size()));
    ASSERT_TRUE(c.ctx.covered_pages.contains(ADDR_A));

    ASSERT_TRUE(monad_statesync_client_handle_upsert(
        &c.ctx,
        0,
        SYNC_TYPE_UPSERT_ACCOUNT_DELETE,
        ADDR_A.bytes,
        sizeof(ADDR_A.bytes)));
    EXPECT_FALSE(c.ctx.covered_pages.contains(ADDR_A));
}

// The one commit that can land inside a page record: storage_update commits on
// an incarnation conflict, before any of this page's slots are recorded. Since
// that commit clears covered_pages, coverage has to be granted after the slot
// loop, not before it.
TEST(ProtocolValidation, coverage_granted_after_incarnation_commit)
{
    monad::register_monad_state_machines();
    BareClient c{monad_statesync_version()};

    auto const account = encode_account_db(ADDR_A, Account{.balance = 100});
    ASSERT_TRUE(monad_statesync_client_handle_upsert(
        &c.ctx, 0, SYNC_TYPE_UPSERT_ACCOUNT, account.data(), account.size()));
    c.ctx.commit();

    // With the account on disk, the delete becomes a pending nullopt delta,
    // which is what makes the next non-zero slot commit.
    ASSERT_TRUE(monad_statesync_client_handle_upsert(
        &c.ctx,
        0,
        SYNC_TYPE_UPSERT_ACCOUNT_DELETE,
        ADDR_A.bytes,
        sizeof(ADDR_A.bytes)));
    ASSERT_TRUE(c.ctx.deltas.contains(ADDR_A));
    ASSERT_FALSE(c.ctx.deltas.at(ADDR_A).has_value());

    auto const record = page_record(
        ADDR_A,
        {{bytes32_t{uint64_t{0x00}}, bytes32_t{uint64_t{0xaa}}},
         {bytes32_t{uint64_t{0x01}}, bytes32_t{uint64_t{0xbb}}}});
    ASSERT_TRUE(monad_statesync_client_handle_upsert(
        &c.ctx,
        0,
        SYNC_TYPE_UPSERT_STORAGE_PAGE,
        record.data(),
        record.size()));

    // The commit happened while applying the first slot, so it cleared nothing
    // this record contributed.
    EXPECT_FALSE(c.ctx.deltas.contains(ADDR_A));
    EXPECT_TRUE(c.ctx.covered_pages.contains(ADDR_A));
}

TEST(StatesyncVersion, wire_encoding)
{
    EXPECT_EQ(MONAD_STATESYNC_VERSION_1_2, 0x00010002u);
    EXPECT_EQ(MONAD_STATESYNC_VERSION_1_3, 0x00010003u);
}

TEST(StatesyncVersion, compatibility_range)
{
    EXPECT_EQ(monad_statesync_version(), MONAD_STATESYNC_VERSION);
    EXPECT_TRUE(monad_statesync_client_compatible(MONAD_STATESYNC_VERSION_MIN));
    EXPECT_TRUE(monad_statesync_client_compatible(MONAD_STATESYNC_VERSION_1_2));
    EXPECT_TRUE(monad_statesync_client_compatible(MONAD_STATESYNC_VERSION_1_3));
    // 0x00010001 is v1, which peers no longer speak.
    EXPECT_FALSE(
        monad_statesync_client_compatible(MONAD_STATESYNC_VERSION_MIN - 1));
    EXPECT_FALSE(
        monad_statesync_client_compatible(MONAD_STATESYNC_VERSION + 1));
}
