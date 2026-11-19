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
#include <category/core/int.hpp>
#include <category/core/keccak.hpp>
#include <category/crypto/hash256.h>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/rlp/int_rlp.hpp>
#include <category/execution/ethereum/core/rlp/transaction_rlp.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/core/withdrawal.hpp>
#include <category/execution/ethereum/db/commit_builder.hpp>
#include <category/execution/ethereum/db/test/commit_simple.hpp>
#include <category/execution/ethereum/db/trie_db.hpp>
#include <category/execution/ethereum/db/util.hpp>
#include <category/execution/ethereum/rlp/encode2.hpp>
#include <category/execution/ethereum/state2/state_deltas.hpp>
#include <category/execution/ethereum/trace/call_frame.hpp>
#include <category/execution/ethereum/trace/rlp/call_frame_rlp.hpp>
#include <category/execution/monad/db/page_commit_builder.hpp>
#include <category/mpt/db.hpp>
#include <category/mpt/detail/space_counters.hpp>
#include <category/mpt/detail/timeline.hpp>
#include <category/mpt/nibbles_view.hpp>
#include <category/mpt/node.hpp>
#include <category/mpt/ondisk_db_config.hpp>
#include <category/mpt/test/test_fixtures_gtest.hpp>
#include <category/mpt/traverse_util.hpp>
#include <category/mpt/trie.hpp>
#include <category/mpt/update.hpp>
#include <category/mpt/util.hpp>
#include <category/vm/evm/call_status.hpp>
#include <category/vm/vm.hpp>

#include <nlohmann/json.hpp>

#include <gmock/gmock.h>
#include <gtest/gtest.h>

#include <test_resource_data.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <iterator>
#include <memory>
#include <numeric>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

using namespace monad;
using namespace monad::test;
using namespace monad::literals;

namespace
{
    constexpr auto key1 =
        0x00000000000000000000000000000000000000000000000000000000cafebabe_bytes32;
    constexpr auto key2 =
        0x1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c_bytes32;
    constexpr auto value1 =
        0x0000000000000013370000000000000000000000000000000000000000000003_bytes32;
    constexpr auto value2 =
        0x0000000000000000000000000000000000000000000000000000000000000007_bytes32;

    struct InMemoryTrieDbFixture : public ::testing::Test
    {
        static constexpr bool on_disk = false;

        mpt::Db db{std::make_unique<InMemoryMachine>()};
        vm::VM vm;
    };

    struct OnDiskTrieDbFixture : public ::testing::Test
    {
        static constexpr bool on_disk = true;

        mpt::Db db{std::make_unique<OnDiskMachine>(), mpt::OnDiskDbConfig{}};
        vm::VM vm;
    };

    using OnDiskTrieDbWithFileFixture =
        OnDiskDbWithFileFixtureBase<OnDiskMachine>;

    ///////////////////////////////////////////
    // DB Getters
    ///////////////////////////////////////////
    std::vector<CallFrame> read_call_frame(
        mpt::Node::SharedPtr const root, mpt::Db &db,
        uint64_t const block_number, uint64_t const txn_idx)
    {
        using namespace mpt;

        using KeyedChunk = std::pair<Nibbles, byte_string>;

        Nibbles const min = mpt::concat(
            FINALIZED_NIBBLE,
            CALL_FRAME_NIBBLE,
            NibblesView{serialize_as_big_endian<sizeof(uint32_t)>(txn_idx)});
        Nibbles const max = mpt::concat(
            FINALIZED_NIBBLE,
            CALL_FRAME_NIBBLE,
            NibblesView{
                serialize_as_big_endian<sizeof(uint32_t)>(txn_idx + 1)});

        std::vector<KeyedChunk> chunks;
        RangedGetMachine machine{
            min,
            max,
            [&chunks](NibblesView const path, byte_string_view const value) {
                chunks.emplace_back(path, value);
            }};
        db.traverse(root, machine, block_number);
        MONAD_ASSERT(!chunks.empty());

        std::sort(
            chunks.begin(),
            chunks.end(),
            [](KeyedChunk const &c, KeyedChunk const &c2) {
                return c.first < NibblesView{c2.first};
            });

        byte_string const call_frames_encoded = std::accumulate(
            std::make_move_iterator(chunks.begin()),
            std::make_move_iterator(chunks.end()),
            byte_string{},
            [](byte_string acc, KeyedChunk chunk) {
                return std::move(acc) + std::move(chunk.second);
            });

        byte_string_view view{call_frames_encoded};
        auto const call_frame = rlp::decode_call_frames(view);
        MONAD_ASSERT(!call_frame.has_error());
        MONAD_ASSERT(view.empty());
        return call_frame.value();
    }

    std::pair<bytes32_t, bytes32_t> read_storage_and_slot(
        mpt::Node::SharedPtr const &root, mpt::Db const &db,
        uint64_t const block_number, Address const &addr, bytes32_t const &key)
    {
        auto const find_res = db.find(
            root,
            mpt::concat(
                FINALIZED_NIBBLE,
                STATE_NIBBLE,
                mpt::NibblesView{keccak256({addr.bytes, sizeof(addr.bytes)})},
                mpt::NibblesView{keccak256({key.bytes, sizeof(key.bytes)})}),
            block_number);
        if (!find_res.has_value()) {
            return {};
        }
        auto encoded_storage = find_res.value().node->value();
        auto const storage = decode_storage_db(encoded_storage);
        MONAD_ASSERT(!storage.has_error());
        return storage.value();
    }

    std::vector<Address>
    recover_senders(std::vector<Transaction> const &transactions)
    {
        std::vector<Address> senders;
        senders.reserve(transactions.size());
        for (auto const &tx : transactions) {
            auto const sender = recover_sender(tx);
            MONAD_ASSERT(sender.has_value());
            senders.emplace_back(sender.value());
        }
        return senders;
    }
}

template <typename TDB>
struct DBTest : public TDB
{
};

using DBTypes = ::testing::Types<InMemoryTrieDbFixture, OnDiskTrieDbFixture>;
TYPED_TEST_SUITE(DBTest, DBTypes);

TEST(DBTest, read_only)
{
    auto const name =
        std::filesystem::temp_directory_path() /
        (::testing::UnitTest::GetInstance()->current_test_info()->name() +
         std::to_string(rand()));
    {
        mpt::Db db{
            std::make_unique<OnDiskMachine>(),
            mpt::OnDiskDbConfig{.dbname_path = name, .chunk_capacity = 24}};
        TrieDb rw(db);

        Account const acct1{.nonce = 1};
        commit_sequential(
            rw,
            StateDeltas(
                {{ADDR_A,
                  StateDelta{
                      .account = {std::nullopt, acct1}, .storage = {}}}}),
            Code{},
            BlockHeader{.number = 0});
        Account const acct2{.nonce = 2};
        commit_sequential(
            rw,
            StateDeltas(
                {{ADDR_A,
                  StateDelta{.account = {acct1, acct2}, .storage = {}}}}),
            Code{},
            BlockHeader{.number = 1});

        mpt::AsyncIOContext io_ctx{
            mpt::ReadOnlyOnDiskDbConfig{.dbname_path = name}};
        mpt::Db ro_db{io_ctx};
        TrieDb ro{ro_db};
        ASSERT_EQ(ro.get_block_number(), 1);
        EXPECT_EQ(ro.read_account(ADDR_A), Account{.nonce = 2});
        ro.set_block_and_prefix(0);
        EXPECT_EQ(ro.read_account(ADDR_A), Account{.nonce = 1});

        Account const acct3{.nonce = 3};
        commit_sequential(
            rw,
            StateDeltas(
                {{ADDR_A,
                  StateDelta{.account = {acct2, acct3}, .storage = {}}}}),
            Code{},
            BlockHeader{.number = 2});
        // Read block 0
        EXPECT_EQ(ro.read_account(ADDR_A), Account{.nonce = 1});
        // Go forward to block 2
        ro.set_block_and_prefix(2);
        EXPECT_EQ(ro.read_account(ADDR_A), Account{.nonce = 3});
        // Go backward to block 1
        ro.set_block_and_prefix(1);
        EXPECT_EQ(ro.read_account(ADDR_A), Account{.nonce = 2});
        // Setting the same block number is no-op.
        ro.set_block_and_prefix(1);
        EXPECT_EQ(ro.read_account(ADDR_A), Account{.nonce = 2});
    }
    std::filesystem::remove(name);
}

TYPED_TEST(DBTest, read_storage)
{
    Account acct{.nonce = 1};
    TrieDb tdb{this->db};
    commit_sequential(
        tdb,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {std::nullopt, acct},
                  .storage = {{key1, {bytes32_t{}, value1}}}}}}),
        Code{},
        BlockHeader{});

    // Existing storage
    EXPECT_EQ(tdb.read_storage(ADDR_A, Incarnation{0, 0}, key1), value1);
    EXPECT_EQ(
        read_storage_and_slot(
            tdb.get_root(), this->db, tdb.get_block_number(), ADDR_A, key1)
            .first,
        key1);

    // Non-existing key
    EXPECT_EQ(tdb.read_storage(ADDR_A, Incarnation{0, 0}, key2), bytes32_t{});
    EXPECT_EQ(
        read_storage_and_slot(
            tdb.get_root(), this->db, tdb.get_block_number(), ADDR_A, key2)
            .first,
        bytes32_t{});

    // Non-existing account
    EXPECT_FALSE(tdb.read_account(ADDR_B).has_value());
    EXPECT_EQ(tdb.read_storage(ADDR_B, Incarnation{0, 0}, key1), bytes32_t{});
    EXPECT_EQ(
        read_storage_and_slot(
            tdb.get_root(), this->db, tdb.get_block_number(), ADDR_B, key1)
            .first,
        bytes32_t{});
}

TYPED_TEST(DBTest, read_code)
{
    Account acct_a{.balance = 1, .code_hash = A_CODE_HASH, .nonce = 1};
    TrieDb tdb{this->db};
    commit_sequential(
        tdb,
        StateDeltas({{ADDR_A, StateDelta{.account = {std::nullopt, acct_a}}}}),
        Code{{A_CODE_HASH, A_ICODE}},
        BlockHeader{.number = 0});

    auto const a_icode = tdb.read_code(A_CODE_HASH);
    EXPECT_EQ(byte_string_view(a_icode->code(), a_icode->size()), A_CODE);

    Account acct_b{.balance = 0, .code_hash = B_CODE_HASH, .nonce = 1};
    commit_sequential(
        tdb,
        StateDeltas({{ADDR_B, StateDelta{.account = {std::nullopt, acct_b}}}}),
        Code{{B_CODE_HASH, B_ICODE}},
        BlockHeader{.number = 1});

    auto const b_icode = tdb.read_code(B_CODE_HASH);
    EXPECT_EQ(byte_string_view(b_icode->code(), b_icode->size()), B_CODE);
}

TEST_F(OnDiskTrieDbFixture, get_proposal_block_ids)
{
    TrieDb tdb{db};
    tdb.reset_root(
        load_header(tdb.get_root(), db, BlockHeader{.number = 8}), 8);
    EXPECT_TRUE(get_proposal_block_ids(db, 8).empty());

    tdb.set_block_and_prefix(8);
    auto const round9_block_id = commit_sequential(
        tdb, StateDeltas({}), Code{}, BlockHeader{.number = 9});
    EXPECT_EQ(db.get_latest_finalized_version(), 9);
    {
        auto const proposals = get_proposal_block_ids(db, 9);
        EXPECT_EQ(proposals.size(), 1);
        EXPECT_EQ(proposals.front(), round9_block_id);
    }

    std::set<bytes32_t> block_ids;
    tdb.set_block_and_prefix(9); // block 9 finalized
    BlockHeader const header0{.number = 10};
    bytes32_t const block_id0{header0.number};
    block_ids.emplace(block_id0);
    commit_simple(tdb, StateDeltas({}), Code{}, block_id0, header0);
    {
        auto const proposals = get_proposal_block_ids(db, 10);
        EXPECT_EQ(std::set(proposals.begin(), proposals.end()), block_ids);
    }
    tdb.set_block_and_prefix(9);
    BlockHeader const header1{.number = 10};
    bytes32_t const block_id1{header1.number};
    block_ids.emplace(block_id1);
    commit_simple(tdb, StateDeltas({}), Code{}, block_id1, header1);
    {
        auto const proposals = get_proposal_block_ids(db, 10);
        EXPECT_EQ(std::set(proposals.begin(), proposals.end()), block_ids);
    }

    tdb.set_block_and_prefix(9);
    BlockHeader const header2{.number = 10};
    bytes32_t const block_id2{header2.number};
    block_ids.emplace(block_id2);
    commit_simple(tdb, StateDeltas({}), Code{}, block_id2, header2);

    tdb.finalize(10, block_id0);
    EXPECT_EQ(db.get_latest_finalized_version(), 10);
    {
        auto proposals = get_proposal_block_ids(db, 10);
        EXPECT_EQ(std::set(proposals.begin(), proposals.end()), block_ids);
    }
}

TEST_F(OnDiskTrieDbFixture, get_proposal_block_ids_skips_old_format_prefix)
{
    TrieDb tdb{db};
    tdb.reset_root(
        load_header(tdb.get_root(), db, BlockHeader{.number = 8}), 8);
    tdb.set_block_and_prefix(8);
    commit_sequential(tdb, StateDeltas({}), Code{}, BlockHeader{.number = 9});

    tdb.set_block_and_prefix(9);
    bytes32_t block_id;
    std::memset(block_id.bytes, 0x55, sizeof(block_id.bytes));
    commit_simple(tdb, StateDeltas({}), Code{}, block_id, {.number = 10});

    // An old-format proposal: a value under a 17-nibble prefix, ordered
    // before the real proposal (first block-id nibble 1 < 5).
    auto const old_key = mpt::concat(
        PROPOSAL_NIBBLE, mpt::NibblesView{0x1111111111111111_bytes});
    auto const old_value = 0x01_bytes;
    auto old_update = mpt::make_update(old_key, old_value);
    mpt::UpdateList updates;
    updates.push_front(old_update);
    db.upsert(db.load_root_for_version(10), std::move(updates), 10);

    auto const proposals = get_proposal_block_ids(db, 10);
    ASSERT_EQ(proposals.size(), 1);
    EXPECT_EQ(proposals.front(), block_id);
}

// Tests the !is_current_block path in finalize: commit two blocks as proposals,
// then finalize the earlier one while the in-memory trie is at the later block.
// Verifies that the in-memory trie is preserved and that set_block_and_prefix
// correctly reloads the finalized state from disk.
TEST_F(OnDiskTrieDbFixture, finalize_earlier_block_preserves_in_memory_trie)
{
    Account const acct_10{.balance = 100};
    Account const acct_11{.balance = 200};

    TrieDb tdb{db};
    load_header({}, db, BlockHeader{.number = 9});

    // Commit block 10 as a proposal
    tdb.set_block_and_prefix(9);
    bytes32_t const p10{10};
    commit_simple(
        tdb,
        StateDeltas{{ADDR_A, StateDelta{.account = {std::nullopt, acct_10}}}},
        Code{},
        p10,
        BlockHeader{.number = 10});

    // Finalize block 10 and advance to finalized state
    tdb.finalize(10, p10);
    tdb.set_block_and_prefix(10); // finalized
    EXPECT_EQ(tdb.read_account(ADDR_A).value().balance, 100);

    // Commit block 11 as a proposal — block_number_ becomes 11
    bytes32_t const p11{11};
    commit_simple(
        tdb,
        StateDeltas{{ADDR_A, StateDelta{.account = {acct_10, acct_11}}}},
        Code{},
        p11,
        BlockHeader{.number = 11});
    EXPECT_EQ(tdb.get_block_number(), 11);

    // Commit block 12 as a proposal on top of block 11
    Account const acct_12{.balance = 300};
    bytes32_t const p12{12};
    tdb.set_block_and_prefix(11, p11);
    commit_simple(
        tdb,
        StateDeltas{{ADDR_A, StateDelta{.account = {acct_11, acct_12}}}},
        Code{},
        p12,
        BlockHeader{.number = 12});
    EXPECT_EQ(tdb.get_block_number(), 12);

    // Finalizing a different block (11) than current block (12) should only
    // persist finalized state to disk without disturbing the in-memory trie for
    // block 12.
    tdb.finalize(11, p11);
    EXPECT_EQ(tdb.get_block_number(), 12);

    // The in-memory trie for block 12 is still valid
    tdb.set_block_and_prefix(12, p12);
    EXPECT_EQ(tdb.read_account(ADDR_A).value().balance, 300);

    // set to finalized block 11 should reload from disk
    tdb.set_block_and_prefix(11);
    EXPECT_EQ(tdb.read_account(ADDR_A).value().balance, 200);
}

TYPED_TEST(DBTest, ModifyStorageOfAccount)
{
    Account acct{.balance = 1'000'000, .code_hash = {}, .nonce = 1337};
    TrieDb tdb{this->db};
    commit_sequential(
        tdb,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {std::nullopt, acct},
                  .storage =
                      {{key1, {bytes32_t{}, value1}},
                       {key2, {bytes32_t{}, value2}}}}}}),
        Code{},
        BlockHeader{.number = 0});

    acct = tdb.read_account(ADDR_A).value();
    commit_sequential(
        tdb,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {acct, acct},
                  .storage = {{key2, {value2, value1}}}}}}),
        Code{},
        BlockHeader{.number = 1});

    EXPECT_EQ(
        tdb.state_root(),
        0x6303ffa4281cd596bc9fbfc21c28c1721ee64ec8e0f5753209eb8a13a739dae8_bytes32);
}

TYPED_TEST(DBTest, touch_without_modify_regression)
{
    TrieDb tdb{this->db};
    commit_sequential(
        tdb,
        StateDeltas(
            {{ADDR_A, StateDelta{.account = {std::nullopt, std::nullopt}}}}),
        Code{},
        BlockHeader{});

    EXPECT_EQ(tdb.read_account(ADDR_A), std::nullopt);
    EXPECT_EQ(tdb.state_root(), NULL_ROOT);
}

TYPED_TEST(DBTest, delete_account_modify_storage_regression)
{
    Account acct{.balance = 1'000'000, .code_hash = {}, .nonce = 1337};
    TrieDb tdb{this->db};
    commit_sequential(
        tdb,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {std::nullopt, acct},
                  .storage =
                      {{key1, {bytes32_t{}, value1}},
                       {key2, {bytes32_t{}, value2}}}}}}),
        Code{},
        BlockHeader{.number = 0});

    commit_sequential(
        tdb,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {acct, std::nullopt},
                  .storage =
                      {{key1, {value1, value2}}, {key2, {value2, value1}}}}}}),
        Code{},
        BlockHeader{.number = 1});

    EXPECT_EQ(tdb.read_account(ADDR_A), std::nullopt);
    EXPECT_EQ(tdb.read_storage(ADDR_A, Incarnation{0, 0}, key1), bytes32_t{});
    EXPECT_EQ(tdb.state_root(), NULL_ROOT);
}

TYPED_TEST(DBTest, storage_deletion)
{
    Account acct{.balance = 1'000'000, .code_hash = {}, .nonce = 1337};

    TrieDb tdb{this->db};
    commit_sequential(
        tdb,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {std::nullopt, acct},
                  .storage =
                      {{key1, {bytes32_t{}, value1}},
                       {key2, {bytes32_t{}, value2}}}}}}),
        Code{},
        BlockHeader{.number = 0});

    acct = tdb.read_account(ADDR_A).value();
    commit_sequential(
        tdb,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {acct, acct},
                  .storage = {{key1, {value1, bytes32_t{}}}}}}}),
        Code{},
        BlockHeader{.number = 1});

    EXPECT_EQ(
        tdb.state_root(),
        0x1f54a52a44ffa5b8298f7ed596dea62455816e784dce02d79ea583f3a4146598_bytes32);
}

TYPED_TEST(DBTest, commit_receipts_transactions)
{

    TrieDb tdb{this->db};
    // empty receipts
    commit_sequential(tdb, StateDeltas({}), Code{}, BlockHeader{});
    EXPECT_EQ(tdb.receipts_root(), NULL_ROOT);

    std::vector<Receipt> receipts;
    receipts.emplace_back(Receipt{
        .status = 1, .gas_used = 21'000, .type = TransactionType::legacy});
    receipts.emplace_back(Receipt{
        .status = 1, .gas_used = 42'000, .type = TransactionType::legacy});

    // receipt with log
    Receipt rct{
        .status = 1, .gas_used = 65'092, .type = TransactionType::legacy};
    rct.add_log(Receipt::Log{
        .data =
            0x000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043b2126e7a22e0c288dfb469e3de4d2c097f3ca0000000000000000000000000000000000000000000000001195387bce41fd4990000000000000000000000000000000000000000000000000000000000000000_bytes,
        .topics =
            {0xf341246adaac6f497bc2a656f546ab9e182111d630394f0c57c710a59a2cb567_bytes32},
        .address = 0x8d12a197cb00d4747a1fe03395095ce2a5cc6819_address});
    receipts.push_back(std::move(rct));

    std::vector<Transaction> transactions;
    std::vector<monad_hash256> tx_hash;
    static constexpr auto price{20'000'000'000};
    static constexpr auto value{0xde0b6b3a7640000_u256};
    static constexpr auto r{
        0x28ef61340bd939bc2195fe537567866003e1a15d3c71ff63e1590620aa636276_u256};
    static constexpr auto s{
        0x67cbe9d8997f761aecb703304b3800ccf555c9f3dc64214b297fb1966a3b6d83_u256};
    static constexpr auto to_addr{
        0x3535353535353535353535353535353535353535_address};

    Transaction t1{
        .sc = {.signature = {.r = r, .s = s}}, // no chain_id in legacy txs
        .nonce = 9,
        .max_fee_per_gas = price,
        .gas_limit = 21'000,
        .value = value};
    Transaction t2{
        .sc = {.signature = {.r = r, .s = s}, .chain_id = 5}, // Goerli
        .nonce = 10,
        .max_fee_per_gas = price,
        .gas_limit = 21'000,
        .value = value,
        .to = to_addr};
    Transaction t3 = t2;
    t3.nonce = 11;
    tx_hash.emplace_back(
        keccak256(rlp::encode_transaction(transactions.emplace_back(t1))));
    tx_hash.emplace_back(
        keccak256(rlp::encode_transaction(transactions.emplace_back(t2))));
    tx_hash.emplace_back(
        keccak256(rlp::encode_transaction(transactions.emplace_back(t3))));
    ASSERT_EQ(receipts.size(), transactions.size());

    std::vector<std::vector<CallFrame>> call_frames;
    call_frames.resize(receipts.size());
    constexpr uint64_t first_block = 1;
    std::vector<Address> senders = recover_senders(transactions);
    commit_sequential(
        tdb,
        StateDeltas({}),
        Code{},
        BlockHeader{.number = first_block},
        receipts,
        call_frames,
        senders,
        transactions);
    EXPECT_EQ(
        tdb.receipts_root(),
        0x7ea023138ee7d80db04eeec9cf436dc35806b00cc5fe8e5f611fb7cf1b35b177_bytes32);
    EXPECT_EQ(
        tdb.transactions_root(),
        0xfb4fce4331706502d2893deafe470d4cc97b4895294f725ccb768615a5510801_bytes32);

    auto verify_read_and_parse_receipt = [&](uint64_t const block_id) {
        size_t log_i = 0;
        for (unsigned i = 0; i < receipts.size(); ++i) {
            auto find_res = this->db.find(
                tdb.get_root(),
                mpt::concat(
                    FINALIZED_NIBBLE,
                    RECEIPT_NIBBLE,
                    mpt::NibblesView{rlp::encode_unsigned<unsigned>(i)}),
                block_id);
            ASSERT_TRUE(find_res.has_value());
            auto node_value = find_res.value().node->value();
            auto const decode_res = decode_receipt_db(node_value);
            ASSERT_TRUE(decode_res.has_value());
            auto const [receipt, log_index_begin] = decode_res.value();
            EXPECT_EQ(receipt, receipts[i]) << i;
            EXPECT_EQ(log_index_begin, log_i);
            log_i += receipt.logs.size();
        }
    };

    auto verify_read_and_parse_transaction = [&](uint64_t const block_id) {
        for (unsigned i = 0; i < transactions.size(); ++i) {
            auto find_res = this->db.find(
                tdb.get_root(),
                mpt::concat(
                    FINALIZED_NIBBLE,
                    TRANSACTION_NIBBLE,
                    mpt::NibblesView{rlp::encode_unsigned<unsigned>(i)}),
                block_id);
            ASSERT_TRUE(find_res.has_value());
            auto node_value = find_res.value().node->value();
            auto const decode_res = decode_transaction_db(node_value);
            ASSERT_TRUE(decode_res.has_value());
            auto const [tx, sender] = decode_res.value();
            EXPECT_EQ(tx, transactions[i]) << i;
            EXPECT_EQ(sender, senders[i]) << i;
        }
    };
    auto verify_tx_hash = [&](monad_hash256 const &tx_hash,
                              uint64_t const block_id,
                              unsigned const tx_idx) {
        auto const find_res = this->db.find(
            tdb.get_root(),
            concat(FINALIZED_NIBBLE, TX_HASH_NIBBLE, mpt::NibblesView{tx_hash}),
            tdb.get_block_number());
        EXPECT_TRUE(find_res.has_value());
        EXPECT_EQ(
            find_res.value().node->value(),
            rlp::encode_list2(
                rlp::encode_unsigned(block_id), rlp::encode_unsigned(tx_idx)));
    };
    verify_tx_hash(tx_hash[0], first_block, 0);
    verify_tx_hash(tx_hash[1], first_block, 1);
    verify_tx_hash(tx_hash[2], first_block, 2);
    verify_read_and_parse_receipt(first_block);
    verify_read_and_parse_transaction(first_block);

    // A new receipt trie with eip1559 transaction type
    constexpr uint64_t second_block = 2;
    receipts.clear();
    receipts.emplace_back(Receipt{
        .status = 1, .gas_used = 34865, .type = TransactionType::eip1559});
    receipts.emplace_back(Receipt{
        .status = 1, .gas_used = 77969, .type = TransactionType::eip1559});
    transactions.clear();
    t1.nonce = 12;
    t2.nonce = 13;
    tx_hash.emplace_back(
        keccak256(rlp::encode_transaction(transactions.emplace_back(t1))));
    tx_hash.emplace_back(
        keccak256(rlp::encode_transaction(transactions.emplace_back(t2))));
    ASSERT_EQ(receipts.size(), transactions.size());
    call_frames.resize(receipts.size());
    senders = recover_senders(transactions);
    commit_sequential(
        tdb,
        StateDeltas({}),
        Code{},
        BlockHeader{.number = second_block},
        receipts,
        call_frames,
        senders,
        transactions);
    EXPECT_EQ(
        tdb.receipts_root(),
        0x61f9b4707b28771a63c1ac6e220b2aa4e441dd74985be385eaf3cd7021c551e9_bytes32);
    EXPECT_EQ(
        tdb.transactions_root(),
        0x0800aa3014aaa87b4439510e1206a7ef2568337477f0ef0c444cbc2f691e52cf_bytes32);
    verify_tx_hash(tx_hash[0], first_block, 0);
    verify_tx_hash(tx_hash[1], first_block, 1);
    verify_tx_hash(tx_hash[2], first_block, 2);
    verify_tx_hash(tx_hash[3], second_block, 0);
    verify_tx_hash(tx_hash[4], second_block, 1);
    verify_read_and_parse_receipt(second_block);
    verify_read_and_parse_transaction(second_block);
}

TEST_F(OnDiskTrieDbWithFileFixture, get_transactions)
{

    TrieDb tdb{this->db};

    static constexpr auto price{20'000'000'000};
    static constexpr auto value{0xde0b6b3a7640000_u256};
    static constexpr auto r{
        0x28ef61340bd939bc2195fe537567866003e1a15d3c71ff63e1590620aa636276_u256};
    static constexpr auto s{
        0x67cbe9d8997f761aecb703304b3800ccf555c9f3dc64214b297fb1966a3b6d83_u256};
    static constexpr auto to_addr{
        0x3535353535353535353535353535353535353535_address};

    constexpr uint64_t block_number = 0;
    constexpr unsigned total_txs = 4096;
    std::vector<Transaction> transactions;
    transactions.reserve(total_txs);
    Transaction tx{
        .sc = {.signature = {.r = r, .s = s}}, // no chain_id in legacy txs
        .nonce = 9,
        .max_fee_per_gas = price,
        .gas_limit = 21'000,
        .value = value,
        .to = to_addr};
    for (unsigned i = 0; i < total_txs; ++i) {
        transactions.emplace_back(tx);
        tx.nonce++;
    }
    std::vector<std::vector<CallFrame>> call_frames;
    std::vector<Receipt> receipts;
    receipts.resize(transactions.size());
    call_frames.resize(receipts.size());
    std::vector<Address> const senders = recover_senders(transactions);
    commit_sequential(
        tdb,
        StateDeltas({}),
        Code{},
        BlockHeader{.number = block_number},
        receipts,
        call_frames,
        senders,
        transactions);

    auto verify_transactions = [&](auto &db) {
        auto const txs_res = get_transactions(db, block_number);
        ASSERT_TRUE(txs_res.has_value());
        auto const &txs = txs_res.value();
        EXPECT_EQ(txs.size(), transactions.size());
        for (size_t i = 0; i < txs.size(); ++i) {
            EXPECT_EQ(txs[i], transactions[i]);
        }
    };

    // RWDb
    verify_transactions(this->db);

    { // service-thread read-only Db
        mpt::Db rodb{mpt::ReadOnlyOnDiskDbConfig{.dbname_path = this->dbname}};
        verify_transactions(rodb);
    }

    { // blocking read-only Db
        mpt::AsyncIOContext io_ctx{
            mpt::ReadOnlyOnDiskDbConfig{.dbname_path = this->dbname}};
        mpt::Db rodb{io_ctx};
        verify_transactions(rodb);
    }
}

TEST_F(OnDiskTrieDbWithFileFixture, get_receipts)
{
    TrieDb tdb{this->db};

    constexpr uint64_t block_number = 0;
    constexpr unsigned total_receipts = 300;
    std::vector<Receipt> receipts;
    receipts.reserve(total_receipts);
    std::vector<Transaction> transactions;
    transactions.reserve(total_receipts);
    for (unsigned i = 0; i < total_receipts; ++i) {
        receipts.emplace_back(
            Receipt{.status = i % 2, .gas_used = 21'000 * (i + 1)});
        transactions.emplace_back(Transaction{.nonce = i});
    }
    std::vector<std::vector<CallFrame>> const call_frames(receipts.size());
    std::vector<Address> const senders(receipts.size());
    commit_sequential(
        tdb,
        StateDeltas({}),
        Code{},
        BlockHeader{.number = block_number},
        receipts,
        call_frames,
        senders,
        transactions);

    auto verify_receipts = [&](auto &db) {
        auto const read = get_receipts(db, block_number);
        ASSERT_TRUE(read.has_value());
        EXPECT_EQ(read.value(), receipts);
    };

    // RWDb
    verify_receipts(this->db);

    { // service-thread read-only Db
        mpt::Db rodb{mpt::ReadOnlyOnDiskDbConfig{.dbname_path = this->dbname}};
        verify_receipts(rodb);
    }

    { // blocking read-only Db
        mpt::AsyncIOContext io_ctx{
            mpt::ReadOnlyOnDiskDbConfig{.dbname_path = this->dbname}};
        mpt::Db rodb{io_ctx};
        verify_receipts(rodb);
    }
}

TYPED_TEST(DBTest, to_json)
{
    // TODO: typed test doesn't really make sense here, split to two different
    // tests
    std::filesystem::path dbname{};
    if (this->on_disk) {
        dbname = {
            MONAD_ASYNC_NAMESPACE::working_temporary_directory() /
            "monad_test_db_to_json"};
    }
    auto db = [&] {
        if (this->on_disk) {
            return mpt::Db{
                std::make_unique<OnDiskMachine>(),
                mpt::OnDiskDbConfig{
                    .dbname_path = dbname, .chunk_capacity = 24}};
        }
        return mpt::Db{std::make_unique<InMemoryMachine>()};
    }();
    TrieDb tdb{db};
    load_db(tdb, 0);

    auto const expected_payload = nlohmann::json::parse(R"(
{
  "0x03601462093b5945d1676df093446790fd31b20e7b12a2e8e5e09d068109616b": {
    "balance": "838137708090664833",
    "code": "0x",
    "address": "0xa94f5374fce5edbc8e2a8697c15331677e6ebf0b",
    "nonce": "0x1",
    "storage": {}
  },
  "0x227a737497210f7cc2f464e3bfffadefa9806193ccdf873203cd91c8d3eab518": {
    "balance": "838137708091124174",
    "code":
    "0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0160005500",
    "address": "0x0000000000000000000000000000000000000100",
    "nonce": "0x0",
    "storage": {
      "0x290decd9548b62a8d60345a988386fc84ba6bc95484008f6362f93160ef3e563":
      {
        "slot": "0x0000000000000000000000000000000000000000000000000000000000000000",
        "value": "0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe"
      }
    }
  },
  "0x4599828688a5c37132b6fc04e35760b4753ce68708a7b7d4d97b940047557fdb": {
    "balance": "838137708091124174",
    "code":
    "0x60047fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0160005500",
    "address": "0x0000000000000000000000000000000000000101",
    "nonce": "0x0",
    "storage": {}
  },
  "0x4c933a84259efbd4fb5d1522b5255e6118da186a2c71ec5efaa5c203067690b7": {
    "balance": "838137708091124174",
    "code":
    "0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff60010160005500",
    "address": "0x0000000000000000000000000000000000000104",
    "nonce": "0x0",
    "storage": {}
  },
  "0x9d860e7bb7e6b09b87ab7406933ef2980c19d7d0192d8939cf6dc6908a03305f": {
    "balance": "459340",
    "code": "0x",
    "address": "0x2adc25665018aa1fe0e6bc666dac8fc2697ff9ba",
    "nonce": "0x0",
    "storage": {}
  },
  "0xa17eacbc25cda025e81db9c5c62868822c73ce097cee2a63e33a2e41268358a1": {
    "balance": "838137708091124174",
    "code":
    "0x60017fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0160005500",
    "address": "0x0000000000000000000000000000000000000102",
    "nonce": "0x0",
    "storage": {}
  },
  "0xa5cc446814c4e9060f2ecb3be03085683a83230981ca8f19d35a4438f8c2d277": {
    "balance": "838137708091124174",
    "code": "0x600060000160005500",
    "address": "0x0000000000000000000000000000000000000103",
    "nonce": "0x0",
    "storage": {}
  },
  "0xf057b39b049c7df5dfa86c4b0869abe798cef059571a5a1e5bbf5168cf6c097b": {
    "balance": "838137708091124175",
    "code": "0x600060006000600060006004356101000162fffffff100",
    "address": "0xcccccccccccccccccccccccccccccccccccccccc",
    "nonce": "0x0",
    "storage": {}
  }
})");

    // RWDb or in memory Db
    EXPECT_EQ(expected_payload, tdb.to_json());
    if (this->on_disk) {
        // also test to_json from a read only db
        mpt::AsyncIOContext io_ctx{
            mpt::ReadOnlyOnDiskDbConfig{.dbname_path = dbname}};
        mpt::Db ro_db{io_ctx};
        TrieDb ro{ro_db};
        EXPECT_EQ(expected_payload, ro.to_json());

        std::filesystem::remove(dbname);
    }
}

TYPED_TEST(DBTest, commit_call_frames)
{
    TrieDb tdb{this->db};

    CallFrame const call_frame1{
        .type = CallType::CALL,
        .flags = 1, // static call
        .from = ADDR_A,
        .to = ADDR_B,
        .value = 11'111u,
        .gas = 100'000u,
        .gas_used = 21'000u,
        .input = byte_string{0xaa, 0xbb, 0xcc},
        .output = byte_string{},
        .status = CallStatus::Success,
        .depth = 0,
    };

    CallFrame const call_frame2{
        .type = CallType::DELEGATECALL,
        .flags = 0,
        .from = ADDR_B,
        .to = ADDR_A,
        .value = 0,
        .gas = 10'000u,
        .gas_used = 10'000u,
        .input = byte_string{0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0x01},
        .output = byte_string{0x01, 0x02},
        .status = CallStatus::Revert,
        .depth = 1,
    };

    constexpr uint64_t NUM_TXNS = 1000;

    static byte_string const encoded_txn = byte_string{0x1a, 0x1b, 0x1c};
    std::vector<CallFrame> const call_frame{call_frame1, call_frame2};
    std::vector<std::vector<CallFrame>> call_frames;
    call_frames.reserve(NUM_TXNS);
    for (uint64_t txn = 0; txn < NUM_TXNS; ++txn) {
        call_frames.emplace_back(call_frame);
    }
    std::vector<Receipt> const receipts(call_frames.size());
    // need to increment the nonce of transactions
    std::vector<Transaction> transactions;
    transactions.reserve(call_frames.size());
    for (uint64_t nonce = 0; nonce < call_frames.size(); ++nonce) {
        transactions.push_back(Transaction{.nonce = nonce});
    }
    std::vector<Address> const senders{call_frames.size()};
    commit_sequential(
        tdb,
        StateDeltas({}),
        Code{},
        BlockHeader{},
        receipts,
        call_frames,
        senders,
        transactions);

    for (uint64_t txn = 0; txn < NUM_TXNS; ++txn) {
        auto const &res = read_call_frame(
            tdb.get_root(), this->db, tdb.get_block_number(), txn);
        ASSERT_TRUE(!res.empty());
        ASSERT_TRUE(res.size() == 2);
        EXPECT_EQ(res[0], call_frame1);
        EXPECT_EQ(res[1], call_frame2);
    }
}

namespace monad::mpt::test
{
    struct DbAccessor
    {
        static UpdateAux &aux(Db &db)
        {
            return const_cast<UpdateAux &>(db.aux());
        }
    };
}

namespace
{
    Address settlement_address(uint32_t const i)
    {
        Address address{};
        std::memcpy(address.bytes, &i, sizeof(i));
        address.bytes[19] = 0x77;
        return address;
    }

    StateDeltas account_updates(
        uint32_t const first, uint32_t const count, uint64_t const nonce)
    {
        StateDeltas deltas;
        for (uint32_t i = first; i < first + count; ++i) {
            deltas.emplace(
                settlement_address(i),
                StateDelta{
                    .account =
                        {std::nullopt,
                         Account{.balance = nonce, .nonce = nonce}},
                    .storage = {}});
        }
        return deltas;
    }

    struct list_excess
    {
        int64_t fast;
        int64_t slow;

        bool operator==(list_excess const &) const = default;
    };

    // Live bytes the counters hold minus those a walk of the newest
    // finalized version finds under the finalized prefix, per list. The walk
    // leaves out what the counters do unless `whole_block_data`.
    list_excess
    excess_over_walk(mpt::Db &db, bool const whole_block_data = false)
    {
        auto &aux = mpt::test::DbAccessor::aux(db);
        uint64_t const version = db.get_latest_finalized_version();
        auto const root = aux.metadata_ctx().get_root_offset_at_version(
            version, mpt::timeline_id::primary);
        OnDiskMachine machine;
        auto const walked = mpt::detail::walk_live_bytes(
            aux,
            root,
            version,
            mpt::timeline_id::primary,
            finalized_nibbles,
            whole_block_data ? nullptr : &machine);
        auto const counted = aux.live_bytes();
        MONAD_ASSERT(walked.has_value() && counted.has_value());
        return {
            .fast = static_cast<int64_t>(counted->fast) -
                    static_cast<int64_t>(walked->fast),
            .slow = static_cast<int64_t>(counted->slow) -
                    static_cast<int64_t>(walked->slow)};
    }

    int64_t slow_excess_over_walk(mpt::Db &db)
    {
        return excess_over_walk(db).slow;
    }

    // Every kind of block data that is replaced whole each block, sized by
    // the block number.
    void commit_with_block_data(TrieDb &tdb, uint64_t const n)
    {
        CallFrame const frame{
            .type = CallType::CALL,
            .gas = 21'000u,
            .input = byte_string(static_cast<size_t>(n % 7) * 40, 0xaa)};
        size_t const txns = 2 + n % 6;
        std::vector<std::vector<CallFrame>> const call_frames(
            txns, std::vector<CallFrame>{frame, frame});
        std::vector<Receipt> const receipts(txns);
        std::vector<Transaction> transactions;
        transactions.reserve(txns);
        for (uint64_t i = 0; i < txns; ++i) {
            transactions.push_back(Transaction{.nonce = n * 100 + i});
        }
        std::vector<Address> const senders(txns);
        commit_sequential(
            tdb,
            account_updates(static_cast<uint32_t>((n * 7) % 180), 20, n),
            Code{},
            BlockHeader{.number = n},
            receipts,
            call_frames,
            senders,
            transactions,
            {},
            std::vector<Withdrawal>(n % 3));
    }

    // Writes accounts [0, 2000) straight to the slow list under the finalized
    // prefix, as a snapshot load does, at version 8. Returns the counters'
    // excess over the walk at that point: the load's own finalized-prefix
    // node, which finalize later replaces.
    int64_t load_state_to_slow(mpt::Db &db, TrieDb &tdb)
    {
        auto builder = make_commit_builder(8, tdb);
        builder->add_state_deltas(account_updates(0, 2000, 1));
        auto root = db.upsert(
            tdb.get_root(),
            builder->build(finalized_nibbles),
            8,
            /*enable_compaction=*/false,
            /*can_write_to_fast=*/false);
        // The header goes last: an upsert's can_write_to_fast stays in
        // effect for the following copy_trie, and a running node's last
        // write before a commit is to the fast list.
        root = load_header(std::move(root), db, BlockHeader{.number = 8});
        tdb.reset_root(root, 8);
        db.update_finalized_version(8);
        tdb.set_block_and_prefix(8);
        return slow_excess_over_walk(db);
    }

    bytes32_t proposal_id(char const fork, uint64_t const n)
    {
        return bytes32_t{(fork == 'A' ? 1000u : 2000u) + n};
    }
}

struct OnDiskTrieDbSettlement : public ::testing::Test
{
    mpt::Db db{
        std::make_unique<OnDiskMachine>(),
        mpt::OnDiskDbConfig{.compaction = true}};
};

TEST_F(OnDiskTrieDbSettlement, single_proposal_matches_walk)
{
    TrieDb tdb{db};
    int64_t const baseline = load_state_to_slow(db, tdb);
    for (uint64_t n = 9; n < 29; ++n) {
        commit_sequential(
            tdb,
            account_updates(static_cast<uint32_t>((n * 7) % 180), 20, n),
            Code{},
            BlockHeader{.number = n});
    }
    EXPECT_EQ(slow_excess_over_walk(db), baseline);
}

TEST_F(OnDiskTrieDbSettlement, fork_settles_winner_only)
{
    TrieDb tdb{db};
    int64_t const baseline = load_state_to_slow(db, tdb);
    commit_sequential(
        tdb, account_updates(0, 10, 2), Code{}, BlockHeader{.number = 9});
    tdb.set_block_and_prefix(9);
    commit_simple(
        tdb,
        account_updates(0, 100, 3),
        Code{},
        proposal_id('A', 10),
        BlockHeader{.number = 10});
    tdb.set_block_and_prefix(9);
    commit_simple(
        tdb,
        account_updates(50, 100, 4),
        Code{},
        proposal_id('B', 10),
        BlockHeader{.number = 10});
    tdb.finalize(10, proposal_id('A', 10));
    EXPECT_EQ(
        mpt::test::DbAccessor::aux(db).pending_settlements_unit_testing_only(),
        0u);
    EXPECT_EQ(slow_excess_over_walk(db), baseline);
}

TEST_F(OnDiskTrieDbSettlement, proposal_on_loser_is_dropped)
{
    TrieDb tdb{db};
    int64_t const baseline = load_state_to_slow(db, tdb);
    commit_sequential(
        tdb, account_updates(0, 10, 2), Code{}, BlockHeader{.number = 9});
    for (char const fork : {'A', 'B'}) {
        tdb.set_block_and_prefix(9);
        commit_simple(
            tdb,
            account_updates(fork == 'A' ? 0 : 50, 100, 3),
            Code{},
            proposal_id(fork, 10),
            BlockHeader{.number = 10});
    }
    for (char const fork : {'A', 'B'}) {
        tdb.set_block_and_prefix(10, proposal_id(fork, 10));
        commit_simple(
            tdb,
            account_updates(fork == 'A' ? 20 : 70, 100, 5),
            Code{},
            proposal_id(fork, 11),
            BlockHeader{.number = 11});
    }
    tdb.finalize(10, proposal_id('A', 10));
    tdb.finalize(11, proposal_id('A', 11));
    EXPECT_EQ(slow_excess_over_walk(db), baseline);
}

// Executing a proposal again from its parent replaces its first trie.
TEST_F(OnDiskTrieDbSettlement, reexecuted_proposal_settles_last_execution)
{
    TrieDb tdb{db};
    int64_t const baseline = load_state_to_slow(db, tdb);
    commit_sequential(
        tdb, account_updates(0, 10, 2), Code{}, BlockHeader{.number = 9});
    for (uint64_t const nonce : {uint64_t{3}, uint64_t{4}}) {
        tdb.set_block_and_prefix(9);
        commit_simple(
            tdb,
            account_updates(0, 100, nonce),
            Code{},
            proposal_id('A', 10),
            BlockHeader{.number = 10});
    }
    tdb.finalize(10, proposal_id('A', 10));
    EXPECT_EQ(slow_excess_over_walk(db), baseline);
}

TEST_F(OnDiskTrieDbSettlement, fork_with_compaction)
{
    TrieDb tdb{db};
    int64_t const baseline = load_state_to_slow(db, tdb);
    commit_sequential(
        tdb, account_updates(0, 10, 2), Code{}, BlockHeader{.number = 9});
    auto &aux = mpt::test::DbAccessor::aux(db);
    uint64_t const copied_before = aux.stats_snapshot().compacted_bytes_in_slow;
    aux.slow_collection_override_unit_testing_only(4);
    tdb.set_block_and_prefix(9);
    commit_simple(
        tdb,
        account_updates(0, 100, 3),
        Code{},
        proposal_id('A', 10),
        BlockHeader{.number = 10});
    tdb.set_block_and_prefix(9);
    commit_simple(
        tdb,
        account_updates(50, 100, 4),
        Code{},
        proposal_id('B', 10),
        BlockHeader{.number = 10});
    tdb.finalize(10, proposal_id('A', 10));
    aux.slow_collection_override_unit_testing_only(std::nullopt);
    EXPECT_GT(aux.stats_snapshot().compacted_bytes_in_slow, copied_before);
    EXPECT_EQ(slow_excess_over_walk(db), baseline);
}

// Receipts, transactions, call frames and withdrawals are replaced whole every
// block. Only their table roots are counted, so a replaced block's data is
// never read to subtract it, and the counters keep a fixed offset from the
// walk.
TEST_F(OnDiskTrieDbSettlement, replaced_block_data_keeps_counters_exact)
{
    TrieDb tdb{db};
    int64_t const baseline = load_state_to_slow(db, tdb);
    commit_with_block_data(tdb, 9);
    commit_with_block_data(tdb, 10);
    auto const offset = excess_over_walk(db);
    for (uint64_t n = 11; n < 40; ++n) {
        commit_with_block_data(tdb, n);
    }
    EXPECT_EQ(excess_over_walk(db), offset);
    EXPECT_EQ(slow_excess_over_walk(db), baseline);
    EXPECT_LT(excess_over_walk(db, true).fast, excess_over_walk(db).fast);
}

TEST(OnDiskTrieDbSpaceStats, read_only_handle_reads_counters)
{
    auto const name =
        std::filesystem::temp_directory_path() /
        (::testing::UnitTest::GetInstance()->current_test_info()->name() +
         std::to_string(rand()));
    {
        mpt::Db db{
            std::make_unique<OnDiskMachine>(),
            mpt::OnDiskDbConfig{
                .compaction = true, .dbname_path = name, .chunk_capacity = 24}};
        TrieDb tdb{db};
        (void)load_state_to_slow(db, tdb);
        for (uint64_t n = 9; n < 13; ++n) {
            commit_sequential(
                tdb,
                account_updates(0, 50, n),
                Code{},
                BlockHeader{.number = n});
        }
        auto const rw = db.get_storage_stats();
        ASSERT_TRUE(rw.live_bytes_known);
        auto const live = mpt::test::DbAccessor::aux(db).live_bytes();
        ASSERT_TRUE(live.has_value());
        EXPECT_EQ(rw.slow_live_bytes, live->slow);

        mpt::AsyncIOContext io_ctx{
            mpt::ReadOnlyOnDiskDbConfig{.dbname_path = name}};
        mpt::Db const ro_db{io_ctx};
        auto const ro = ro_db.get_storage_stats();
        ASSERT_TRUE(ro.live_bytes_known);
        EXPECT_EQ(ro.slow_live_bytes, rw.slow_live_bytes);
        EXPECT_EQ(ro.slow_written_bytes, rw.slow_written_bytes);
        EXPECT_EQ(
            ro.truly_free_bytes,
            ro.free_chunk_bytes + ro.slow_written_bytes - ro.slow_live_bytes);
    }
    std::filesystem::remove(name);
}
