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

#include <category/core/address.hpp>
#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/fiber/priority_pool.hpp>
#include <category/core/int.hpp>
#include <category/core/keccak.hpp>
#include <category/execution/ethereum/block_hash_buffer.hpp>
#include <category/execution/ethereum/chain/chain.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/db/trie_db.hpp>
#include <category/execution/ethereum/db/util.hpp>
#include <category/execution/ethereum/execute_block.hpp>
#include <category/execution/ethereum/execute_block_header.hpp>
#include <category/execution/ethereum/metrics/block_metrics.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/state_host.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/transaction_gas.hpp>
#include <category/execution/ethereum/tx_context.hpp>
#include <category/execution/ethereum/types/incarnation.hpp>
#include <category/execution/monad/chain/monad_chain.hpp>
#include <category/execution/monad/chain/monad_mainnet.hpp>
#include <category/execution/monad/db/commit_block.hpp>
#include <category/execution/monad/db/storage_page.hpp>
#include <category/execution/monad/page_cache/page_cache.hpp>
#include <category/vm/evm/access_status.hpp>
#include <category/vm/evm/call_status.hpp>
#include <category/vm/evm/message.hpp>
#include <category/vm/evm/monad/revision.h>
#include <category/vm/evm/opcodes.hpp>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/evm/tx_context.hpp>
#include <category/vm/vm.hpp>

#include <test/vm/utils/test_message.hpp>

#include <ankerl/unordered_dense.h>

#include <gtest/gtest.h>

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <map>
#include <memory>
#include <numeric>
#include <optional>
#include <random>
#include <ranges>
#include <utility>
#include <variant>
#include <vector>

using namespace monad;
using namespace monad::page_cache;
using enum monad::vm::compiler::EvmOpCode;

namespace
{
    using traits = MonadTraits<MONAD_NEXT>;
    static_assert(traits::page_cache_active());

    constexpr uint64_t BASE_FEE = 100'000'000'000;
    constexpr Address ALICE{0xa11ce};
    constexpr Address TARGET{0xc0ffee};

    // The seed of block `number`: 96 bytes, as a round signature.
    byte_string seed_of(uint64_t const number)
    {
        byte_string seed(96, 0x5e);
        store_be(seed.data() + 88, number);
        return seed;
    }

    // Key of slot `offset` of page `page`.
    bytes32_t storage_key(uint64_t const page, uint8_t const offset)
    {
        return compute_slot_key(bytes32_t{page}, offset);
    }

    bytes32_t hash_of_page(uint64_t const page)
    {
        return page_hash(TARGET, slot_key(page));
    }

    uint32_t epoch_of_page(bytes32_t const &page, uint64_t const number)
    {
        return epoch_of(group_of(set_of(page)), number);
    }

    // The first block of epoch `epoch` of the page's group, for epoch >= 2.
    uint64_t epoch_start(bytes32_t const &page, uint32_t const epoch)
    {
        return (epoch - 1) * EPOCH_LENGTH -
               group_offset(group_of(set_of(page)));
    }

    // The first block from `number` on whose first draw of the page is a
    // candidate.
    uint64_t candidate_block(bytes32_t const &page, uint64_t number)
    {
        while (ticket(seed_of(number), page, 1) >= ADMISSION_BOUND) {
            ++number;
        }
        return number;
    }

    // The draws of block `number`, one per element of `pages`, with the first
    // tickets that its transactions draw.
    std::vector<Draw>
    draws_of(uint64_t const number, std::vector<bytes32_t> const &pages)
    {
        std::vector<Draw> draws;
        draws.reserve(pages.size());
        for (bytes32_t const &page : pages) {
            draws.push_back(Draw{
                .page_hash = page,
                .first_ticket = ticket(seed_of(number), page, 1)});
        }
        return draws;
    }

    bool same_slots(Tables const &a, Tables const &b)
    {
        for (uint64_t index = 0; index < TABLE_SLOTS; ++index) {
            if (a.slot(index) != b.slot(index)) {
                return false;
            }
        }
        return true;
    }

    // `count` pages of TARGET whose hashes map to the same set.
    std::vector<uint64_t> colliding_pages(size_t const count)
    {
        ankerl::unordered_dense::map<uint64_t, std::vector<uint64_t>> by_set;
        for (uint64_t page = 0;; ++page) {
            auto &pages = by_set[set_of(hash_of_page(page))];
            pages.push_back(page);
            if (pages.size() == count) {
                return pages;
            }
        }
    }

    // What the tables have to hold, stated without slots or order: of the
    // candidates of a set in an epoch, the WAYS with the lowest tickets.
    struct Model
    {
        // (epoch, set) -> the lowest candidate ticket of each page
        std::map<std::pair<uint32_t, uint64_t>, std::map<bytes32_t, uint32_t>>
            sets;

        void draw(
            uint64_t const number, bytes32_t const &page, uint32_t const ticket)
        {
            if (ticket >= ADMISSION_BOUND) {
                return;
            }
            auto const [it, first] =
                sets[{epoch_of_page(page, number), set_of(page)}].try_emplace(
                    page, ticket);
            if (!first) {
                it->second = std::min(it->second, ticket);
            }
        }

        // The ticket of the page in the table of `epoch`, if it holds it.
        std::optional<uint32_t>
        ticket(uint32_t const epoch, bytes32_t const &page) const
        {
            auto const set = sets.find({epoch, set_of(page)});
            if (set == sets.end()) {
                return std::nullopt;
            }
            auto const own = set->second.find(page);
            if (own == set->second.end()) {
                return std::nullopt;
            }
            auto const lower =
                std::ranges::count_if(set->second, [&](auto const &other) {
                    return other.second < own->second;
                });
            if (static_cast<uint64_t>(lower) >= WAYS) {
                return std::nullopt;
            }
            return own->second;
        }

        bool cached(uint64_t const number, bytes32_t const &page) const
        {
            uint32_t const epoch = epoch_of_page(page, number);
            return ticket(epoch - 1, page).has_value() ||
                   ticket(epoch, page).has_value();
        }
    };

    struct PageCacheTest : public ::testing::Test
    {
        vm::VM vm;
        mpt::Db db{std::make_unique<MonadInMemoryMachine>()};
        TrieDb tdb{db};
        BlockHashBufferFinalized const block_hash_buffer;
        Transaction const empty_tx{};
        ankerl::unordered_dense::segmented_set<Address> const
            grandparent_senders_and_authorities{};
        ankerl::unordered_dense::segmented_set<Address> const
            parent_senders_and_authorities{};
        ankerl::unordered_dense::segmented_set<Address> const
            senders_and_authorities{};
        std::vector<Address> const senders{{}};
        std::vector<std::vector<std::optional<Address>>> const authorities{{}};
        ChainContext<traits> const chain_ctx{
            grandparent_senders_and_authorities,
            parent_senders_and_authorities,
            senders_and_authorities,
            senders,
            authorities};
        NoopCallTracer call_tracer;
        trace::StateTracer noop_state_tracer = std::monostate{};
        Model model;
        // the in-memory tables and the last committed block, as in the
        // runloop
        Tables tables;
        bytes32_t head{};

        static vm::TxContext tx_context(uint64_t const number)
        {
            vm::TxContext context = EMPTY_TX_CONTEXT;
            context.block_number = static_cast<int64_t>(number);
            context.block_base_fee =
                store_be_as<bytes32_t>(uint256_t{BASE_FEE});
            return context;
        }

        // Gives block `number` the seed and the tables that the runloop
        // gives it.
        void prepare_block(uint64_t const number, BlockState &bs)
        {
            bs.set_page_cache_seed(seed_of(number));
            tables.load(tdb, head);
            bs.set_page_cache_tables(&tables);
        }

        // Starts block `number` the way the runloop and execute_block do.
        void start_block(uint64_t const number, BlockState &bs)
        {
            prepare_block(number, bs);
            BlockHeader const header{
                .number = number, .base_fee_per_gas = BASE_FEE};
            execute_block_header<traits>(bs, header, nullptr);
        }

        void commit(uint64_t const number, BlockState &&bs)
        {
            auto const released = std::move(bs).release();
            BlockHeader const header{
                .number = number, .base_fee_per_gas = BASE_FEE};
            bytes32_t const block_id{number};
            commit_block<traits>(
                tdb, block_id, header, *released.state, released.code);
            tables.advance(block_id, *released.state);
            tdb.finalize(number, block_id);
            tdb.set_block_and_prefix(number);
            head = block_id;
        }

        // Ends block `number` the way execute_block does, and gives the
        // model the same draws.
        void end_block(uint64_t const number, BlockState &bs)
        {
            byte_string const seed = seed_of(number);
            auto draws = bs.take_page_draws();
            std::map<bytes32_t, uint32_t> draws_of_page;
            for (Draw const &draw : draws) {
                EXPECT_EQ(draw.first_ticket, ticket(seed, draw.page_hash, 1));
                model.draw(
                    number,
                    draw.page_hash,
                    ticket(
                        seed, draw.page_hash, ++draws_of_page[draw.page_hash]));
            }
            State state{bs, Incarnation{number, Incarnation::LAST_TX}};
            apply_block_draws(state, number, seed, std::move(draws));
            state.destruct_touched_dead();
            MONAD_ASSERT(bs.can_merge(state));
            bs.merge(state);
        }

        StateHost<traits>
        make_host(State &state, vm::TxContext const &context, uint64_t const i)
        {
            return StateHost<traits>{
                call_tracer,
                noop_state_tracer,
                context,
                block_hash_buffer,
                state,
                empty_tx,
                BASE_FEE,
                i,
                chain_ctx};
        }

        // Runs `body(state, host)` as the only transaction of block
        // `number`, then ends and commits the block.
        template <typename Body>
        void run_block(uint64_t const number, Body const &body)
        {
            BlockState bs{tdb, vm};
            start_block(number, bs);
            {
                State state{bs, Incarnation{number, 1}};
                vm::TxContext const context = tx_context(number);
                auto host = make_host(state, context, 0);
                body(state, host);
                MONAD_ASSERT(bs.can_merge(state));
                bs.merge(state);
            }
            end_block(number, bs);
            commit(number, std::move(bs));
        }

        // Runs block `number` with one transaction per element of `pages`,
        // each of which accesses that page of TARGET. Returns the status of
        // each access.
        std::vector<AccessStatus>
        access_block(uint64_t const number, std::vector<uint64_t> const &pages)
        {
            std::vector<AccessStatus> statuses;
            BlockState bs{tdb, vm};
            start_block(number, bs);
            vm::TxContext const context = tx_context(number);
            for (uint64_t i = 0; i < pages.size(); ++i) {
                State state{bs, Incarnation{number, i + 1}};
                auto host = make_host(state, context, i);
                statuses.push_back(
                    host.access_storage(TARGET, storage_key(pages[i], 0)));
                MONAD_ASSERT(bs.can_merge(state));
                bs.merge(state);
            }
            end_block(number, bs);
            commit(number, std::move(bs));
            return statuses;
        }

        // The ticket of the page in the table of `epoch`, read from the
        // committed state.
        std::optional<uint32_t>
        table_ticket(uint32_t const epoch, bytes32_t const &page)
        {
            BlockState bs{tdb, vm};
            State state{bs, Incarnation{0, 0}};
            for (uint64_t way = 0; way < WAYS; ++way) {
                bytes32_t const entry = state.read_storage_unvalidated(
                    CACHE_TABLE_ADDRESS,
                    table_slot_key(epoch, set_of(page), way));
                if (entry_epoch(entry) == epoch && entry_has_tag(entry, page)) {
                    return entry_ticket(entry);
                }
            }
            return std::nullopt;
        }

        bool cached_at(uint64_t const number, bytes32_t const &page)
        {
            BlockState bs{tdb, vm};
            State state{bs, Incarnation{number, 1}};
            return is_cached(state, number, page);
        }

        void SetUp() override
        {
            run_block(1, [](State &state, StateHost<traits> &) {
                state.add_to_balance(ALICE, uint256_t{1} << 100);
            });
        }
    };
}

TEST(PageCache, table_address)
{
    char const name[] = "MONAD_PAGE_CACHE_TABLE";
    auto const hash = keccak256(byte_string_view{
        reinterpret_cast<uint8_t const *>(name), sizeof(name) - 1});
    Address expected{};
    std::memcpy(expected.bytes, hash.bytes + 12, sizeof(expected.bytes));
    EXPECT_EQ(CACHE_TABLE_ADDRESS, expected);
}

TEST(PageCache, layout)
{
    // keccak256(address || page_index), with the address in 20 bytes and the
    // page index in 32
    bytes32_t const page = hash_of_page(5);
    EXPECT_EQ(
        page,
        0xf71bcbbd34101a4c49403455e50f7a37337aff8c6c33fe61ff50e888d909d0f5_bytes32);
    EXPECT_EQ(page, page_hash(TARGET, compute_page_key(storage_key(5, 77))));

    // the set is the low 16 bits, the group the top 6 bits of the set
    EXPECT_EQ(set_of(page), 0xd0f5u);
    EXPECT_EQ(group_of(set_of(page)), 52u);

    // an entry is the tag in 24 bytes, the ticket in 4 and the epoch in 4
    bytes32_t const entry = make_entry(page, 0x0a0b0c0d, 0x01020304);
    EXPECT_EQ(
        entry,
        0xf71bcbbd34101a4c49403455e50f7a37337aff8c6c33fe610a0b0c0d01020304_bytes32);
    EXPECT_EQ(entry_ticket(entry), 0x0a0b0c0du);
    EXPECT_EQ(entry_epoch(entry), 0x01020304u);
    EXPECT_TRUE(entry_has_tag(entry, page));

    // a page is told apart by any of its tag bytes, and by nothing else
    bytes32_t other = page;
    other.bytes[23] ^= 1;
    EXPECT_FALSE(entry_has_tag(entry, other));
    other = page;
    other.bytes[24] ^= 1;
    EXPECT_TRUE(entry_has_tag(entry, other));

    // key(t, s, w) = (2s + t) * WAYS + w, with t the epoch's parity
    EXPECT_EQ(table_slot_key(2, 0, 0), slot_key(0));
    EXPECT_EQ(table_slot_key(3, 0, 1), slot_key(3));
    EXPECT_EQ(table_slot_key(4, 5, 1), slot_key(21));
    EXPECT_EQ(table_slot_key(5, 5, 0), slot_key(22));
    EXPECT_EQ(table_slot_key(1, SETS - 1, 1), slot_key(4 * SETS - 1));
    // both tables of a set lie in one storage page
    EXPECT_EQ(
        compute_page_key(table_slot_key(2, 77, 0)),
        compute_page_key(table_slot_key(3, 77, 1)));
}

TEST(PageCache, epochs)
{
    // group 0 changes epoch at multiples of EPOCH_LENGTH, from epoch 1
    EXPECT_EQ(epoch_of(0, 0), 1u);
    EXPECT_EQ(epoch_of(0, EPOCH_LENGTH - 1), 1u);
    EXPECT_EQ(epoch_of(0, EPOCH_LENGTH), 2u);
    EXPECT_EQ(epoch_of(0, 5 * EPOCH_LENGTH), 6u);

    // group g runs floor(g * EPOCH_LENGTH / GROUPS) blocks ahead
    EXPECT_EQ(group_offset(1), 187u);
    EXPECT_EQ(group_offset(63), 11'812u);
    EXPECT_EQ(epoch_of(1, EPOCH_LENGTH - 188), 1u);
    EXPECT_EQ(epoch_of(1, EPOCH_LENGTH - 187), 2u);
    EXPECT_EQ(epoch_of(63, 187), 1u);
    EXPECT_EQ(epoch_of(63, 188), 2u);

    // the group is the top 6 bits of the set
    EXPECT_EQ(group_of(0x03ff), 0u);
    EXPECT_EQ(group_of(0x0400), 1u);
    EXPECT_EQ(group_of(0xffff), 63u);
}

TEST(PageCache, tickets)
{
    bytes32_t const page = hash_of_page(5);
    byte_string const seed = seed_of(12'000);
    // the first 4 bytes of keccak256(seed || page_hash || j), j in 4 bytes
    EXPECT_EQ(ticket(seed, page, 1), 0x2439d888u);
    EXPECT_EQ(ticket(seed, page, 2), 0x4eb7d60du);
    EXPECT_NE(ticket(seed_of(12'001), page, 1), ticket(seed, page, 1));
    EXPECT_NE(ticket(seed, hash_of_page(6), 1), ticket(seed, page, 1));

    // a quarter of the tickets are candidates
    uint64_t candidates = 0;
    for (uint32_t j = 1; j <= 4000; ++j) {
        candidates += ticket(seed, page, j) < ADMISSION_BOUND;
    }
    EXPECT_GT(candidates, 900u);
    EXPECT_LT(candidates, 1100u);
}

// A page drawn in epoch e of its group is cached from the next block to the
// end of epoch e + 1. Within a block, prices are those of its start.
TEST_F(PageCacheTest, cached_in_its_epoch_and_the_next)
{
    bytes32_t const page = hash_of_page(5);
    uint64_t const number = candidate_block(page, epoch_start(page, 2));
    ASSERT_EQ(epoch_of_page(page, number), 2u);

    EXPECT_FALSE(cached_at(number, page));
    EXPECT_EQ(
        access_block(number, {5, 5}),
        (std::vector{AccessStatus::Cold, AccessStatus::Cold}));
    EXPECT_EQ(
        table_ticket(2, page),
        std::min(
            ticket(seed_of(number), page, 1),
            ticket(seed_of(number), page, 2)));

    // the table account holds nothing but the table
    {
        BlockState bs{tdb, vm};
        State state{bs, Incarnation{number + 1, 1}};
        EXPECT_EQ(state.get_nonce(CACHE_TABLE_ADDRESS), 1u);
        EXPECT_EQ(state.get_balance(CACHE_TABLE_ADDRESS), 0u);
        EXPECT_EQ(state.get_code_hash(CACHE_TABLE_ADDRESS), NULL_HASH);
    }

    EXPECT_TRUE(cached_at(number + 1, page));
    EXPECT_TRUE(cached_at(epoch_start(page, 3) - 1, page));
    EXPECT_TRUE(cached_at(epoch_start(page, 3), page));
    EXPECT_TRUE(cached_at(epoch_start(page, 4) - 1, page));
    // the entry is still in table 0, with an epoch that no longer counts
    EXPECT_FALSE(cached_at(epoch_start(page, 4), page));
    EXPECT_TRUE(table_ticket(2, page).has_value());
}

// A transaction draws a page once, however often it accesses it, and the
// page keeps the lowest ticket of its draws in the block.
TEST_F(PageCacheTest, a_page_draws_once_per_transaction)
{
    bytes32_t const page = hash_of_page(5);
    uint64_t const number = epoch_start(page, 2);
    BlockState bs{tdb, vm};
    start_block(number, bs);
    vm::TxContext const context = tx_context(number);
    for (uint64_t i = 0; i < 3; ++i) {
        State state{bs, Incarnation{number, i + 1}};
        auto host = make_host(state, context, i);
        host.access_storage(TARGET, storage_key(5, 0));
        host.access_storage(TARGET, storage_key(5, 1));
        host.access_storage(TARGET, storage_key(6, 0));
        EXPECT_EQ(state.page_draws().size(), 2u);
        MONAD_ASSERT(bs.can_merge(state));
        bs.merge(state);
    }
    EXPECT_EQ(bs.page_draws().size(), 6u);
    end_block(number, bs);
    commit(number, std::move(bs));

    uint32_t lowest = ticket(seed_of(number), page, 1);
    for (uint32_t j = 2; j <= 3; ++j) {
        lowest = std::min(lowest, ticket(seed_of(number), page, j));
    }
    EXPECT_EQ(table_ticket(2, page).has_value(), lowest < ADMISSION_BOUND);
    EXPECT_EQ(table_ticket(2, page), model.ticket(2, page));
    if (lowest < ADMISSION_BOUND) {
        EXPECT_EQ(table_ticket(2, page), lowest);
    }
}

// The account of the tables gets nonce 1 once, and keeps a balance sent to
// it before.
TEST_F(PageCacheTest, create_table_account)
{
    mpt::Db empty_db{std::make_unique<MonadInMemoryMachine>()};
    TrieDb empty{empty_db};
    BlockState bs{empty, vm};
    State state{bs, Incarnation{1, 0}};
    state.add_to_balance(CACHE_TABLE_ADDRESS, 7);
    create_table_account(state);
    EXPECT_EQ(state.get_nonce(CACHE_TABLE_ADDRESS), 1u);
    EXPECT_EQ(state.get_balance(CACHE_TABLE_ADDRESS), 7u);

    bytes32_t const key = table_slot_key(1, 0, 0);
    bytes32_t const entry = make_entry(hash_of_page(5), 1, 1);
    state.set_storage(CACHE_TABLE_ADDRESS, key, entry);
    create_table_account(state);
    EXPECT_EQ(state.get_nonce(CACHE_TABLE_ADDRESS), 1u);
    EXPECT_EQ(state.get_storage(CACHE_TABLE_ADDRESS, key), entry);
}

// The in-memory tables load from storage unless they are at the block, as
// when a block runs on another fork than the last one.
TEST_F(PageCacheTest, tables_load_unless_at_the_block)
{
    bytes32_t const page = hash_of_page(5);
    uint64_t const number = candidate_block(page, 3);
    uint64_t const before = number - 1;
    run_block(before, [](State &, StateHost<traits> &) {});
    Tables other;
    other.load(tdb, head);
    access_block(number, {5});
    ASSERT_EQ(head, bytes32_t{number});

    Tables loaded;
    loaded.load(tdb, head);
    EXPECT_TRUE(same_slots(tables, loaded));
    // at the block, the tables do not read storage
    other.load(tdb, bytes32_t{before});
    EXPECT_FALSE(same_slots(other, loaded));
    other.load(tdb, head);
    EXPECT_TRUE(same_slots(other, loaded));
}

// A block state with the tables reads the storage of the table account
// from them, as the original value of a slot that the end of the block
// writes, and not from the db.
TEST_F(PageCacheTest, block_state_reads_the_table_account_from_the_tables)
{
    bytes32_t const page = hash_of_page(5);
    uint64_t const number = candidate_block(page, 3);
    run_block(number - 1, [](State &, StateHost<traits> &) {});
    Tables before;
    before.load(tdb, head);
    access_block(number, {5});
    uint32_t const epoch = epoch_of_page(page, number);
    uint64_t const index = table_slot(epoch, set_of(page), 0);
    bytes32_t const entry = tables.slot(index);
    ASSERT_TRUE(entry_has_tag(entry, page));
    ASSERT_EQ(before.slot(index), bytes32_t{});

    auto const read = [&](Tables const *const with) {
        BlockState bs{tdb, vm};
        bs.set_page_cache_tables(with);
        State state{bs, Incarnation{number + 1, Incarnation::LAST_TX}};
        MONAD_ASSERT(state.account_exists(CACHE_TABLE_ADDRESS));
        return state.get_storage(CACHE_TABLE_ADDRESS, slot_key(index));
    };
    EXPECT_EQ(read(nullptr), entry);
    EXPECT_EQ(read(&tables), entry);
    EXPECT_EQ(read(&before), bytes32_t{});
}

// Pages whose lowest ticket is not below ADMISSION_BOUND do not touch the
// table account.
TEST_F(PageCacheTest, only_candidates_touch_the_table)
{
    std::vector<bytes32_t> pages;
    for (uint64_t page = 0; pages.size() < 20; ++page) {
        if (ticket(seed_of(5), hash_of_page(page), 1) >= ADMISSION_BOUND) {
            pages.push_back(hash_of_page(page));
        }
    }
    BlockState bs{tdb, vm};
    State state{bs, Incarnation{5, Incarnation::LAST_TX}};
    apply_block_draws(state, 5, seed_of(5), {});
    apply_block_draws(state, 5, seed_of(5), draws_of(5, pages));
    EXPECT_FALSE(state.original().contains(CACHE_TABLE_ADDRESS));
    EXPECT_FALSE(state.current().contains(CACHE_TABLE_ADDRESS));
}

// The update rules of a set, on entries written into the table directly.
TEST_F(PageCacheTest, update_rules)
{
    bytes32_t const page = hash_of_page(5);
    uint64_t const number = candidate_block(page, epoch_start(page, 4));
    uint32_t const epoch = epoch_of_page(page, number);
    ASSERT_EQ(epoch, 4u);
    uint32_t const t = ticket(seed_of(number), page, 1);
    ASSERT_GE(t, 2u);
    uint64_t const set = set_of(page);

    // two other pages of the set
    bytes32_t a = page;
    a.bytes[0] ^= 1;
    bytes32_t b = page;
    b.bytes[1] ^= 1;
    bytes32_t const empty{};

    // Applies the page's draw to a set whose ways hold `before`, and returns
    // what they hold after.
    auto const apply = [&](std::vector<bytes32_t> const &before) {
        BlockState bs{tdb, vm};
        State state{bs, Incarnation{number, Incarnation::LAST_TX}};
        for (uint64_t way = 0; way < WAYS; ++way) {
            state.set_storage(
                CACHE_TABLE_ADDRESS,
                table_slot_key(epoch, set, way),
                before[way]);
        }
        apply_block_draws(
            state, number, seed_of(number), draws_of(number, {page}));
        std::vector<bytes32_t> after;
        after.reserve(WAYS);
        for (uint64_t way = 0; way < WAYS; ++way) {
            after.push_back(state.get_storage(
                CACHE_TABLE_ADDRESS, table_slot_key(epoch, set, way)));
        }
        return after;
    };
    auto const entry = [](bytes32_t const &hash,
                          uint32_t const stored,
                          uint32_t const written = 4) {
        return make_entry(hash, stored, written);
    };
    bytes32_t const own = entry(page, t);

    // 1. the page's own way keeps the lower ticket, even with an empty way
    EXPECT_EQ(
        apply({entry(a, 9), entry(page, t + 1)}),
        (std::vector{entry(a, 9), own}));
    EXPECT_EQ(
        apply({empty, entry(page, t - 1)}),
        (std::vector{empty, entry(page, t - 1)}));
    EXPECT_EQ(
        apply({entry(page, t), entry(a, t + 9)}),
        (std::vector{entry(page, t), entry(a, t + 9)}));

    // 2. the first empty way: never written, or written in another epoch,
    // even by the page itself
    EXPECT_EQ(apply({empty, empty}), (std::vector{own, empty}));
    EXPECT_EQ(apply({entry(a, 0), empty}), (std::vector{entry(a, 0), own}));
    EXPECT_EQ(
        apply({entry(a, 0, 2), entry(b, 0)}), (std::vector{own, entry(b, 0)}));
    EXPECT_EQ(
        apply({entry(page, 0, 2), entry(b, 0)}),
        (std::vector{own, entry(b, 0)}));

    // 3. the way with the highest ticket, the first among equals, if the
    // page's ticket is lower
    EXPECT_EQ(
        apply({entry(a, t + 5), entry(b, t + 9)}),
        (std::vector{entry(a, t + 5), own}));
    EXPECT_EQ(
        apply({entry(a, t + 9), entry(b, t + 9)}),
        (std::vector{own, entry(b, t + 9)}));
    EXPECT_EQ(
        apply({entry(a, t), entry(b, t)}),
        (std::vector{entry(a, t), entry(b, t)}));
    EXPECT_EQ(
        apply({entry(a, t - 1), entry(b, t - 2)}),
        (std::vector{entry(a, t - 1), entry(b, t - 2)}));
}

// Candidates are applied in ascending order of page hash, so the way that a
// page takes does not depend on the order of the draws.
TEST_F(PageCacheTest, candidates_are_applied_in_ascending_order_of_hash)
{
    auto const pages = colliding_pages(2);
    bytes32_t low = hash_of_page(pages[0]);
    bytes32_t high = hash_of_page(pages[1]);
    if (high < low) {
        std::swap(low, high);
    }
    uint64_t number = epoch_start(low, 2);
    while (ticket(seed_of(number), low, 1) >= ADMISSION_BOUND ||
           ticket(seed_of(number), high, 1) >= ADMISSION_BOUND) {
        ++number;
    }
    uint32_t const epoch = epoch_of_page(low, number);

    auto const ways_after = [&](std::vector<bytes32_t> const &pages) {
        BlockState bs{tdb, vm};
        State state{bs, Incarnation{number, Incarnation::LAST_TX}};
        apply_block_draws(
            state, number, seed_of(number), draws_of(number, pages));
        std::vector<bytes32_t> ways;
        ways.reserve(WAYS);
        for (uint64_t way = 0; way < WAYS; ++way) {
            ways.push_back(state.get_storage(
                CACHE_TABLE_ADDRESS, table_slot_key(epoch, set_of(low), way)));
        }
        return ways;
    };
    std::vector<bytes32_t> const expected{
        make_entry(low, ticket(seed_of(number), low, 1), epoch),
        make_entry(high, ticket(seed_of(number), high, 1), epoch)};
    EXPECT_EQ(ways_after({low, high}), expected);
    EXPECT_EQ(ways_after({high, low}), expected);
}

// The ways of a set do not depend on the order in which the blocks of an
// epoch are applied, but for which way holds which page.
TEST_F(PageCacheTest, table_does_not_depend_on_the_order_of_blocks)
{
    constexpr size_t PAGES = 6;
    constexpr uint64_t BLOCKS = 60;
    std::vector<bytes32_t> pages;
    for (uint64_t const page : colliding_pages(PAGES)) {
        pages.push_back(hash_of_page(page));
    }
    uint64_t const set = set_of(pages[0]);
    uint64_t const first = epoch_start(pages[0], 2);
    // two draws per block, of one page or of two
    auto const draws_of_block = [&](uint64_t const i) {
        return std::vector{pages[i % PAGES], pages[(i / PAGES + i) % PAGES]};
    };

    auto const ways_after = [&](std::vector<uint64_t> const &order) {
        BlockState bs{tdb, vm};
        State state{bs, Incarnation{first, 1}};
        for (uint64_t const i : order) {
            apply_block_draws(
                state,
                first + i,
                seed_of(first + i),
                draws_of(first + i, draws_of_block(i)));
        }
        std::vector<bytes32_t> ways;
        ways.reserve(WAYS);
        for (uint64_t way = 0; way < WAYS; ++way) {
            ways.push_back(state.get_storage(
                CACHE_TABLE_ADDRESS, table_slot_key(2, set, way)));
        }
        std::ranges::sort(ways);
        return ways;
    };

    std::vector<uint64_t> order(BLOCKS);
    std::iota(order.begin(), order.end(), uint64_t{0});
    auto const forward = ways_after(order);
    for (bytes32_t const &way : forward) {
        EXPECT_EQ(entry_epoch(way), 2u);
    }
    std::ranges::reverse(order);
    EXPECT_EQ(ways_after(order), forward);
    std::mt19937_64 rng{11};
    for (unsigned i = 0; i < 20; ++i) {
        std::ranges::shuffle(order, rng);
        EXPECT_EQ(ways_after(order), forward);
    }
}

// Pricing and the tables match the model over random draws, in sets of two
// groups and across the epoch boundaries of both.
TEST_F(PageCacheTest, random_draws_match_model)
{
    // up to 6 pages in each of 2 sets of group 0 and 2 sets of group 63
    std::vector<uint64_t> pool;
    {
        std::map<uint64_t, std::vector<uint64_t>> by_set;
        uint64_t sets_of_group[GROUPS] = {};
        for (uint64_t page = 0; pool.size() < 24; ++page) {
            uint64_t const set = set_of(hash_of_page(page));
            uint64_t const group = group_of(set);
            if (group != 0 && group != GROUPS - 1) {
                continue;
            }
            auto &pages = by_set[set];
            if (pages.empty() && sets_of_group[group] == 2) {
                continue;
            }
            if (pages.empty()) {
                ++sets_of_group[group];
            }
            if (pages.size() < 6) {
                pages.push_back(page);
                pool.push_back(page);
            }
        }
    }
    std::vector<double> weights;
    weights.reserve(pool.size());
    for (size_t i = 0; i < pool.size(); ++i) {
        weights.push_back(1.0 / static_cast<double>(1 + i * i));
    }
    std::mt19937_64 rng{7};
    std::discrete_distribution<size_t> pick{weights.begin(), weights.end()};
    std::uniform_int_distribution<size_t> block_size{0, 40};

    // group 63 changes epoch at blocks 188 and 12,188, group 0 at 12,000
    std::pair<uint64_t, uint64_t> const runs[] = {{120, 300}, {11'940, 12'260}};
    for (auto const &[first, last] : runs) {
        for (uint64_t number = first; number < last; ++number) {
            for (uint64_t const page : pool) {
                ASSERT_EQ(
                    cached_at(number, hash_of_page(page)),
                    model.cached(number, hash_of_page(page)))
                    << "block " << number << " page " << page;
            }
            // a page picked twice is drawn by two transactions
            std::vector<uint64_t> pages(block_size(rng));
            std::vector<AccessStatus> expected;
            expected.reserve(pages.size());
            for (uint64_t &page : pages) {
                page = pool[pick(rng)];
                expected.push_back(
                    model.cached(number, hash_of_page(page))
                        ? AccessStatus::Cached
                        : AccessStatus::Cold);
            }
            ASSERT_EQ(access_block(number, pages), expected)
                << "block " << number;
        }
    }
    // the in-memory tables are those that storage holds
    Tables loaded;
    loaded.load(tdb, head);
    EXPECT_TRUE(same_slots(loaded, tables));
    for (uint32_t const epoch : {1u, 2u, 3u}) {
        size_t held = 0;
        for (uint64_t const page : pool) {
            auto const ticket = table_ticket(epoch, hash_of_page(page));
            if (epoch == 1 &&
                group_of(set_of(hash_of_page(page))) == GROUPS - 1) {
                // overwritten by epoch 3
                continue;
            }
            EXPECT_EQ(ticket, model.ticket(epoch, hash_of_page(page)));
            held += ticket.has_value();
        }
        EXPECT_GT(held, 0u);
    }
}

// A transaction draws the pages it still has accessed when it ends: an
// access that a revert undid draws nothing, nor does a page that the access
// list warmed.
TEST_F(PageCacheTest, draws_are_the_pages_still_accessed_when_the_tx_ends)
{
    run_block(2, [](State &state, StateHost<traits> &host) {
        auto const drawn = [&state] {
            auto pages = std::ranges::to<std::vector>(
                state.page_draws() | std::views::transform(&Draw::page_hash));
            std::ranges::sort(pages);
            return pages;
        };
        auto const sorted = [](std::vector<bytes32_t> pages) {
            std::ranges::sort(pages);
            return pages;
        };

        EXPECT_EQ(
            host.access_storage(TARGET, storage_key(5, 3)), AccessStatus::Cold);
        EXPECT_EQ(drawn(), sorted({hash_of_page(5)}));

        // another slot of the page is warm
        EXPECT_EQ(
            host.access_storage(TARGET, storage_key(5, 4)), AccessStatus::Warm);
        EXPECT_EQ(drawn().size(), 1u);

        // a reverted frame forgets that it accessed a page, which is then not
        // drawn
        state.push();
        EXPECT_EQ(
            host.access_storage(TARGET, storage_key(6, 0)), AccessStatus::Cold);
        EXPECT_EQ(drawn().size(), 2u);
        state.pop_reject();
        EXPECT_EQ(drawn(), sorted({hash_of_page(5)}));

        // accessed again, the page is cold again and drawn
        EXPECT_EQ(
            host.access_storage(TARGET, storage_key(6, 1)), AccessStatus::Cold);
        EXPECT_EQ(drawn(), sorted({hash_of_page(5), hash_of_page(6)}));

        // the access of a frame that returns stays
        state.push();
        EXPECT_EQ(
            host.access_storage(TARGET, storage_key(8, 0)), AccessStatus::Cold);
        state.pop_accept();
        EXPECT_EQ(drawn().size(), 3u);

        // a page warmed by the transaction's access list is not drawn
        state.access_storage<traits>(TARGET, storage_key(7, 0));
        EXPECT_EQ(
            host.access_storage(TARGET, storage_key(7, 0)), AccessStatus::Warm);
        EXPECT_EQ(drawn().size(), 3u);

        // the same page of another account is another page, also when the
        // account is first seen in a frame that reverts
        state.push();
        EXPECT_EQ(
            host.access_storage(ALICE, storage_key(9, 0)), AccessStatus::Cold);
        state.pop_reject();
        EXPECT_EQ(
            host.access_storage(ALICE, storage_key(5, 3)), AccessStatus::Cold);
        EXPECT_EQ(drawn().size(), 4u);
        EXPECT_FALSE(
            std::ranges::contains(drawn(), page_hash(ALICE, slot_key(9))));
    });
}

// Revisions without the page cache neither price nor draw.
TEST_F(PageCacheTest, inactive_revision_does_not_draw)
{
    using before = MonadTraits<MONAD_TEN>;
    static_assert(!before::page_cache_active());
    static_assert(!EvmTraits<EvmRevision::Osaka>::page_cache_active());
    bytes32_t const page = hash_of_page(5);
    uint64_t const number = candidate_block(page, 2);
    access_block(number, {5});
    ASSERT_TRUE(cached_at(number + 1, page));

    BlockState bs{tdb, vm};
    State state{bs, Incarnation{number + 1, 1}};
    vm::TxContext const context = tx_context(number + 1);
    ChainContext<before> const ctx{
        grandparent_senders_and_authorities,
        parent_senders_and_authorities,
        senders_and_authorities,
        senders,
        authorities};
    StateHost<before> host{
        call_tracer,
        noop_state_tracer,
        context,
        block_hash_buffer,
        state,
        empty_tx,
        BASE_FEE,
        0,
        ctx};
    EXPECT_EQ(
        host.access_storage(TARGET, storage_key(5, 0)), AccessStatus::Cold);
    EXPECT_TRUE(state.page_draws().empty());
}

// A transaction that looks a page up can be merged after the table was
// updated in the same block state: the lookup is not part of its read set.
TEST_F(PageCacheTest, lookups_do_not_conflict_with_table_updates)
{
    bytes32_t const page = hash_of_page(5);
    uint64_t const number = candidate_block(page, 2);
    access_block(number, {5});

    // without the in-memory tables, a lookup reads storage
    BlockState bs{tdb, vm};
    bs.set_page_cache_seed(seed_of(number + 1));
    vm::TxContext const context = tx_context(number + 1);
    State reader{bs, Incarnation{number + 1, 2}};
    auto reader_host = make_host(reader, context, 1);
    EXPECT_EQ(
        reader_host.access_storage(TARGET, storage_key(5, 3)),
        AccessStatus::Cached);
    EXPECT_FALSE(reader.original().contains(CACHE_TABLE_ADDRESS));

    // a table update that writes
    {
        std::vector<bytes32_t> pages;
        pages.reserve(64);
        for (uint64_t i = 0; i < 64; ++i) {
            pages.push_back(hash_of_page(100 + i));
        }
        auto draws = draws_of(number + 1, pages);
        ASSERT_TRUE(std::ranges::any_of(draws, [](Draw const &draw) {
            return draw.first_ticket < ADMISSION_BOUND;
        }));
        State state{bs, Incarnation{number + 1, 1}};
        apply_block_draws(
            state, number + 1, seed_of(number + 1), std::move(draws));
        ASSERT_TRUE(bs.can_merge(state));
        bs.merge(state);
    }

    EXPECT_TRUE(bs.can_merge(reader));
    bs.merge(reader);
    // a cached access draws too
    EXPECT_EQ(bs.page_draws(), draws_of(number + 1, {page}));
}

// SLOAD and SSTORE charge cached_storage_cost() in place of
// cold_storage_cost() on the first access to a cached page.
TEST_F(PageCacheTest, storage_access_gas)
{
    // slot 3 of page 5 is key 0x0283
    ASSERT_EQ(storage_key(5, 3), slot_key(0x0283));
    byte_string const sload_code{PUSH2, 0x02, 0x83, SLOAD, POP, STOP};
    byte_string const sstore_code{PUSH1, 0x01, PUSH2, 0x02, 0x83, SSTORE, STOP};

    // two contracts per code; only the first of each is cached
    constexpr Address READERS[2] = {Address{0x5104d1}, Address{0x5104d2}};
    constexpr Address WRITERS[2] = {Address{0x55704e1}, Address{0x55704e2}};

    auto const gas_used = [](StateHost<traits> &host, Address const &to) {
        vm::test::TestMessage msg;
        msg->kind = vm::CallKind::Call;
        msg->depth = 1;
        msg->gas = 1'000'000;
        msg->recipient = to;
        msg->sender = ALICE;
        msg->code_address = to;
        auto const result = host.call(*msg);
        MONAD_ASSERT(result.status_code == CallStatus::Success);
        return msg->gas - result.gas_left;
    };

    run_block(2, [&](State &state, StateHost<traits> &host) {
        for (Address const &reader : READERS) {
            state.create_contract(reader);
            state.set_code(reader, sload_code);
        }
        for (Address const &writer : WRITERS) {
            state.create_contract(writer);
            state.set_code(writer, sstore_code);
            // Both writers store their value once here, so that their later
            // stores cost the same but for the access.
            gas_used(host, writer);
        }
    });

    int64_t const cold = traits::cold_storage_cost();
    int64_t const cached = traits::cached_storage_cost();
    EXPECT_EQ(cold, 8000);
    EXPECT_EQ(cached, 1000);

    bytes32_t const read_page = page_hash(READERS[0], slot_key(5));
    bytes32_t const written_page = page_hash(WRITERS[0], slot_key(5));
    uint64_t number = 3;
    for (; !cached_at(number, read_page) || !cached_at(number, written_page);
         ++number) {
        ASSERT_LT(number, 100u);
        run_block(number, [&](State &, StateHost<traits> &host) {
            gas_used(host, READERS[0]);
            gas_used(host, WRITERS[0]);
        });
    }

    run_block(number, [&](State &state, StateHost<traits> &host) {
        // PUSH2, SLOAD, POP
        EXPECT_EQ(gas_used(host, READERS[0]), 3 + 100 + cached + 2);
        EXPECT_EQ(gas_used(host, READERS[1]), 3 + 100 + cold + 2);

        int64_t const cached_store = gas_used(host, WRITERS[0]);
        int64_t const cold_store = gas_used(host, WRITERS[1]);
        EXPECT_EQ(cold_store - cached_store, cold - cached);

        // cached or not, every page draws
        EXPECT_EQ(state.page_draws().size(), 4u);
    });
}

// Blocks run by execute_block build the table from the draws of their
// transactions, and charge the cached price from the next block. Monad
// charges a transaction its gas limit, so the price shows in whether a
// transaction fits in its limit. A transaction that runs out of gas does not
// draw.
TEST_F(PageCacheTest, execute_block_builds_and_uses_the_table)
{
    constexpr Address READER{0x5104d1};
    byte_string const sload_code{PUSH2, 0x02, 0x83, SLOAD, POP, STOP};
    bytes32_t const page = page_hash(READER, slot_key(5));

    run_block(2, [&](State &state, StateHost<traits> &) {
        state.create_contract(READER);
        state.set_code(READER, sload_code);
    });

    fiber::PriorityPool pool{2, 8};
    uint64_t nonce = 0;

    // Executes a block with one call from ALICE to READER per gas limit and
    // commits it. Returns whether each call succeeded.
    auto const execute = [&](uint64_t const number,
                             std::vector<uint64_t> const &gas_limits) {
        size_t const count = gas_limits.size();
        Block block;
        block.header.number = number;
        block.header.gas_limit = 30'000'000;
        block.header.base_fee_per_gas = BASE_FEE;
        block.header.block_access_list_hash = bytes32_t{};
        block.header.slot_number = 0;
        for (uint64_t const gas_limit : gas_limits) {
            // senders are passed in, so the signature only has to be
            // well-formed
            block.transactions.push_back(Transaction{
                .sc = {.signature = {.r = 1, .s = 1}},
                .nonce = nonce++,
                .max_fee_per_gas = BASE_FEE,
                .gas_limit = gas_limit,
                .to = READER});
        }
        std::vector<Address> const block_senders(count, ALICE);
        std::vector<std::vector<std::optional<Address>>> const
            block_authorities(count);
        ankerl::unordered_dense::segmented_set<Address> const
            block_senders_and_authorities{ALICE};
        ChainContext<traits> const block_ctx{
            grandparent_senders_and_authorities,
            parent_senders_and_authorities,
            block_senders_and_authorities,
            block_senders,
            block_authorities};
        std::vector<std::unique_ptr<CallTracerBase>> call_tracers;
        std::vector<std::unique_ptr<trace::StateTracer>> state_tracers;
        for (size_t i = 0; i < count; ++i) {
            call_tracers.emplace_back(std::make_unique<NoopCallTracer>());
            state_tracers.emplace_back(
                std::make_unique<trace::StateTracer>(std::monostate{}));
        }
        trace::StateTracer system_call_state_tracer{std::monostate{}};
        BlockMetrics metrics;

        BlockState bs{tdb, vm};
        prepare_block(number, bs);
        auto const receipts = execute_block<traits>(
            MonadMainnet{},
            block,
            block_senders,
            block_authorities,
            bs,
            block_hash_buffer,
            pool.fiber_group(),
            metrics,
            call_tracers,
            state_tracers,
            system_call_state_tracer,
            block_ctx,
            /*exec_recorder=*/nullptr);
        MONAD_ASSERT_PRINTF(
            receipts.has_value(), "%s", receipts.error().message().c_str());
        MONAD_ASSERT(receipts.value().size() == count);
        std::vector<bool> succeeded;
        for (auto const &receipt : receipts.value()) {
            succeeded.push_back(receipt.status == 1);
        }
        // the block's end took its draws, which a block state that runs
        // several blocks must not apply again
        MONAD_ASSERT(bs.page_draws().empty());
        auto const draws = std::ranges::count(succeeded, true);
        for (uint32_t j = 1; j <= draws; ++j) {
            model.draw(number, page, ticket(seed_of(number), page, j));
        }
        commit(number, std::move(bs));
        return succeeded;
    };

    // PUSH2, SLOAD, POP
    uint64_t const base =
        intrinsic_gas<traits>(Transaction{.to = READER}) + 3 + 100 + 2;
    uint64_t const cold_limit = base + traits::cold_storage_cost();
    uint64_t const cached_limit = base + traits::cached_storage_cost();

    // Transactions that run out of gas do not draw: in a block whose first
    // draw of the page would be a candidate, the page stays out of its empty
    // set.
    uint64_t const number = candidate_block(page, 3);
    uint32_t const epoch = epoch_of_page(page, number);
    auto const failed = execute(number, {cold_limit - 1, cached_limit});
    EXPECT_EQ(failed, (std::vector{false, false}));
    EXPECT_FALSE(table_ticket(epoch, page).has_value());

    // every access is cold, and 62 draws make the page a candidate
    std::vector<uint64_t> limits(64, cold_limit);
    limits[0] = cold_limit - 1;
    limits[1] = cached_limit;
    auto const built = execute(number + 1, limits);
    EXPECT_FALSE(built[0]);
    EXPECT_FALSE(built[1]);
    for (size_t i = 2; i < built.size(); ++i) {
        EXPECT_TRUE(built[i]);
    }
    ASSERT_TRUE(model.ticket(epoch, page).has_value());
    EXPECT_EQ(table_ticket(epoch, page), model.ticket(epoch, page));

    // the page is cached from the next block
    auto const cached = execute(number + 2, {cached_limit, cached_limit - 1});
    EXPECT_TRUE(cached[0]);
    EXPECT_FALSE(cached[1]);
}
