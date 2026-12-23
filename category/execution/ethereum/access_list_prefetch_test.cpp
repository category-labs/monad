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
#include <category/core/bytes.hpp>
#include <category/core/fiber/priority_pool.hpp>
#include <category/execution/ethereum/access_list_prefetch.hpp>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/db/trie_db.hpp>
#include <category/execution/ethereum/db/util.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state2/state_deltas.hpp>
#include <category/mpt/db.hpp>
#include <category/vm/vm.hpp>

#include <test_resource_data.h>

#include <gtest/gtest.h>

#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <vector>

using namespace monad;
using namespace monad::literals;
using namespace monad::test;

namespace
{
    constexpr auto KEY_1 = bytes32_t{uint64_t{1}};
    constexpr auto KEY_2 = bytes32_t{uint64_t{2}};
    constexpr auto KEY_3 = bytes32_t{uint64_t{3}};
    constexpr auto KEY_4 = bytes32_t{uint64_t{4}};
    constexpr auto VALUE_1 = bytes32_t{uint64_t{0x11}};
    constexpr auto VALUE_2 = bytes32_t{uint64_t{0x22}};
    constexpr auto VALUE_4 = bytes32_t{uint64_t{0x44}};
    constexpr auto ABSENT = 0x00000000000000000000000000000000000000dd_address;

    void expect_storage(
        StateDeltas const &state, Address const &address,
        std::vector<std::pair<bytes32_t, bytes32_t>> const &expected)
    {
        StateDeltas::const_accessor it{};
        ASSERT_TRUE(state.find(it, address));
        auto const &storage = it->second.storage;
        EXPECT_EQ(storage.size(), expected.size());
        for (auto const &[key, value] : expected) {
            StorageDeltas::const_accessor slot{};
            ASSERT_TRUE(storage.find(slot, key));
            EXPECT_EQ(slot->second, std::make_pair(value, value));
        }
    }
}

// Splitting a block's access lists into parts read by fibers fills the block
// state as one part does, and reads an entry listed twice once.
TEST(AccessListPrefetch, parts_read_what_one_part_reads)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    TrieDb tdb{db};
    vm::VM vm;
    commit_sequential(
        tdb,
        StateDeltas(
            {{ADDR_A,
              StateDelta{
                  .account = {std::nullopt, Account{.balance = 1, .nonce = 1}},
                  .storage =
                      {{KEY_1, {bytes32_t{}, VALUE_1}},
                       {KEY_2, {bytes32_t{}, VALUE_2}}}}},
             {ADDR_B,
              StateDelta{
                  .account = {std::nullopt, Account{.balance = 2, .nonce = 1}},
                  .storage =
                      {{KEY_1, {bytes32_t{}, VALUE_1}},
                       {KEY_4, {bytes32_t{}, VALUE_4}}}}},
             {ADDR_C,
              StateDelta{
                  .account = {std::nullopt, Account{.balance = 3, .nonce = 1}},
                  .storage = {}}}}),
        Code{},
        BlockHeader{.number = 0});

    std::vector<Transaction> const transactions{
        Transaction{
            .access_list =
                {AccessEntry{.a = ADDR_A, .keys = {KEY_1, KEY_2}},
                 AccessEntry{.a = ADDR_B, .keys = {KEY_1}}}},
        Transaction{
            .access_list =
                {AccessEntry{.a = ADDR_A, .keys = {KEY_2, KEY_3}},
                 AccessEntry{.a = ADDR_C, .keys = {}}}},
        Transaction{
            .access_list = {
                AccessEntry{.a = ADDR_B, .keys = {KEY_1, KEY_4}},
                AccessEntry{.a = ABSENT, .keys = {KEY_1}}}}};

    for (AccessListPrefetchConfig const config :
         {AccessListPrefetchConfig{.max_parts = 1},
          AccessListPrefetchConfig{.max_parts = 4, .min_reads_per_part = 1}}) {
        BlockState block_state{tdb, vm};
        fiber::PriorityPool pool{2, 8};
        auto const counts = prefetch_access_lists(
            transactions, block_state, pool.fiber_group(), config);
        EXPECT_EQ(counts.accounts, 4u);
        EXPECT_EQ(counts.keys, 6u);

        auto const state = std::move(block_state).release().state;
        EXPECT_EQ(state->size(), 4u);
        expect_storage(
            *state,
            ADDR_A,
            {{KEY_1, VALUE_1}, {KEY_2, VALUE_2}, {KEY_3, bytes32_t{}}});
        expect_storage(*state, ADDR_B, {{KEY_1, VALUE_1}, {KEY_4, VALUE_4}});
        expect_storage(*state, ADDR_C, {});
        expect_storage(*state, ABSENT, {});
        StateDeltas::const_accessor it{};
        ASSERT_TRUE(state->find(it, ABSENT));
        EXPECT_FALSE(it->second.account.second.has_value());
    }
}
