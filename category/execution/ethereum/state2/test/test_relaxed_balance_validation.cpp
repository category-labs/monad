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
#include <category/core/byte_string.hpp>
#include <category/core/int.hpp>
#include <category/core/monad_exception.hpp>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/db/trie_db.hpp>
#include <category/execution/ethereum/db/util.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state2/state_deltas.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/types/incarnation.hpp>
#include <category/mpt/db.hpp>
#include <category/vm/evm/revision.hpp>
#include <category/vm/vm.hpp>

#include <monad/test/traits_test.hpp>

#include <test_resource_data.h>

#include <gtest/gtest.h>

#include <limits>
#include <memory>
#include <optional>
#include <utility>

using namespace monad;
using namespace monad::test;
using namespace monad::literals;

// Relaxed balance validation tests of a transaction whose speculative execution
// reads balances that a preceding transaction then changed.
namespace
{
    constexpr auto addr_a = 0x5353535353535353535353535353535353535353_address;
    constexpr auto addr_b = 0xbebebebebebebebebebebebebebebebebebebebe_address;
    constexpr auto addr_c =
        0xcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd_address; // absent

    constexpr uint256_t MAX = std::numeric_limits<uint256_t>::max();

    struct RelaxedBalanceValidationFixture
    {
        mpt::Db db{std::make_unique<InMemoryMachine>()};
        TrieDb tdb{db};
        vm::VM vm;
        BlockState bs{tdb, vm};

        void init(uint256_t const &balance_a, uint256_t const &balance_b = 0)
        {
            commit_sequential(
                tdb,
                StateDeltas(
                    {{addr_a,
                      StateDelta{
                          .account =
                              {std::nullopt, Account{.balance = balance_a}}}},
                     {addr_b,
                      StateDelta{
                          .account =
                              {std::nullopt, Account{.balance = balance_b}}}}}),
                Code{},
                BlockHeader{});
        }

        // For checking the merged state.
        State check_state()
        {
            return State{bs, Incarnation{1, Incarnation::LAST_TX}};
        }
    };

    struct RelaxedBalanceValidationTest
        : public RelaxedBalanceValidationFixture
        , public ::testing::Test
    {
    };

    template <typename T>
    struct RelaxedBalanceValidationRevisionTest
        : public RelaxedBalanceValidationFixture
        , public TraitsTest<T>
    {
    };
}

DEFINE_TRAITS_FIXTURE(RelaxedBalanceValidationRevisionTest);

TEST_F(RelaxedBalanceValidationTest, credit_merges_after_prev_debit)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.add_to_balance(addr_a, 5);
    prev.subtract_from_balance(addr_a, 10);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 95);
}

TEST_F(RelaxedBalanceValidationTest, debit_within_bound_merges)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 30); // requires actual >= 30
    prev.subtract_from_balance(addr_a, 50);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 20);
}

TEST_F(RelaxedBalanceValidationTest, debit_below_bound_merge_fails)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 30); // requires actual >= 30
    prev.subtract_from_balance(addr_a, 80);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, not_relaxed_merge_fails)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/false};
    tx.add_to_balance(addr_a, 5);
    prev.subtract_from_balance(addr_a, 10);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, exact_read_merge_fails_on_decrease)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_EQ(tx.get_balance(addr_a), 100); // requires actual == 100
    tx.add_to_balance(addr_a, 5);
    prev.subtract_from_balance(addr_a, 1);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, exact_read_merges_without_change)
{
    init(100, 20);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_EQ(tx.get_balance(addr_a), 100); // requires actual == 100
    tx.add_to_balance(addr_a, 5);
    prev.subtract_from_balance(addr_b, 1);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 105);
}

TEST_F(RelaxedBalanceValidationTest, failed_check_upper_bound_merges)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_FALSE(tx.check_min_balance(addr_a, 150)); // requires actual <= 149
    prev.add_to_balance(addr_a, 49);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 149);
}

TEST_F(RelaxedBalanceValidationTest, failed_check_upper_bound_merge_fails)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_FALSE(tx.check_min_balance(addr_a, 150)); // requires actual <= 149
    prev.add_to_balance(addr_a, 50);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, failed_check_after_passed_check_merges)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_TRUE(tx.check_min_balance(addr_a, 60)); // requires actual >= 60
    EXPECT_FALSE(tx.check_min_balance(addr_a, 120)); // requires actual <= 119
    prev.subtract_from_balance(addr_a, 40);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 60);
}

TEST_F(
    RelaxedBalanceValidationTest, failed_check_after_passed_check_merge_fails)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_TRUE(tx.check_min_balance(addr_a, 60)); // requires actual >= 60
    EXPECT_FALSE(tx.check_min_balance(addr_a, 120)); // requires actual <= 119
    prev.subtract_from_balance(addr_a, 41);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, passed_check_after_failed_check_merges)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_FALSE(tx.check_min_balance(addr_a, 120)); // requires actual <= 119
    EXPECT_TRUE(tx.check_min_balance(addr_a, 60)); // requires actual >= 60
    prev.add_to_balance(addr_a, 19);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 119);
}

TEST_F(
    RelaxedBalanceValidationTest, passed_check_after_failed_check_merge_fails)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_FALSE(tx.check_min_balance(addr_a, 120)); // requires actual <= 119
    EXPECT_TRUE(tx.check_min_balance(addr_a, 60)); // requires actual >= 60
    prev.add_to_balance(addr_a, 20);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, original_check_merge_fails)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_TRUE(
        tx.check_min_original_balance(addr_a, 50)); // requires actual >= 50
    prev.subtract_from_balance(addr_a, 60);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, original_check_merges)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_TRUE(
        tx.check_min_original_balance(addr_a, 50)); // requires actual >= 50
    prev.subtract_from_balance(addr_a, 50);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 50);
}

TEST_F(RelaxedBalanceValidationTest, emptiness_observed_not_dead_merges)
{
    init(5);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 2); // requires actual >= 2
    EXPECT_FALSE(tx.account_is_dead(addr_a)); // requires actual >= 3
    prev.subtract_from_balance(addr_a, 2);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 1);
}

TEST_F(RelaxedBalanceValidationTest, emptiness_observed_not_dead_merge_fails)
{
    init(5);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 2); // requires actual >= 2
    EXPECT_FALSE(tx.account_is_dead(addr_a)); // requires actual >= 3
    prev.subtract_from_balance(addr_a, 3);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, emptiness_observed_dead_requires_exact)
{
    init(2);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 2); // requires actual >= 2
    EXPECT_TRUE(tx.account_is_dead(addr_a)); // requires actual <= 2
    prev.add_to_balance(addr_a, 1);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, overflow_bound_merges)
{
    init(MAX - 10);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.add_to_balance(addr_a, 5); // requires actual <= MAX - 5
    prev.add_to_balance(addr_a, 5);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), MAX);
}

TEST_F(RelaxedBalanceValidationTest, overflow_bound_merge_fails)
{
    init(MAX - 10);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.add_to_balance(addr_a, 5); // requires actual <= MAX - 5
    prev.add_to_balance(addr_a, 6);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, overflowed_credit_bound_merges)
{
    init(MAX - 10);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_THROW(
        tx.add_to_balance(addr_a, 20),
        MonadException); // requires actual >= MAX - 19
    prev.subtract_from_balance(addr_a, 9);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), MAX - 19);
}

TEST_F(RelaxedBalanceValidationTest, overflowed_credit_bound_merge_fails)
{
    init(MAX - 10);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_THROW(
        tx.add_to_balance(addr_a, 20),
        MonadException); // requires actual >= MAX - 19
    prev.subtract_from_balance(addr_a, 10);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, underflowed_debit_bound_merges)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_THROW(
        tx.subtract_from_balance(addr_a, 120),
        MonadException); // requires actual <= 119
    prev.add_to_balance(addr_a, 19);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 119);
}

TEST_F(RelaxedBalanceValidationTest, underflowed_debit_bound_merge_fails)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_THROW(
        tx.subtract_from_balance(addr_a, 120),
        MonadException); // requires actual <= 119
    prev.add_to_balance(addr_a, 20);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, nonce_change_merge_fails)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.add_to_balance(addr_a, 5);
    prev.set_nonce(addr_a, 1);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, recent_balance_adjusted_on_merge)
{
    init(100, 20);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 40); // requires actual >= 40
    tx.add_to_balance(addr_b, 40);
    prev.add_to_balance(addr_a, 1000);
    prev.subtract_from_balance(addr_b, 3);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 1060);
    EXPECT_EQ(check_state().get_balance(addr_b), 57);
}

TEST_F(RelaxedBalanceValidationTest, fixes_compose)
{
    init(100);
    State prev1{bs, Incarnation{1, 1}};
    State prev2{bs, Incarnation{1, 2}};
    State tx{bs, Incarnation{1, 3}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 30); // requires actual >= 30
    prev1.subtract_from_balance(addr_a, 20);
    ASSERT_TRUE(bs.can_merge(prev1));
    bs.merge(prev1);
    ASSERT_TRUE(bs.can_merge(tx)); // fixed: original 80
    prev2.subtract_from_balance(addr_a, 30);
    ASSERT_TRUE(bs.can_merge(prev2));
    bs.merge(prev2);
    ASSERT_TRUE(bs.can_merge(tx)); // fixed: original 50
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 20);
}

TEST_F(RelaxedBalanceValidationTest, fixes_compose_until_bound)
{
    init(100);
    State prev1{bs, Incarnation{1, 1}};
    State prev2{bs, Incarnation{1, 2}};
    State tx{bs, Incarnation{1, 3}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 30); // requires actual >= 30
    prev1.subtract_from_balance(addr_a, 20);
    ASSERT_TRUE(bs.can_merge(prev1));
    bs.merge(prev1);
    ASSERT_TRUE(bs.can_merge(tx)); // fixed: original 80
    prev2.subtract_from_balance(addr_a, 51);
    ASSERT_TRUE(bs.can_merge(prev2));
    bs.merge(prev2);
    EXPECT_FALSE(bs.can_merge(tx)); // actual 29
}

TEST_F(RelaxedBalanceValidationTest, check_after_fix_merges)
{
    init(100);
    State prev1{bs, Incarnation{1, 1}};
    State prev2{bs, Incarnation{1, 2}};
    State tx{bs, Incarnation{1, 3}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 30); // requires actual >= 30
    prev1.subtract_from_balance(addr_a, 20);
    ASSERT_TRUE(bs.can_merge(prev1));
    bs.merge(prev1);
    ASSERT_TRUE(bs.can_merge(tx)); // fixed: original 80
    EXPECT_TRUE(tx.check_min_balance(addr_a, 40)); // requires actual >= 70
    prev2.subtract_from_balance(addr_a, 10);
    ASSERT_TRUE(bs.can_merge(prev2));
    bs.merge(prev2);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 40);
}

TEST_F(RelaxedBalanceValidationTest, check_after_fix_merge_fails)
{
    init(100);
    State prev1{bs, Incarnation{1, 1}};
    State prev2{bs, Incarnation{1, 2}};
    State tx{bs, Incarnation{1, 3}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 30); // requires actual >= 30
    prev1.subtract_from_balance(addr_a, 20);
    ASSERT_TRUE(bs.can_merge(prev1));
    bs.merge(prev1);
    ASSERT_TRUE(bs.can_merge(tx)); // fixed: original 80
    EXPECT_TRUE(tx.check_min_balance(addr_a, 40)); // requires actual >= 70
    prev2.subtract_from_balance(addr_a, 11);
    ASSERT_TRUE(bs.can_merge(prev2));
    bs.merge(prev2);
    EXPECT_FALSE(bs.can_merge(tx)); // actual 69
}

TEST_F(RelaxedBalanceValidationTest, check_after_credit_merges)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.add_to_balance(addr_a, 50); // current 150
    EXPECT_TRUE(tx.check_min_balance(addr_a, 120)); // requires actual >= 70
    prev.subtract_from_balance(addr_a, 30);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 120);
}

TEST_F(RelaxedBalanceValidationTest, check_after_credit_merge_fails)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.add_to_balance(addr_a, 50); // current 150
    EXPECT_TRUE(tx.check_min_balance(addr_a, 120)); // requires actual >= 70
    prev.subtract_from_balance(addr_a, 31);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, failed_check_after_debit_merges)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 30); // current 70, requires actual >= 30
    EXPECT_FALSE(tx.check_min_balance(addr_a, 100)); // requires actual <= 129
    prev.add_to_balance(addr_a, 29);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 99);
}

TEST_F(RelaxedBalanceValidationTest, failed_check_after_debit_merge_fails)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 30); // current 70, requires actual >= 30
    EXPECT_FALSE(tx.check_min_balance(addr_a, 100)); // requires actual <= 129
    prev.add_to_balance(addr_a, 30);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(
    RelaxedBalanceValidationTest,
    exact_read_after_bound_merge_fails_on_decrease)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 30); // requires actual >= 30
    EXPECT_EQ(tx.get_balance(addr_a), 70); // requires actual == 100
    prev.subtract_from_balance(addr_a, 1);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, original_read_merge_fails_on_decrease)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_EQ(tx.get_original_balance(addr_a), 100); // requires actual == 100
    prev.subtract_from_balance(addr_a, 1);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, original_read_merges_without_change)
{
    init(100, 20);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_EQ(tx.get_original_balance(addr_a), 100); // requires actual == 100
    tx.subtract_from_balance(addr_a, 30);
    prev.subtract_from_balance(addr_b, 1);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 70);
}

TEST_F(RelaxedBalanceValidationTest, absent_credited_merge_fails_on_creation)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.add_to_balance(addr_c, 5);
    prev.add_to_balance(addr_c, 1);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, absent_checked_merge_fails_on_creation)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_FALSE(tx.check_min_balance(addr_c, 10));
    prev.add_to_balance(addr_c, 1);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, absent_untouched_merges)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_FALSE(tx.check_min_balance(addr_c, 10));
    tx.add_to_balance(addr_a, 5);
    prev.subtract_from_balance(addr_a, 10);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 95);
    EXPECT_FALSE(check_state().account_exists(addr_c));
}

TEST_F(RelaxedBalanceValidationTest, passed_check_on_absent_original)
{
    init(100);
    State tx{bs, Incarnation{1, 1}, /*relaxed_validation=*/true};
    tx.add_to_balance(addr_c, 10);
    EXPECT_TRUE(tx.check_min_balance(addr_c, 5)); // no balance bound required
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_c), 10);
}

TEST_F(RelaxedBalanceValidationTest, deleted_by_prev_merge_fails)
{
    init(1);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_TRUE(tx.check_min_balance(addr_a, 1)); // requires actual >= 1
    prev.subtract_from_balance(addr_a, prev.get_balance(addr_a));
    prev.destruct_touched_dead();
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(check_state().account_exists(addr_a));
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, accepted_frame_bound_merges)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.push();
    tx.subtract_from_balance(addr_a, 30); // requires actual >= 30
    tx.pop_accept();
    prev.subtract_from_balance(addr_a, 50);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 20);
}

TEST_F(RelaxedBalanceValidationTest, open_frame_merge_fails)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.push();
    tx.subtract_from_balance(addr_a, 30); // requires actual >= 30
    prev.subtract_from_balance(addr_a, 50);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, rejected_frame_restores_balance_merges)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.push();
    tx.subtract_from_balance(addr_a, 30); // requires actual >= 30
    tx.pop_reject();
    prev.subtract_from_balance(addr_a, 50);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 50);
}

TEST_F(RelaxedBalanceValidationTest, rejected_frame_keeps_bound)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.push();
    tx.subtract_from_balance(addr_a, 30); // requires actual >= 30
    tx.pop_reject();
    prev.subtract_from_balance(addr_a, 80);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, rejected_frame_outer_change_merges)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.add_to_balance(addr_a, 5);
    tx.push();
    tx.subtract_from_balance(addr_a, 50); // requires actual >= 45
    tx.pop_reject();
    prev.subtract_from_balance(addr_a, 55);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 50);
}

TEST_F(RelaxedBalanceValidationTest, rejected_frame_outer_change_merge_fails)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.add_to_balance(addr_a, 5);
    tx.push();
    tx.subtract_from_balance(addr_a, 50); // requires actual >= 45
    tx.pop_reject();
    prev.subtract_from_balance(addr_a, 56);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(
    RelaxedBalanceValidationTest, touched_dead_destructed_merges_without_change)
{
    init(2, 20);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 2); // requires actual >= 2
    tx.destruct_touched_dead(); // dead: requires actual <= 2
    prev.subtract_from_balance(addr_b, 1);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_FALSE(check_state().account_exists(addr_a));
}

TEST_F(RelaxedBalanceValidationTest, touched_live_bound_merges)
{
    init(5);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 2); // current 3, requires actual >= 2
    tx.destruct_touched_dead(); // live: requires actual >= 3
    prev.subtract_from_balance(addr_a, 2);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 1);
}

TEST_F(RelaxedBalanceValidationTest, touched_live_bound_merge_fails)
{
    init(5);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 2); // current 3, requires actual >= 2
    tx.destruct_touched_dead(); // live: requires actual >= 3
    prev.subtract_from_balance(addr_a, 3);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, exact_read_merge_fails_on_increase)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_EQ(tx.get_balance(addr_a), 100); // requires actual == 100
    tx.add_to_balance(addr_a, 5);
    prev.add_to_balance(addr_a, 1);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(
    RelaxedBalanceValidationTest,
    debit_after_exact_read_merge_fails_on_decrease)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_EQ(tx.get_balance(addr_a), 100); // requires actual == 100
    tx.subtract_from_balance(addr_a, 30);
    prev.subtract_from_balance(addr_a, 1);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(
    RelaxedBalanceValidationTest,
    exact_read_after_bounds_merge_fails_on_increase)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 30); // requires actual >= 30
    EXPECT_FALSE(tx.check_min_balance(addr_a, 120)); // requires actual <= 149
    EXPECT_EQ(tx.get_balance(addr_a), 70); // requires actual == 100
    prev.add_to_balance(addr_a, 1);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, original_read_merge_fails_on_increase)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_EQ(tx.get_original_balance(addr_a), 100); // requires actual == 100
    prev.add_to_balance(addr_a, 1);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(
    RelaxedBalanceValidationTest,
    original_read_after_debit_merge_fails_on_decrease)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 30); // requires actual >= 30
    EXPECT_EQ(tx.get_original_balance(addr_a), 100); // requires actual == 100
    prev.subtract_from_balance(addr_a, 1);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, original_check_after_credit_merges)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.add_to_balance(addr_a, 50);
    EXPECT_TRUE(
        tx.check_min_original_balance(addr_a, 80)); // requires actual >= 80
    prev.subtract_from_balance(addr_a, 20);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 130);
}

TEST_F(RelaxedBalanceValidationTest, original_check_after_credit_merge_fails)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.add_to_balance(addr_a, 50);
    EXPECT_TRUE(
        tx.check_min_original_balance(addr_a, 80)); // requires actual >= 80
    prev.subtract_from_balance(addr_a, 21);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, failed_original_check_after_debit_merges)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 30); // requires actual >= 30
    EXPECT_FALSE(
        tx.check_min_original_balance(addr_a, 120)); // requires actual <= 119
    prev.add_to_balance(addr_a, 19);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 89);
}

TEST_F(
    RelaxedBalanceValidationTest, failed_original_check_after_debit_merge_fails)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 30); // requires actual >= 30
    EXPECT_FALSE(
        tx.check_min_original_balance(addr_a, 120)); // requires actual <= 119
    prev.add_to_balance(addr_a, 20);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, weaker_check_keeps_lower_bound)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_TRUE(tx.check_min_balance(addr_a, 80)); // requires actual >= 80
    EXPECT_TRUE(tx.check_min_balance(addr_a, 50)); // requires actual >= 50
    prev.subtract_from_balance(addr_a, 40);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, weaker_failed_check_keeps_upper_bound)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_FALSE(tx.check_min_balance(addr_a, 120)); // requires actual <= 119
    EXPECT_FALSE(tx.check_min_balance(addr_a, 150)); // requires actual <= 149
    prev.add_to_balance(addr_a, 30);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, fixes_compose_upward)
{
    init(100);
    State prev1{bs, Incarnation{1, 1}};
    State prev2{bs, Incarnation{1, 2}};
    State tx{bs, Incarnation{1, 3}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 30); // requires actual >= 30
    EXPECT_FALSE(tx.check_min_balance(addr_a, 100)); // requires actual <= 129
    prev1.add_to_balance(addr_a, 10);
    ASSERT_TRUE(bs.can_merge(prev1));
    bs.merge(prev1);
    ASSERT_TRUE(bs.can_merge(tx)); // fixed: original 110
    prev2.add_to_balance(addr_a, 19);
    ASSERT_TRUE(bs.can_merge(prev2));
    bs.merge(prev2);
    ASSERT_TRUE(bs.can_merge(tx)); // fixed: original 129
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 99);
}

TEST_F(RelaxedBalanceValidationTest, fixes_compose_upward_until_bound)
{
    init(100);
    State prev1{bs, Incarnation{1, 1}};
    State prev2{bs, Incarnation{1, 2}};
    State tx{bs, Incarnation{1, 3}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 30); // requires actual >= 30
    EXPECT_FALSE(tx.check_min_balance(addr_a, 100)); // requires actual <= 129
    prev1.add_to_balance(addr_a, 10);
    ASSERT_TRUE(bs.can_merge(prev1));
    bs.merge(prev1);
    ASSERT_TRUE(bs.can_merge(tx)); // fixed: original 110
    prev2.add_to_balance(addr_a, 20);
    ASSERT_TRUE(bs.can_merge(prev2));
    bs.merge(prev2);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, check_within_credit_records_no_bound)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.add_to_balance(addr_a, 50);
    EXPECT_TRUE(tx.check_min_balance(addr_a, 40)); // no balance bound
    prev.subtract_from_balance(addr_a, 99);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 51);
}

TEST_F(RelaxedBalanceValidationTest, credit_below_original_records_no_bound)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.subtract_from_balance(addr_a, 30); // requires actual >= 30
    tx.add_to_balance(addr_a, 5); // no balance bound
    prev.add_to_balance(addr_a, 1000);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 1075);
}

TEST_F(RelaxedBalanceValidationTest, failed_check_at_max_merges)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_FALSE(
        tx.check_min_balance(addr_a, MAX)); // requires actual <= MAX - 1
    prev.add_to_balance(addr_a, MAX - 101);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), MAX - 1);
}

TEST_F(RelaxedBalanceValidationTest, failed_check_at_max_merge_fails)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_FALSE(
        tx.check_min_balance(addr_a, MAX)); // requires actual <= MAX - 1
    prev.add_to_balance(addr_a, MAX - 100);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, rejected_frame_upper_bound_merges)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.push();
    tx.add_to_balance(addr_a, 50);
    EXPECT_FALSE(tx.check_min_balance(addr_a, 200)); // requires actual <= 149
    tx.pop_reject();
    prev.add_to_balance(addr_a, 49);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 149);
}

TEST_F(RelaxedBalanceValidationTest, rejected_frame_keeps_upper_bound)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.push();
    tx.add_to_balance(addr_a, 50);
    EXPECT_FALSE(tx.check_min_balance(addr_a, 200)); // requires actual <= 149
    tx.pop_reject();
    prev.add_to_balance(addr_a, 50);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(
    RelaxedBalanceValidationTest,
    exact_read_in_rejected_frame_merge_fails_on_change)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.push();
    EXPECT_EQ(tx.get_balance(addr_a), 100); // requires actual == 100
    tx.pop_reject();
    prev.subtract_from_balance(addr_a, 1);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, nested_frames_inner_rejected_merges)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.push();
    tx.add_to_balance(addr_a, 5);
    tx.push();
    tx.subtract_from_balance(addr_a, 80); // requires actual >= 75
    tx.pop_reject();
    tx.pop_accept();
    prev.subtract_from_balance(addr_a, 25);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 80);
}

TEST_F(RelaxedBalanceValidationTest, nested_frames_inner_rejected_merge_fails)
{
    init(100);
    State prev{bs, Incarnation{1, 1}};
    State tx{bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    tx.push();
    tx.add_to_balance(addr_a, 5);
    tx.push();
    tx.subtract_from_balance(addr_a, 80); // requires actual >= 75
    tx.pop_reject();
    tx.pop_accept();
    prev.subtract_from_balance(addr_a, 26);
    ASSERT_TRUE(bs.can_merge(prev));
    bs.merge(prev);
    EXPECT_FALSE(bs.can_merge(tx));
}

TEST_F(RelaxedBalanceValidationTest, not_dead_by_nonce_merges)
{
    init(100);
    State prev1{bs, Incarnation{1, 1}};
    State prev2{bs, Incarnation{1, 2}};
    State tx{bs, Incarnation{1, 3}, /*relaxed_validation=*/true};
    prev1.set_nonce(addr_a, 1);
    ASSERT_TRUE(bs.can_merge(prev1));
    bs.merge(prev1);
    EXPECT_FALSE(tx.account_is_dead(addr_a)); // live by nonce: no balance bound
    prev2.subtract_from_balance(addr_a, 100);
    ASSERT_TRUE(bs.can_merge(prev2));
    bs.merge(prev2);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 0);
    EXPECT_TRUE(check_state().account_exists(addr_a));
}

TEST_F(RelaxedBalanceValidationTest, not_dead_by_code_merges)
{
    init(100);
    State prev1{bs, Incarnation{1, 1}};
    State prev2{bs, Incarnation{1, 2}};
    State tx{bs, Incarnation{1, 3}, /*relaxed_validation=*/true};
    prev1.set_code(addr_a, byte_string{0x00});
    ASSERT_TRUE(bs.can_merge(prev1));
    bs.merge(prev1);
    EXPECT_FALSE(tx.account_is_dead(addr_a)); // live by code: no balance bound
    prev2.subtract_from_balance(addr_a, 100);
    ASSERT_TRUE(bs.can_merge(prev2));
    bs.merge(prev2);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 0);
    EXPECT_TRUE(check_state().account_exists(addr_a));
}

TEST_F(RelaxedBalanceValidationTest, touched_account_with_nonce_kept)
{
    init(100);
    State prev1{bs, Incarnation{1, 1}};
    State prev2{bs, Incarnation{1, 2}};
    State tx{bs, Incarnation{1, 3}, /*relaxed_validation=*/true};
    prev1.set_nonce(addr_a, 1);
    ASSERT_TRUE(bs.can_merge(prev1));
    bs.merge(prev1);
    tx.subtract_from_balance(addr_a, 50); // requires actual >= 50
    tx.destruct_touched_dead(); // live by nonce: no balance bound
    prev2.subtract_from_balance(addr_a, 50);
    ASSERT_TRUE(bs.can_merge(prev2));
    bs.merge(prev2);
    ASSERT_TRUE(bs.can_merge(tx));
    bs.merge(tx);
    EXPECT_EQ(check_state().get_balance(addr_a), 0);
    EXPECT_TRUE(check_state().account_exists(addr_a));
}

TYPED_TEST(
    RelaxedBalanceValidationRevisionTest,
    selfdestruct_merge_fails_on_destructed_decrease)
{
    using Trait = typename TestFixture::Trait;
    this->init(100, 20);
    State prev{this->bs, Incarnation{1, 1}};
    State tx{this->bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_EQ(
        tx.selfdestruct<Trait>(addr_a, addr_b),
        std::make_pair(true, uint256_t{100})); // requires actual == 100
    tx.destruct_suicides<Trait>();
    prev.subtract_from_balance(addr_a, 1);
    ASSERT_TRUE(this->bs.can_merge(prev));
    this->bs.merge(prev);
    EXPECT_FALSE(this->bs.can_merge(tx));
}

TYPED_TEST(
    RelaxedBalanceValidationRevisionTest,
    selfdestruct_merge_fails_on_destructed_increase)
{
    using Trait = typename TestFixture::Trait;
    this->init(100, 20);
    State prev{this->bs, Incarnation{1, 1}};
    State tx{this->bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    EXPECT_EQ(
        tx.selfdestruct<Trait>(addr_a, addr_b),
        std::make_pair(true, uint256_t{100})); // requires actual == 100
    tx.destruct_suicides<Trait>();
    prev.add_to_balance(addr_a, 1);
    ASSERT_TRUE(this->bs.can_merge(prev));
    this->bs.merge(prev);
    EXPECT_FALSE(this->bs.can_merge(tx));
}

TYPED_TEST(
    RelaxedBalanceValidationRevisionTest,
    selfdestruct_merges_on_beneficiary_change)
{
    using Trait = typename TestFixture::Trait;
    this->init(100, 20);
    State prev{this->bs, Incarnation{1, 1}};
    State tx{this->bs, Incarnation{1, 2}, /*relaxed_validation=*/true};
    // addr_a: requires actual == 100; addr_b: requires actual <= MAX - 100
    EXPECT_EQ(
        tx.selfdestruct<Trait>(addr_a, addr_b),
        std::make_pair(true, uint256_t{100}));
    tx.destruct_suicides<Trait>();
    prev.subtract_from_balance(addr_b, 3);
    ASSERT_TRUE(this->bs.can_merge(prev));
    this->bs.merge(prev);
    ASSERT_TRUE(this->bs.can_merge(tx));
    this->bs.merge(tx);
    EXPECT_EQ(this->check_state().get_balance(addr_a), 0);
    EXPECT_EQ(
        this->check_state().account_exists(addr_a),
        Trait::evm_rev() >= EvmRevision::Cancun);
    EXPECT_EQ(this->check_state().get_balance(addr_b), 117);
}
