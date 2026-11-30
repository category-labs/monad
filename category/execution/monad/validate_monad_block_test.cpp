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

#include <category/core/address.hpp>
#include <category/core/byte_string.hpp>
#include <category/core/result.hpp>
#include <category/execution/ethereum/core/contract/big_endian.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/validate_block.hpp>
#include <category/execution/monad/core/monad_block.hpp>
#include <category/execution/monad/staking/util/constants.hpp>
#include <category/execution/monad/system_sender.hpp>
#include <category/execution/monad/validate_monad_block.hpp>
#include <category/vm/evm/monad/revision.h>
#include <monad/test/traits_test.hpp>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string_view>
#include <vector>

#include <gtest/gtest.h>

using namespace monad;
using staking::selector::DISTRIBUTE;
using staking::selector::ON_EPOCH_CHANGE;
using staking::selector::REWARD;
using staking::selector::SNAPSHOT;

namespace
{
    byte_string syscall_calldata(uint32_t const selector)
    {
        u32_be const be{selector};
        return byte_string{be.bytes, sizeof(be.bytes)};
    }

    std::vector<Address> system_senders(size_t const n)
    {
        return std::vector<Address>(n, SYSTEM_SENDER);
    }

    std::vector<Transaction> system_txns(std::vector<uint32_t> const &selectors)
    {
        std::vector<Transaction> txns(selectors.size());
        for (size_t i = 0; i < selectors.size(); ++i) {
            txns[i].data = syscall_calldata(selectors[i]);
        }
        return txns;
    }

    Transaction distribute_txn()
    {
        return Transaction{.data = syscall_calldata(DISTRIBUTE)};
    }

    // Validates the body as consensus would build it: when MIP-11 is active,
    // the trailing syscallDistribute() txn is appended so that the checks on
    // the rest of the body are exercised.
    template <class Trait>
    Result<void>
    validate_body(std::vector<Address> senders, std::vector<Transaction> txns)
    {
        if constexpr (Trait::mip_11_active()) {
            senders.push_back(SYSTEM_SENDER);
            txns.push_back(distribute_txn());
        }
        return static_validate_monad_body<Trait>(senders, txns);
    }
}

TEST(MonadConsensusHeader, slot_number_matches_block_round)
{
    MonadConsensusBlockHeaderV0 header;
    header.block_round = 10;
    header.execution_inputs.slot_number = 10;
    EXPECT_FALSE(static_validate_consensus_header(header).has_error());

    header.execution_inputs.slot_number = 11;
    auto const res = static_validate_consensus_header(header);
    ASSERT_TRUE(res.has_error());
    EXPECT_EQ(res.error(), MonadBlockError::SlotNumberMismatch);
}

TEST(MonadBlockError, domain_is_distinct_from_block_error)
{
    using BOOST_OUTCOME_SYSTEM_ERROR2_NAMESPACE::
        quick_status_code_from_enum_domain;
    EXPECT_NE(
        quick_status_code_from_enum_domain<MonadBlockError>,
        quick_status_code_from_enum_domain<BlockError>);
}

TYPED_TEST(MonadTraitsTest, system_txn_comes_after_user_txn)
{
    using Trait = typename TestFixture::Trait;

    std::vector<Address> senders{
        0xaaaa_address,
        0xbbbb_address,
        SYSTEM_SENDER,
        0xcccc_address,
    };
    std::vector<Transaction> txns(senders.size());
    auto const res = validate_body<Trait>(senders, txns);
    if constexpr (!Trait::staking_active()) {
        EXPECT_FALSE(res.has_error());
    }
    else {
        ASSERT_TRUE(res.has_error());
        EXPECT_EQ(
            res.error(), MonadBlockError::SystemTransactionNotFirstInBlock);
    }
}

TYPED_TEST(MonadTraitsTest, system_txns_then_user_txns_ok)
{
    std::vector<Address> const senders{
        SYSTEM_SENDER,
        SYSTEM_SENDER,
        0xaaaa_address,
        0xbbbb_address,
    };
    std::vector<Transaction> txns(senders.size());
    txns[0].data = syscall_calldata(SNAPSHOT);
    txns[1].data = syscall_calldata(REWARD);
    auto const res = validate_body<typename TestFixture::Trait>(senders, txns);
    EXPECT_FALSE(res.has_error());
}

TYPED_TEST(MonadTraitsTest, valid_syscall_ordering)
{
    std::vector<std::vector<uint32_t>> const orders{
        {},
        {SNAPSHOT},
        {ON_EPOCH_CHANGE},
        {REWARD},
        {SNAPSHOT, ON_EPOCH_CHANGE},
        {SNAPSHOT, REWARD},
        {ON_EPOCH_CHANGE, REWARD},
        {SNAPSHOT, ON_EPOCH_CHANGE, REWARD},
    };

    for (auto const &order : orders) {
        auto const senders = system_senders(order.size());
        auto const txns = system_txns(order);
        auto const res =
            validate_body<typename TestFixture::Trait>(senders, txns);
        if constexpr (TestFixture::Trait::mip_11_active()) {
            if (!std::ranges::contains(order, REWARD)) {
                ASSERT_TRUE(res.has_error());
                EXPECT_EQ(
                    res.error(), MonadBlockError::MissingRewardTransaction);
                continue;
            }
        }
        EXPECT_FALSE(res.has_error());
    }
}

TYPED_TEST(MonadTraitsTest, invalid_syscall_ordering)
{
    using Trait = typename TestFixture::Trait;

    std::vector<std::vector<uint32_t>> const orders{
        {ON_EPOCH_CHANGE, SNAPSHOT},
        {REWARD, SNAPSHOT},
        {REWARD, ON_EPOCH_CHANGE},
        {SNAPSHOT, REWARD, ON_EPOCH_CHANGE},
        {ON_EPOCH_CHANGE, SNAPSHOT, REWARD},
        {ON_EPOCH_CHANGE, REWARD, SNAPSHOT},
        {REWARD, SNAPSHOT, ON_EPOCH_CHANGE},
        {REWARD, ON_EPOCH_CHANGE, SNAPSHOT},
    };

    for (auto const &order : orders) {
        auto const senders = system_senders(order.size());
        auto const txns = system_txns(order);
        auto const res = validate_body<Trait>(senders, txns);
        if constexpr (!Trait::staking_active()) {
            EXPECT_FALSE(res.has_error());
        }
        else {
            ASSERT_TRUE(res.has_error());
            EXPECT_EQ(
                res.error(), MonadBlockError::SystemTransactionOutOfOrder);
        }
    }
}

TYPED_TEST(MonadTraitsTest, duplicate_syscalls_error)
{
    using Trait = typename TestFixture::Trait;

    std::vector<std::vector<uint32_t>> const orders{
        {SNAPSHOT, SNAPSHOT},
        {ON_EPOCH_CHANGE, ON_EPOCH_CHANGE},
        {REWARD, REWARD},
        {SNAPSHOT, SNAPSHOT, ON_EPOCH_CHANGE},
        {SNAPSHOT, ON_EPOCH_CHANGE, ON_EPOCH_CHANGE},
        {ON_EPOCH_CHANGE, ON_EPOCH_CHANGE, REWARD},
        {SNAPSHOT, REWARD, REWARD},
    };

    for (auto const &order : orders) {
        auto const senders = system_senders(order.size());
        auto const txns = system_txns(order);
        auto const res = validate_body<Trait>(senders, txns);
        if constexpr (!Trait::staking_active()) {
            EXPECT_FALSE(res.has_error());
        }
        else {
            ASSERT_TRUE(res.has_error());
            EXPECT_EQ(res.error(), MonadBlockError::DuplicateSystemTransaction);
        }
    }
}

TYPED_TEST(MonadTraitsTest, unknown_syscall_error)
{
    using Trait = typename TestFixture::Trait;

    std::vector<byte_string> const datas{
        syscall_calldata(0xdeadbeef),
        byte_string{},
        byte_string{0x15, 0x7e, 0xeb},
    };

    for (auto const &data : datas) {
        auto const senders = system_senders(1);
        std::vector<Transaction> txns(1);
        txns[0].data = data;
        auto const res = validate_body<Trait>(senders, txns);
        if constexpr (!Trait::staking_active()) {
            EXPECT_FALSE(res.has_error());
        }
        else {
            ASSERT_TRUE(res.has_error());
            EXPECT_EQ(res.error(), MonadBlockError::UnknownSystemTransaction);
        }
    }
}

TYPED_TEST(MonadTraitsTest, reward_txn_exceeds_maximum)
{
    using Trait = typename TestFixture::Trait;

    std::vector<Address> senders{
        SYSTEM_SENDER,
        0xaaaa_address,
    };
    std::vector<Transaction> txns(senders.size());
    txns[0].data = syscall_calldata(REWARD);
    txns[0].value = 26 * staking::MON;
    auto const res = validate_body<Trait>(senders, txns);
    if constexpr (!Trait::staking_active()) {
        EXPECT_FALSE(res.has_error());
    }
    else {
        ASSERT_TRUE(res.has_error());
        EXPECT_EQ(res.error(), MonadBlockError::InvalidRewardValue);
    }
}

// Fork-independent tests pinned to the latest revision.
using ValidateMonadBlockLatest =
    MonadTraitsTest<::detail::MonadRevisionConstant<MONAD_NEXT>>;

struct RewardCase
{
    uint256_t value;
    bool expect_error;
    std::string_view name;
};

class BlockRewardLatest
    : public ValidateMonadBlockLatest
    , public ::testing::WithParamInterface<RewardCase>
{
};

INSTANTIATE_TEST_SUITE_P(
    MaximumBlockReward, BlockRewardLatest,
    ::testing::Values(
        RewardCase{0, false, "zero"},
        RewardCase{1 * staking::MON, false, "one_mon"},
        RewardCase{25 * staking::MON, false, "at_maximum"},
        RewardCase{25 * staking::MON + 1, true, "one_wei_over"},
        RewardCase{26 * staking::MON, true, "exceeds_one"},
        RewardCase{100 * staking::MON, true, "well_over"}),
    [](::testing::TestParamInfo<RewardCase> const &info) {
        return std::string{info.param.name};
    });

TEST_P(BlockRewardLatest, reward_against_maximum)
{
    auto const &param = GetParam();

    std::vector<Address> const senders{
        SYSTEM_SENDER,
    };
    std::vector<Transaction> txns(senders.size());
    txns[0].data = syscall_calldata(REWARD);
    txns[0].value = param.value;

    auto const res = validate_body<Trait>(senders, txns);
    if (param.expect_error) {
        ASSERT_TRUE(res.has_error());
        EXPECT_EQ(res.error(), MonadBlockError::InvalidRewardValue);
    }
    else {
        EXPECT_FALSE(res.has_error());
    }
}

TYPED_TEST(MonadTraitsTest, distribute_txn_errors)
{
    using Trait = typename TestFixture::Trait;
    if constexpr (!Trait::mip_11_active()) {
        GTEST_SKIP() << "MIP-11 not active";
    }
    else {
        auto const senders = system_senders(2);

        auto const missing = system_txns({SNAPSHOT, REWARD});
        auto const missing_res =
            static_validate_monad_body<Trait>(senders, missing);
        ASSERT_TRUE(missing_res.has_error());
        EXPECT_EQ(
            missing_res.error(),
            MonadBlockError::MissingDistributionTransaction);

        auto const not_last = system_txns({DISTRIBUTE, DISTRIBUTE});
        auto const not_last_res =
            static_validate_monad_body<Trait>(senders, not_last);
        ASSERT_TRUE(not_last_res.has_error());
        EXPECT_EQ(
            not_last_res.error(),
            MonadBlockError::DistributionTransactionNotLast);

        std::vector<Transaction> nonzero_value{
            Transaction{.data = syscall_calldata(REWARD)}, distribute_txn()};
        nonzero_value.back().value = 1;
        auto const nonzero_value_res =
            static_validate_monad_body<Trait>(senders, nonzero_value);
        ASSERT_TRUE(nonzero_value_res.has_error());
        EXPECT_EQ(
            nonzero_value_res.error(),
            MonadBlockError::InvalidDistributionValue);
    }
}

TYPED_TEST(MonadTraitsTest, distribute_txn_requires_reward)
{
    using Trait = typename TestFixture::Trait;
    if constexpr (!Trait::mip_11_active()) {
        GTEST_SKIP() << "MIP-11 not active";
    }
    else {
        auto const senders = system_senders(2);

        auto const without_reward = system_txns({SNAPSHOT, DISTRIBUTE});
        auto const res =
            static_validate_monad_body<Trait>(senders, without_reward);
        ASSERT_TRUE(res.has_error());
        EXPECT_EQ(res.error(), MonadBlockError::MissingRewardTransaction);

        auto const with_reward = system_txns({REWARD, DISTRIBUTE});
        EXPECT_FALSE(static_validate_monad_body<Trait>(senders, with_reward)
                         .has_error());
    }
}
