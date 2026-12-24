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
#include <category/core/bytes.hpp>
#include <category/core/int.hpp>
#include <category/execution/ethereum/chain/ethereum_mainnet.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/execution_header.hpp>
#include <category/execution/ethereum/transaction_gas.hpp>
#include <category/execution/ethereum/tx_context.hpp>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/traits.hpp>
#include <monad/test/traits_test.hpp>

#include <gtest/gtest.h>

#include <cstdint>
#include <type_traits>
#include <utility>

using namespace monad;

TYPED_TEST(TraitsTest, intrinsic_gas)
{
    static_assert(TestFixture::Trait::evm_rev() >= EvmRevision::Berlin);

    {
        Transaction const t{};
        EXPECT_EQ(
            intrinsic_gas<typename TestFixture::Trait>(
                t, tokens_in_calldata(t)),
            21'000 + 32'000);
    }

    {
        Transaction t{};
        t.to = 0xf8636377b7a998b51a3cf2bd711b870b3ab0ad56_address;
        EXPECT_EQ(
            intrinsic_gas<typename TestFixture::Trait>(
                t, tokens_in_calldata(t)),
            21'000);
    }

    static constexpr auto zero_token_cost = 4;
    // EIP-2028
    static constexpr auto non_zero_token_cost = 16;

    // only charged when tx.to is not set
    static constexpr uint64_t extra_cost_per_evm_word =
        TestFixture::Trait::eip_3860_active() ? 2 : 0;

    {
        Transaction t{};

        t.data.push_back(0x00);
        EXPECT_EQ(
            intrinsic_gas<typename TestFixture::Trait>(
                t, tokens_in_calldata(t)),
            21'000 + 32'000 + zero_token_cost + extra_cost_per_evm_word);

        t.data.push_back(0xff);
        EXPECT_EQ(
            intrinsic_gas<typename TestFixture::Trait>(
                t, tokens_in_calldata(t)),
            21'000 + 32'000 + zero_token_cost + non_zero_token_cost +
                extra_cost_per_evm_word);
    }

    {
        byte_string data;
        for (auto i = 0; i < 127; ++i) {
            data.push_back(0xc0);
        }
        data.push_back(0x00);

        Transaction const t{.data = data};

        EXPECT_EQ(
            intrinsic_gas<typename TestFixture::Trait>(
                t, tokens_in_calldata(t)),
            21'000 + 32'000 + non_zero_token_cost * 127 + zero_token_cost +
                4 * extra_cost_per_evm_word);
    }

    {
        Transaction t{};
        t.to = 0xf8636377b7a998b51a3cf2bd711b870b3ab0ad56_address;

        t.data.push_back(0x00);
        EXPECT_EQ(
            intrinsic_gas<typename TestFixture::Trait>(
                t, tokens_in_calldata(t)),
            21'000 + zero_token_cost);

        t.data.push_back(0xff);
        EXPECT_EQ(
            intrinsic_gas<typename TestFixture::Trait>(
                t, tokens_in_calldata(t)),
            21'000 + zero_token_cost + non_zero_token_cost);
    }

    // EIP-2930
    static constexpr auto cost_per_access_list_address = 2'400;
    static constexpr auto cost_per_access_list_key = 1'900;

    // EIP-7981
    static constexpr uint64_t cost_per_access_list_data_address =
        TestFixture::Trait::eip_7981_active() ? 20u * 40u : 0u;
    static constexpr uint64_t cost_per_access_list_data_key =
        TestFixture::Trait::eip_7981_active() ? 32u * 40u : 0u;

    {
        Transaction t{};
        t.to = 0xf8636377b7a998b51a3cf2bd711b870b3ab0ad56_address;

        static constexpr auto key1{
            0x0000000000000000000000000000000000000000000000000000000000000007_bytes32};
        static constexpr auto key2{
            0x0000000000000000000000000000000000000000000000000000000000000003_bytes32};
        t.access_list.push_back({*t.to, {key1, key2}});
        EXPECT_EQ(
            intrinsic_gas<typename TestFixture::Trait>(
                t, tokens_in_calldata(t)),
            21'000 + cost_per_access_list_address +
                2 * cost_per_access_list_key +
                cost_per_access_list_data_address +
                2 * cost_per_access_list_data_key);

        t.data.push_back(0x00);
        t.data.push_back(0xff);
        EXPECT_EQ(
            intrinsic_gas<typename TestFixture::Trait>(
                t, tokens_in_calldata(t)),
            21'000 + cost_per_access_list_address +
                2 * cost_per_access_list_key +
                cost_per_access_list_data_address +
                2 * cost_per_access_list_data_key + zero_token_cost +
                non_zero_token_cost);
    }
}

TYPED_TEST(TraitsTest, floor_data_gas)
{
    static_assert(TestFixture::Trait::evm_rev() >= EvmRevision::Berlin);

    // EIP-7623
    static constexpr uint64_t zero_floor_token_cost = 10u;
    static constexpr uint64_t non_zero_floor_token_cost = 40u;

    // EIP-7981
    static constexpr uint64_t cost_per_access_list_data_address =
        TestFixture::Trait::eip_7981_active() ? 20u * 40u : 0u;
    static constexpr uint64_t cost_per_access_list_data_key =
        TestFixture::Trait::eip_7981_active() ? 32u * 40u : 0u;

    {
        Transaction t{};
        t.data.push_back(0x00);
        t.data.push_back(0xff);
        EXPECT_EQ(
            floor_data_gas<typename TestFixture::Trait>(
                t, tokens_in_calldata(t)),
            21'000 + zero_floor_token_cost + non_zero_floor_token_cost);
    }

    {
        Transaction t{};
        t.to = 0xf8636377b7a998b51a3cf2bd711b870b3ab0ad56_address;

        static constexpr auto key1{
            0x0000000000000000000000000000000000000000000000000000000000000007_bytes32};
        static constexpr auto key2{
            0x0000000000000000000000000000000000000000000000000000000000000003_bytes32};
        t.access_list.push_back({*t.to, {key1, key2}});
        t.data.push_back(0x00);
        t.data.push_back(0xff);
        EXPECT_EQ(
            floor_data_gas<typename TestFixture::Trait>(
                t, tokens_in_calldata(t)),
            21'000 + zero_floor_token_cost + non_zero_floor_token_cost +
                cost_per_access_list_data_address +
                2 * cost_per_access_list_data_key);
    }
}

TYPED_TEST(TraitsTest, txn_award)
{
    // gas price
    Transaction const t0{.max_fee_per_gas = 1'000};
    Transaction const t1{
        .max_fee_per_gas = 3'000,
        .type = TransactionType::legacy,
        .max_priority_fee_per_gas = 1'000};
    Transaction const t2{
        .max_fee_per_gas = 3'000, .type = TransactionType::legacy};
    Transaction const t3{
        .max_fee_per_gas = 5'000,
        .type = TransactionType::eip1559,
        .max_priority_fee_per_gas = 1'000};
    Transaction const t4{
        .max_fee_per_gas = 5'000, .type = TransactionType::eip1559};
    Transaction const t5{
        .max_fee_per_gas = 5'000,
        .type = TransactionType::eip1559,
        .max_priority_fee_per_gas = 4'000};

    EXPECT_EQ(gas_price<typename TestFixture::Trait>(t0, 0u), 1'000);
    EXPECT_EQ(gas_price<typename TestFixture::Trait>(t1, 2'000u), 3'000);
    EXPECT_EQ(gas_price<typename TestFixture::Trait>(t2, 2'000u), 3'000);
    if constexpr (!TestFixture::Trait::eip_1559_header_active()) {
        EXPECT_EQ(gas_price<typename TestFixture::Trait>(t3, 2'000u), 5'000);
        EXPECT_EQ(gas_price<typename TestFixture::Trait>(t4, 2'000u), 5'000);
    }
    else {
        EXPECT_EQ(gas_price<typename TestFixture::Trait>(t3, 2'000u), 3'000);
        EXPECT_EQ(gas_price<typename TestFixture::Trait>(t4, 2'000u), 2'000);
    }
    EXPECT_EQ(gas_price<typename TestFixture::Trait>(t5, 2'000u), 5'000);

    // txn award
    EXPECT_EQ(
        calculate_txn_award<typename TestFixture::Trait>(
            Transaction{.max_fee_per_gas = 100'000'000'000}, 0, 90'000'000),
        uint256_t{9'000'000'000'000'000'000});
}

TYPED_TEST(TraitsTest, blob_schedule)
{
    constexpr auto blob_schedule =
        default_blob_schedule<typename TestFixture::Trait>();

    if constexpr (TestFixture::Trait::eip_7691_active()) {
        EXPECT_EQ(blob_schedule.max_blobs_per_block, 9);
        EXPECT_EQ(blob_schedule.blob_base_fee_update_fraction, 5'007'716);
    }
    else {
        EXPECT_EQ(blob_schedule.max_blobs_per_block, 6);
        EXPECT_EQ(blob_schedule.blob_base_fee_update_fraction, 3'338'477);
    }
}

TEST(ExecutionHeader, BlobFeeUsesScheduleAtForkBoundary)
{
    // Keep excess gas fixed so only the schedule can explain a fee change.
    // Expected fees use the integer fake-exponential formula at 10M excess gas.
    struct Boundary
    {
        uint64_t timestamp;
        uint64_t before_fee;
        uint64_t after_fee;
    };

    EthereumMainnet const chain;
    for (auto const boundary :
         {Boundary{eth_forks::PRAGUE_ACTIVATION_TIMESTAMP, 19, 7},
          Boundary{eth_forks::BPO1_ACTIVATION_TIMESTAMP, 7, 3},
          Boundary{eth_forks::BPO2_ACTIVATION_TIMESTAMP, 3, 2}}) {
        SCOPED_TRACE(boundary.timestamp);
        BlockHeader source{};
        source.excess_blob_gas = 10'000'000;
        source.timestamp = boundary.timestamp - 1;
        ExecutionHeader const before{source, chain};
        source.timestamp = boundary.timestamp;
        ExecutionHeader const after{source, chain};
        EXPECT_EQ(before.blob_base_fee, uint256_t{boundary.before_fee});
        EXPECT_EQ(after.blob_base_fee, uint256_t{boundary.after_fee});

        // Neither later source mutations nor another header can stale a
        // snapshot.
        source.excess_blob_gas = 0;
        EXPECT_EQ(before.block_header.timestamp, boundary.timestamp - 1);
        EXPECT_EQ(after.block_header.excess_blob_gas.value(), 10'000'000);
        EXPECT_EQ(before.blob_base_fee, uint256_t{boundary.before_fee});

        Transaction tx{};
        tx.type = TransactionType::eip4844;
        tx.blob_versioned_hashes.resize(1);
        for (ExecutionHeader const *header : {&before, &after}) {
            auto const context = get_tx_context<EvmTraits<EvmRevision::Prague>>(
                tx, Address{}, *header, chain.get_chain_id());
            EXPECT_EQ(
                context.blob_base_fee,
                store_be_as<bytes32_t>(header->blob_base_fee));
            EXPECT_EQ(
                calc_blob_fee(tx, header->blob_base_fee),
                header->blob_base_fee * GAS_PER_BLOB);
        }
    }
}

TEST(ExecutionHeader, HeaderAndDerivedFeeAreReadOnly)
{
    static_assert(!std::is_assignable_v<
                  decltype((std::declval<ExecutionHeader &>().block_header)),
                  BlockHeader>);
    static_assert(!std::is_assignable_v<
                  decltype((std::declval<ExecutionHeader &>().blob_base_fee)),
                  uint256_t>);
    static_assert(
        !std::is_convertible_v<ExecutionHeader &, BlockHeader const &>);
    static_assert(!std::is_convertible_v<ExecutionHeader &, BlockHeader &>);
}
