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
#include <category/core/runtime/uint256.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/test/monad_transaction_fixture.hpp>
#include <category/execution/ethereum/transaction_gas.hpp>
#include <category/vm/evm/monad/revision.h>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/traits.hpp>
#include <monad/test/traits_test.hpp>

#include <gtest/gtest.h>

#include <cstdint>
#include <string>

using namespace monad;

TYPED_TEST(TraitsTest, intrinsic_gas)
{
    static_assert(TestFixture::Trait::evm_rev() >= EvmRevision::Berlin);

    {
        Transaction const t{};
        EXPECT_EQ(
            intrinsic_gas<typename TestFixture::Trait>(t), 21'000 + 32'000);
    }

    {
        Transaction t{};
        t.to = 0xf8636377b7a998b51a3cf2bd711b870b3ab0ad56_address;
        EXPECT_EQ(intrinsic_gas<typename TestFixture::Trait>(t), 21'000);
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
            intrinsic_gas<typename TestFixture::Trait>(t),
            21'000 + 32'000 + zero_token_cost + extra_cost_per_evm_word);

        t.data.push_back(0xff);
        EXPECT_EQ(
            intrinsic_gas<typename TestFixture::Trait>(t),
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
            intrinsic_gas<typename TestFixture::Trait>(t),
            21'000 + 32'000 + non_zero_token_cost * 127 + zero_token_cost +
                4 * extra_cost_per_evm_word);
    }

    {
        Transaction t{};
        t.to = 0xf8636377b7a998b51a3cf2bd711b870b3ab0ad56_address;

        t.data.push_back(0x00);
        EXPECT_EQ(
            intrinsic_gas<typename TestFixture::Trait>(t),
            21'000 + zero_token_cost);

        t.data.push_back(0xff);
        EXPECT_EQ(
            intrinsic_gas<typename TestFixture::Trait>(t),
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
            intrinsic_gas<typename TestFixture::Trait>(t),
            21'000 + cost_per_access_list_address +
                2 * cost_per_access_list_key +
                cost_per_access_list_data_address +
                2 * cost_per_access_list_data_key);

        t.data.push_back(0x00);
        t.data.push_back(0xff);
        EXPECT_EQ(
            intrinsic_gas<typename TestFixture::Trait>(t),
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
            floor_data_gas<typename TestFixture::Trait>(t),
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
            floor_data_gas<typename TestFixture::Trait>(t),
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

// No authentication gas: a flex transaction costs what its ECDSA counterpart
// costs, and the key and signature are not calldata
TEST(TransactionGas, FlexAuthCostsWhatEcdsaCosts)
{
    using T = MonadTraits<MONAD_NEXT>;
    for (auto const &vector : test::monad_flex_vectors()) {
        auto const flex =
            test::monad_flex_transaction(vector["name"].get<std::string>());
        Transaction ecdsa = flex;
        ecdsa.flex_auth = {};
        ecdsa.sc.signature.r = 1;
        ecdsa.sc.signature.s = 1;
        EXPECT_EQ(intrinsic_gas<T>(flex), intrinsic_gas<T>(ecdsa));
        EXPECT_EQ(floor_data_gas<T>(flex), floor_data_gas<T>(ecdsa));
    }
    EXPECT_EQ(intrinsic_gas<T>(test::monad_flex_transaction()), 21000);
}

TEST(TransactionGas, NativeDynamicPrice)
{
    using T = MonadTraits<MONAD_NEXT>;
    auto tx = test::monad_transaction_from_vector();
    tx.max_fee_per_gas = (uint256_t{1} << 128) - 1;
    tx.max_priority_fee_per_gas = tx.max_fee_per_gas - 1;
    EXPECT_EQ(gas_price<T>(tx, 1), tx.max_priority_fee_per_gas + 1);
}

TEST(TransactionGas, NativeAccessListCreationAndCalldata)
{
    using T = MonadTraits<MONAD_NEXT>;
    auto tx = test::monad_transaction_from_vector("access-list");
    EXPECT_EQ(intrinsic_gas<T>(tx), 25300);
    tx = test::monad_transaction_from_vector("creation");
    EXPECT_EQ(intrinsic_gas<T>(tx), 53058);
    tx = test::monad_transaction_from_vector();
    tx.data = byte_string(226, 0x01);
    tx.gas_limit = 30000;
    EXPECT_EQ(floor_data_gas<T>(tx), 30040);
}
