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
#include <category/core/hex.hpp>
#include <category/core/int.hpp>
#include <category/core/result.hpp>
#include <category/core/runtime/uint256.hpp>
#include <category/execution/ethereum/chain/blob_schedule.hpp>
#include <category/execution/ethereum/chain/ethereum_mainnet.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/core/withdrawal.hpp>
#include <category/execution/ethereum/db/util.hpp>
#include <category/execution/ethereum/execution_modalities.hpp>
#include <category/execution/ethereum/test/monad_transaction_fixture.hpp>
#include <category/execution/ethereum/test/test_traits_state.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/transaction_gas.hpp>
#include <category/execution/ethereum/validate_block.hpp>
#include <category/execution/ethereum/validate_transaction.hpp>
#include <category/execution/ethereum/validate_transaction_error.hpp>
#include <category/vm/evm/monad/revision.h>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/traits.hpp>
#include <monad/test/config.hpp>
#include <monad/test/traits_test.hpp>

#include <gtest/gtest.h>

#include <concepts>
#include <cstdint>
#include <initializer_list>
#include <limits>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

using namespace monad;

MONAD_TEST_NAMESPACE_BEGIN

struct SimulationTestAccess
{
    static constexpr Simulation make(bool const strict_validation)
    {
        return Simulation{strict_validation};
    }
};

MONAD_TEST_NAMESPACE_END

namespace
{
    using namespace ::monad::literals;
    using NativeTraits = MonadTraits<MONAD_NEXT>;

    template <Traits T = NativeTraits>
    Result<void>
    validate_native(Transaction const &tx, uint256_t const chain = 20143)
    {
        return static_validate_transaction<T>(
            tx, 1, std::nullopt, chain, default_blob_schedule<T>());
    }

    void expect_validation_error(
        Result<void> const &result, TransactionError const expected)
    {
        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(result.error(), expected);
    }

    constexpr ExecutionMode live_execution{};
    // Simulation skips the sender checks in both validation modes.
    constexpr ExecutionMode simulation{
        monad::test::SimulationTestAccess::make(false)};

    static constexpr auto r{
        0x5fd883bb01a10915ebc06621b925bd6d624cb6768976b73c0d468b31f657d15b_u256};
    static constexpr auto s{
        0x121d855c539a23aadf6f06ac21165db1ad5efd261842e82a719c9863ca4ac04c_u256};

    static constexpr auto sender =
        0x000000000000000000000000000000000000000a_address;

    static constexpr auto to =
        0x5353535353535353535353535353535353535353_address;
}

TYPED_TEST(TraitsTest, validate_enough_gas)
{
    static_assert(TestFixture::Trait::evm_rev() >= EvmRevision::Homestead);

    static Transaction const t{
        .sc = {.signature = {.r = r, .s = s}},
        .max_fee_per_gas = 29'443'849'433,
        .gas_limit = 27'500, // no .to, under the creation amount
        .value = 1};

    auto const result =
        static_validate_transaction<typename TestFixture::Trait>(
            t,
            0,
            std::nullopt,
            1,
            default_blob_schedule<typename TestFixture::Trait>());

    ASSERT_TRUE(result.has_error());
    EXPECT_EQ(result.error(), TransactionError::IntrinsicGasGreaterThanLimit);
}

TYPED_TEST(TraitsTest, validate_floor_gas)
{
    static_assert(TestFixture::Trait::evm_rev() >= EvmRevision::Istanbul);

    static constexpr auto gas_limit = 300'000;
    Transaction const t{
        .sc = {.signature = {.r = r, .s = s}},
        .gas_limit = gas_limit,
        .data = byte_string(10000, 0x01),
    };

    auto const result =
        static_validate_transaction<typename TestFixture::Trait>(
            t,
            0,
            std::nullopt,
            1,
            default_blob_schedule<typename TestFixture::Trait>());

    if constexpr (TestFixture::Trait::eip_7623_active()) {
        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(
            result.error(), TransactionError::IntrinsicGasGreaterThanLimit);
    }
    else {
        EXPECT_TRUE(result.has_value());
    }
}

TYPED_TEST(InMemoryStateTraitsTest, validate_deployed_code)
{
    this->state.add_to_balance(sender, 56'939'568'773'815'811);
    this->state.set_nonce(sender, 24);
    this->state.set_code(sender, 0x00_bytes);
    Transaction const tx{.gas_limit = 60'500};

    trace::StateTracer noop_state_tracer = std::monostate{};
    auto const result =
        validate_ethereum_transaction<typename TestFixture::Trait>(
            tx, sender, this->state, noop_state_tracer, live_execution);
    ASSERT_TRUE(result.has_error());
    EXPECT_EQ(result.error(), TransactionError::SenderNotEoa);

    EXPECT_TRUE(validate_ethereum_transaction<typename TestFixture::Trait>(
                    tx, sender, this->state, noop_state_tracer, simulation)
                    .has_value());
}

// EIP-7702
TYPED_TEST(InMemoryStateTraitsTest, validate_deployed_code_delegated)
{
    this->state.add_to_balance(sender, 56'939'568'773'815'811);
    this->state.set_code(
        sender, 0xEF01001122334455112233445511223344551122334455_bytes);
    Transaction const tx{.gas_limit = 60'500};

    trace::StateTracer noop_state_tracer = std::monostate{};
    auto const result =
        validate_ethereum_transaction<typename TestFixture::Trait>(
            tx, sender, this->state, noop_state_tracer, live_execution);
    if constexpr (TestFixture::Trait::eip_7702_active()) {
        EXPECT_TRUE(result.has_value());
    }
    else {
        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(result.error(), TransactionError::SenderNotEoa);
    }
}

TYPED_TEST(InMemoryStateTraitsTest, validate_nonce)
{
    this->state.add_to_balance(sender, 56'939'568'773'815'811);
    this->state.set_nonce(sender, 24);
    Transaction const tx{
        .nonce = 23,
        .max_fee_per_gas = 29'443'849'433,
        .gas_limit = 60'500,
        .value = 55'939'568'773'815'811};

    trace::StateTracer noop_state_tracer = std::monostate{};
    auto const result =
        validate_ethereum_transaction<typename TestFixture::Trait>(
            tx, sender, this->state, noop_state_tracer, live_execution);
    ASSERT_TRUE(result.has_error());
    EXPECT_EQ(result.error(), TransactionError::BadNonce);
}

TYPED_TEST(InMemoryStateTraitsTest, validate_nonce_relaxed)
{
    this->state.add_to_balance(sender, 1);
    this->state.set_nonce(sender, 24);
    Transaction const tx{.nonce = 23, .gas_limit = 60'500};

    trace::StateTracer noop_state_tracer = std::monostate{};
    auto const result =
        validate_ethereum_transaction<typename TestFixture::Trait>(
            tx, sender, this->state, noop_state_tracer, live_execution);
    ASSERT_TRUE(result.has_error());
    EXPECT_EQ(result.error(), TransactionError::BadNonce);
    EXPECT_TRUE(validate_ethereum_transaction<typename TestFixture::Trait>(
                    tx, sender, this->state, noop_state_tracer, simulation)
                    .has_value());
    EXPECT_TRUE(
        validate_simulation_sender_nonce(sender, this->state).has_value());
    EXPECT_EQ(this->state.get_nonce(sender), 24);

    this->state.set_nonce(sender, std::numeric_limits<uint64_t>::max());
    auto const overflow_result =
        validate_ethereum_transaction<typename TestFixture::Trait>(
            tx, sender, this->state, noop_state_tracer, simulation);
    ASSERT_TRUE(overflow_result.has_value());
    auto const bound_result =
        validate_simulation_sender_nonce(sender, this->state);
    ASSERT_TRUE(bound_result.has_error());
    EXPECT_EQ(bound_result.error(), TransactionError::NonceExceedsMax);
}

TYPED_TEST(InMemoryStateTraitsTest, validate_nonce_relaxed_nonexistent_sender)
{
    ASSERT_FALSE(this->state.account_exists(sender));
    Transaction const tx{.nonce = 23, .gas_limit = 60'500};

    trace::StateTracer noop_state_tracer = std::monostate{};
    auto const result =
        validate_ethereum_transaction<typename TestFixture::Trait>(
            tx, sender, this->state, noop_state_tracer, live_execution);
    ASSERT_TRUE(result.has_error());
    EXPECT_EQ(result.error(), TransactionError::BadNonce);
    EXPECT_TRUE(validate_ethereum_transaction<typename TestFixture::Trait>(
                    tx, sender, this->state, noop_state_tracer, simulation)
                    .has_value());

    // Without the nonce check, a nonexistent sender must still afford the
    // transaction.
    Transaction const value_tx{.nonce = 23, .gas_limit = 60'500, .value = 1};
    auto const relaxed_result =
        validate_ethereum_transaction<typename TestFixture::Trait>(
            value_tx, sender, this->state, noop_state_tracer, simulation);
    ASSERT_TRUE(relaxed_result.has_error());
    EXPECT_EQ(relaxed_result.error(), TransactionError::InsufficientBalance);
}

TYPED_TEST(InMemoryStateTraitsTest, validate_nonce_optimistically)
{
    this->state.add_to_balance(sender, 56'939'568'773'815'811);
    this->state.set_nonce(sender, 24);
    Transaction const tx{
        .nonce = 25,
        .max_fee_per_gas = 29'443'849'433,
        .gas_limit = 60'500,
        .value = 55'939'568'773'815'811};

    trace::StateTracer noop_state_tracer = std::monostate{};
    auto const result =
        validate_ethereum_transaction<typename TestFixture::Trait>(
            tx, sender, this->state, noop_state_tracer, live_execution);
    ASSERT_TRUE(result.has_error());
    EXPECT_EQ(result.error(), TransactionError::BadNonce);
}

TYPED_TEST(InMemoryStateTraitsTest, validate_enough_balance)
{
    this->state.add_to_balance(sender, 55'939'568'773'815'811);
    Transaction const tx{
        .max_fee_per_gas = 29'443'849'433,
        .gas_limit = 27'500,
        .value = 55'939'568'773'815'811,
        .to = to,
        .max_priority_fee_per_gas = 100'000'000,
    };

    trace::StateTracer noop_state_tracer = std::monostate{};
    auto const result =
        validate_ethereum_transaction<typename TestFixture::Trait>(
            tx, sender, this->state, noop_state_tracer, live_execution);
    ASSERT_TRUE(result.has_error());
    EXPECT_EQ(result.error(), TransactionError::InsufficientBalance);

    auto const relaxed_result =
        validate_ethereum_transaction<typename TestFixture::Trait>(
            tx, sender, this->state, noop_state_tracer, simulation);
    ASSERT_TRUE(relaxed_result.has_error());
    EXPECT_EQ(relaxed_result.error(), TransactionError::InsufficientBalance);
}

TYPED_TEST(InMemoryStateTraitsTest, successful_validation)
{
    this->state.add_to_balance(sender, 56'939'568'773'815'811);
    this->state.set_nonce(sender, 25);
    Transaction const tx{
        .sc = {.signature = {.r = r, .s = s}},
        .nonce = 25,
        .max_fee_per_gas = 29'443'849'433,
        .gas_limit = 27'500,
        .value = 55'939'568'773'815'811,
        .to = to};

    auto const result1 =
        static_validate_transaction<typename TestFixture::Trait>(
            tx,
            0,
            std::nullopt,
            1,
            default_blob_schedule<typename TestFixture::Trait>());
    EXPECT_TRUE(result1.has_value());

    trace::StateTracer noop_state_tracer = std::monostate{};
    auto const result2 =
        validate_ethereum_transaction<typename TestFixture::Trait>(
            tx, sender, this->state, noop_state_tracer, live_execution);
    EXPECT_TRUE(result2.has_value());
}

TYPED_TEST(TraitsTest, invalid_signature)
{
    // A transaction that passes every earlier static check but carries a bad
    // r/s must be rejected with InvalidSignature (EIP-2).
    static Transaction const t{
        .sc = {.signature = {.r = 0, .s = s}},
        .nonce = 25,
        .max_fee_per_gas = 29'443'849'433,
        .gas_limit = 27'500,
        .value = 1,
        .to = to};

    auto const result =
        static_validate_transaction<typename TestFixture::Trait>(
            t,
            0,
            std::nullopt,
            1,
            default_blob_schedule<typename TestFixture::Trait>());
    ASSERT_TRUE(result.has_error());
    EXPECT_EQ(result.error(), TransactionError::InvalidSignature);
}

TYPED_TEST(TraitsTest, max_fee_less_than_base)
{
    static Transaction const t{
        .nonce = 25,
        .max_fee_per_gas = 29'443'849'433,
        .gas_limit = 27'500,
        .value = 55'939'568'773'815'811,
        .to = to,
        .max_priority_fee_per_gas = 100'000'000};

    auto const result =
        static_validate_transaction<typename TestFixture::Trait>(
            t,
            37'000'000'000,
            std::nullopt,
            1,
            default_blob_schedule<typename TestFixture::Trait>());
    ASSERT_TRUE(result.has_error());
    EXPECT_EQ(result.error(), TransactionError::MaxFeeLessThanBase);
}

TYPED_TEST(TraitsTest, priority_fee_greater_than_max)
{
    static Transaction const t{
        .nonce = 25,
        .max_fee_per_gas = 29'443'849'433,
        .gas_limit = 27'500,
        .value = 48'979'750'000'000'000,
        .to = to,
        .max_priority_fee_per_gas = 100'000'000'000};

    auto const result =
        static_validate_transaction<typename TestFixture::Trait>(
            t,
            29'000'000'000,
            std::nullopt,
            1,
            default_blob_schedule<typename TestFixture::Trait>());
    ASSERT_TRUE(result.has_error());
    EXPECT_EQ(result.error(), TransactionError::PriorityFeeGreaterThanMax);
}

TYPED_TEST(InMemoryStateTraitsTest, insufficent_balance_overflow)
{
    this->state.add_to_balance(sender, std::numeric_limits<uint256_t>::max());
    Transaction const tx{
        .max_fee_per_gas = std::numeric_limits<uint256_t>::max() - 1,
        .gas_limit = 1000,
        .value = 0,
        .to = to};

    trace::StateTracer noop_state_tracer = std::monostate{};
    auto const result =
        validate_ethereum_transaction<typename TestFixture::Trait>(
            tx, sender, this->state, noop_state_tracer, live_execution);
    ASSERT_TRUE(result.has_error());
    EXPECT_EQ(result.error(), TransactionError::InsufficientBalance);
}

// EIP-3860
TYPED_TEST(TraitsTest, init_code_exceed_limit)
{
    static_assert(TestFixture::Trait::evm_rev() >= EvmRevision::SpuriousDragon);

    byte_string long_data;
    for (auto i = 0u; i <= 2 * TestFixture::Trait::max_code_size(); ++i) {
        long_data += {0xc0};
    }
    // exceed EIP-3860 limit

    static Transaction const t{
        .sc = {.signature = {.r = r, .s = s}},
        .max_fee_per_gas = 0,
        .gas_limit = 20'000'000,
        .value = 0,
        .data = long_data};

    auto const result =
        static_validate_transaction<typename TestFixture::Trait>(
            t,
            0,
            std::nullopt,
            1,
            default_blob_schedule<typename TestFixture::Trait>());
    if constexpr (TestFixture::Trait::eip_3860_active()) {
        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(result.error(), TransactionError::InitCodeLimitExceeded);
    }
    else {
        EXPECT_TRUE(result.has_value());
    }
}

TYPED_TEST(TraitsTest, invalid_gas_limit)
{
    static BlockHeader const header{.gas_limit = 1000, .gas_used = 500};

    auto const result =
        static_validate_header<typename TestFixture::Trait>(header);
    ASSERT_TRUE(result.has_error());
    EXPECT_EQ(result.error(), BlockError::InvalidGasLimit);
}

#define TEST_OPTIONAL_FIELD(f, default_val, ACTIVE)                            \
    {                                                                          \
        if constexpr (ACTIVE) {                                                \
            static_assert(!!valid_header.f);                                   \
            BlockHeader invalid_header = valid_header;                         \
            invalid_header.f = std::nullopt;                                   \
            auto const result =                                                \
                static_validate_header<typename TestFixture::Trait>(           \
                    invalid_header);                                           \
            ASSERT_TRUE(result.has_error());                                   \
            EXPECT_EQ(result.error(), BlockError::MissingField);               \
        }                                                                      \
        else {                                                                 \
            static_assert(!valid_header.f);                                    \
            BlockHeader invalid_header = valid_header;                         \
            invalid_header.f = default_val;                                    \
            auto const result =                                                \
                static_validate_header<typename TestFixture::Trait>(           \
                    invalid_header);                                           \
            ASSERT_TRUE(result.has_error());                                   \
            EXPECT_EQ(result.error(), BlockError::FieldBeforeFork);            \
        }                                                                      \
    }

TYPED_TEST(TraitsTest, optional_fields_existence)
{
    auto value_if = []<typename T>(bool const active, T const val) consteval {
        return active ? std::optional<T>{val} : std::nullopt;
    };

    static constexpr auto base_fee_per_gas =
        value_if(TestFixture::Trait::eip_1559_header_active(), uint256_t{});
    static constexpr auto withdrawals_root =
        value_if(TestFixture::Trait::eip_4895_active(), bytes32_t{});
    static constexpr auto blob_gas_used =
        value_if(TestFixture::Trait::eip_4844_header_active(), uint64_t{});
    static constexpr auto excess_blob_gas =
        value_if(TestFixture::Trait::eip_4844_header_active(), uint64_t{});
    static constexpr auto parent_beacon_block_root =
        value_if(TestFixture::Trait::eip_4788_active(), bytes32_t{});
    static constexpr auto requests_hash =
        value_if(TestFixture::Trait::eip_7685_header_active(), bytes32_t{});
    static constexpr auto block_access_list_hash =
        value_if(TestFixture::Trait::eip_7843_active(), bytes32_t{});
    static constexpr auto slot_number =
        value_if(TestFixture::Trait::eip_7843_active(), uint64_t{});

    static constexpr BlockHeader valid_header{
        .gas_limit = 10000,
        .gas_used = 5000,
        .base_fee_per_gas = base_fee_per_gas,
        .withdrawals_root = withdrawals_root,
        .blob_gas_used = blob_gas_used,
        .excess_blob_gas = excess_blob_gas,
        .parent_beacon_block_root = parent_beacon_block_root,
        .requests_hash = requests_hash,
        .block_access_list_hash = block_access_list_hash,
        .slot_number = slot_number};

    EXPECT_TRUE(
        static_validate_header<typename TestFixture::Trait>(valid_header)
            .has_value());

    TEST_OPTIONAL_FIELD(
        base_fee_per_gas,
        uint256_t{},
        TestFixture::Trait::eip_1559_header_active())
    TEST_OPTIONAL_FIELD(
        withdrawals_root, bytes32_t{}, TestFixture::Trait::eip_4895_active())
    TEST_OPTIONAL_FIELD(
        blob_gas_used, uint64_t{}, TestFixture::Trait::eip_4844_header_active())
    TEST_OPTIONAL_FIELD(
        excess_blob_gas,
        uint64_t{},
        TestFixture::Trait::eip_4844_header_active())
    TEST_OPTIONAL_FIELD(
        parent_beacon_block_root,
        bytes32_t{},
        TestFixture::Trait::eip_4788_active())
    TEST_OPTIONAL_FIELD(
        requests_hash,
        bytes32_t{},
        TestFixture::Trait::eip_7685_header_active())
    TEST_OPTIONAL_FIELD(
        block_access_list_hash,
        bytes32_t{},
        TestFixture::Trait::eip_7843_active())
    TEST_OPTIONAL_FIELD(
        slot_number, uint64_t{}, TestFixture::Trait::eip_7843_active())
}

#undef TEST_OPTIONAL_FIELD

TYPED_TEST(TraitsTest, calc_excess_blob_gas)
{
    auto const target_blob_gas =
        target_blob_gas_per_block(CANCUN_BLOB_SCHEDULE);

    BlockHeader parent{
        .blob_gas_used = target_blob_gas + GAS_PER_BLOB,
        .excess_blob_gas = target_blob_gas};

    EXPECT_EQ(
        calc_excess_blob_gas<typename TestFixture::Trait>(
            parent, CANCUN_BLOB_SCHEDULE),
        target_blob_gas + GAS_PER_BLOB);

    parent.blob_gas_used = 0;
    parent.excess_blob_gas = target_blob_gas - 1;
    EXPECT_EQ(
        calc_excess_blob_gas<typename TestFixture::Trait>(
            parent, CANCUN_BLOB_SCHEDULE),
        0);
}

TYPED_TEST(TraitsTest, calc_excess_blob_gas_uses_reserve_price_when_active)
{
    BlobSchedule const blob_schedule = PRAGUE_BLOB_SCHEDULE;
    auto const target_blob_gas = target_blob_gas_per_block(blob_schedule);

    BlockHeader parent{
        .base_fee_per_gas = uint256_t{1'000'000},
        .blob_gas_used = target_blob_gas,
        .excess_blob_gas = target_blob_gas};

    uint64_t const expected_excess_blob_gas = [&] {
        if constexpr (TestFixture::Trait::eip_7918_active()) {
            return target_blob_gas +
                   target_blob_gas *
                       (blob_schedule.max_blobs_per_block -
                        blob_schedule.target_blobs_per_block) /
                       blob_schedule.max_blobs_per_block;
        }
        else {
            return target_blob_gas;
        }
    }();

    EXPECT_EQ(
        calc_excess_blob_gas<typename TestFixture::Trait>(
            parent, blob_schedule),
        expected_excess_blob_gas);
}

TYPED_TEST(TraitsTest, validate_excess_blob_gas_against_parent)
{
    if constexpr (!TestFixture::Trait::eip_4844_active()) {
        GTEST_SKIP() << "EIP-4844 is not active";
    }
    else {
        static constexpr uint64_t timestamp =
            TestFixture::Trait::eip_7691_active() ? uint64_t{1746612311}
                                                  : uint64_t{1710338135};

        EthereumMainnet const chain;
        auto const blob_schedule = chain.get_blob_schedule(timestamp);
        auto const target_blob_gas = target_blob_gas_per_block(blob_schedule);

        BlockHeader const parent{
            .blob_gas_used = target_blob_gas + GAS_PER_BLOB,
            .excess_blob_gas = target_blob_gas};
        uint64_t const expected_excess_blob_gas =
            calc_excess_blob_gas<typename TestFixture::Trait>(
                parent, blob_schedule);

        BlockHeader header{
            .number = 1,
            .gas_limit = 10000,
            .timestamp = timestamp,
            .base_fee_per_gas = uint256_t{},
            .withdrawals_root = bytes32_t{},
            .blob_gas_used = uint64_t{0},
            .excess_blob_gas = expected_excess_blob_gas,
            .parent_beacon_block_root = bytes32_t{}};
        if constexpr (TestFixture::Trait::eip_7685_header_active()) {
            header.requests_hash = bytes32_t{};
        }
        if constexpr (TestFixture::Trait::eip_7843_active()) {
            header.block_access_list_hash = bytes32_t{};
            header.slot_number = uint64_t{};
        }
        Block block{.header = header, .withdrawals = std::vector<Withdrawal>{}};

        auto result =
            static_validate_block_with_parent<typename TestFixture::Trait>(
                chain, block, parent);
        EXPECT_TRUE(result.has_value());

        block.header.excess_blob_gas = expected_excess_blob_gas + 1;
        result = static_validate_block_with_parent<typename TestFixture::Trait>(
            chain, block, parent);
        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(result.error(), BlockError::InvalidExcessBlobGas);
    }
}

TYPED_TEST(TraitsTest, invalid_nonce)
{
    auto value_if = []<typename T>(bool const active, T const val) consteval {
        return active ? std::optional<T>{val} : std::nullopt;
    };

    static constexpr byte_string_fixed<8> nonce{
        0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08};

    static constexpr auto base_fee_per_gas =
        value_if(TestFixture::Trait::eip_1559_header_active(), uint256_t{});
    static constexpr auto withdrawals_root =
        value_if(TestFixture::Trait::eip_4895_active(), bytes32_t{});
    static constexpr auto blob_gas_used =
        value_if(TestFixture::Trait::eip_4844_header_active(), uint64_t{});
    static constexpr auto excess_blob_gas =
        value_if(TestFixture::Trait::eip_4844_header_active(), uint64_t{});
    static constexpr auto parent_beacon_block_root =
        value_if(TestFixture::Trait::eip_4788_active(), bytes32_t{});
    static constexpr auto requests_hash =
        value_if(TestFixture::Trait::eip_7685_header_active(), bytes32_t{});
    static constexpr auto block_access_list_hash =
        value_if(TestFixture::Trait::eip_7843_active(), bytes32_t{});
    static constexpr auto slot_number =
        value_if(TestFixture::Trait::eip_7843_active(), uint64_t{});

    static constexpr BlockHeader header{
        .gas_limit = 10000,
        .gas_used = 5000,
        .nonce = nonce,
        .base_fee_per_gas = base_fee_per_gas,
        .withdrawals_root = withdrawals_root,
        .blob_gas_used = blob_gas_used,
        .excess_blob_gas = excess_blob_gas,
        .parent_beacon_block_root = parent_beacon_block_root,
        .requests_hash = requests_hash,
        .block_access_list_hash = block_access_list_hash,
        .slot_number = slot_number};

    auto const result =
        static_validate_header<typename TestFixture::Trait>(header);
    if constexpr (TestFixture::Trait::eip_3675_active()) {
        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(result.error(), BlockError::InvalidNonce);
    }
    else {
        EXPECT_TRUE(result.has_value());
    }
}

TYPED_TEST(TraitsTest, native_transaction_activation)
{
    using T = typename TestFixture::Trait;
    auto const result =
        validate_native<T>(test::monad_transaction_from_vector());
    if constexpr (std::same_as<T, NativeTraits>) {
        EXPECT_TRUE(result.has_value());
    }
    else {
        expect_validation_error(result, TransactionError::TypeNotSupported);
        expect_validation_error(
            validate_native<T>(
                test::monad_transaction_from_vector("wide-fees")),
            TransactionError::TypeNotSupported);
        expect_validation_error(
            validate_native<T>(
                test::monad_transaction_from_vector("wide-chain-id")),
            TransactionError::TypeNotSupported);
    }
}

TYPED_TEST(TraitsTest, native_sender_activation)
{
    using T = typename TestFixture::Trait;
    auto const result = validate_native<T>(
        test::monad_transaction_from_vector("sender-transfer"));
    if constexpr (!T::monad_tx_active()) {
        expect_validation_error(result, TransactionError::TypeNotSupported);
    }
    else if constexpr (!T::flex_auth_active()) {
        expect_validation_error(result, TransactionError::FeatureNotActive);
    }
    else {
        EXPECT_TRUE(result.has_value());
    }
}

TYPED_TEST(TraitsTest, native_flex_auth_activation)
{
    using T = typename TestFixture::Trait;
    for (auto const &vector : test::monad_flex_vectors()) {
        SCOPED_TRACE(vector["name"].get<std::string>());
        auto const result = validate_native<T>(
            test::monad_flex_transaction(vector["name"].get<std::string>()));
        if constexpr (!T::monad_tx_active()) {
            expect_validation_error(result, TransactionError::TypeNotSupported);
        }
        else if constexpr (!T::flex_auth_active()) {
            expect_validation_error(result, TransactionError::FeatureNotActive);
        }
        else {
            EXPECT_TRUE(result.has_value());
        }
    }
}

TEST(MonadValidation, FlexAuthSchemeAndLengths)
{
    expect_validation_error(
        validate_native(test::monad_flex_transaction("inactive-scheme")),
        TransactionError::UnknownAuthScheme);
    expect_validation_error(
        validate_native(test::monad_flex_transaction("scheme-key-mismatch")),
        TransactionError::InvalidAuthLength);

    auto const tx = test::monad_flex_transaction();
    auto const changed = [&tx](auto const &change) {
        Transaction copy = tx;
        FlexAuth flex = *tx.flex_auth;
        change(flex);
        copy.flex_auth = FlexAuthBox{std::move(flex)};
        return copy;
    };
    for (uint8_t const scheme_id :
         std::initializer_list<uint8_t>{0x00, 0x03, 0x1f, 0x20, 0xff}) {
        expect_validation_error(
            validate_native(
                changed([=](FlexAuth &f) { f.scheme_id = scheme_id; })),
            TransactionError::UnknownAuthScheme);
    }
    for (Transaction const &bad : std::initializer_list<Transaction>{
             changed([](FlexAuth &f) { f.pp.pop_back(); }),
             changed([](FlexAuth &f) { f.pp.push_back(0); }),
             changed([](FlexAuth &f) { f.pp.resize(63); }),
             changed([](FlexAuth &f) { f.auth_data.pop_back(); }),
             changed([](FlexAuth &f) { f.auth_data.push_back(0); })}) {
        expect_validation_error(
            validate_native(bad), TransactionError::InvalidAuthLength);
    }

    // Authentication, not validation, rejects these. The zero ECDSA signature
    // of a flex transaction does not fail EIP-2.
    for (std::string_view const name :
         {"wrong-sender", "system-sender", "other-chain"}) {
        EXPECT_TRUE(
            validate_native(test::monad_flex_transaction(name)).has_value())
            << name;
    }
}

TEST(MonadValidation, NativeTypeAndChainId)
{
    auto tx = test::monad_transaction_from_vector();
    tx.type = static_cast<TransactionType>(0x41);
    expect_validation_error(
        validate_native(tx), TransactionError::TypeNotSupported);
    tx.type = TransactionType::monad;
    tx.sc.chain_id = 143;
    EXPECT_TRUE(validate_native(tx, 143).has_value());
    expect_validation_error(
        validate_native(tx), TransactionError::WrongChainId);
    tx.sc.chain_id.reset();
    expect_validation_error(
        validate_native(tx), TransactionError::WrongChainId);
}

TEST(MonadValidation, NativeFeeAndNonceBounds)
{
    auto tx = test::monad_transaction_from_vector();
    tx.max_fee_per_gas = (uint256_t{1} << 128) - 1;
    tx.max_priority_fee_per_gas = tx.max_fee_per_gas - 1;
    EXPECT_TRUE(validate_native(tx).has_value());
    tx.max_fee_per_gas = 100;
    tx.max_priority_fee_per_gas = 101;
    expect_validation_error(
        validate_native(tx), TransactionError::PriorityFeeGreaterThanMax);
    tx.max_priority_fee_per_gas = 1;
    tx.max_fee_per_gas = uint256_t{1} << 128;
    expect_validation_error(
        validate_native(tx), TransactionError::NativeQuantityOverflow);
    tx = test::monad_transaction_from_vector("max-nonce");
    expect_validation_error(
        validate_native(tx), TransactionError::NonceExceedsMax);
}

TEST(MonadValidation, NativeIntrinsicGasLimits)
{
    auto tx = test::monad_transaction_from_vector("access-list");
    EXPECT_TRUE(validate_native(tx).has_value());
    --tx.gas_limit;
    expect_validation_error(
        validate_native(tx), TransactionError::IntrinsicGasGreaterThanLimit);
    tx = test::monad_transaction_from_vector("creation");
    EXPECT_TRUE(validate_native(tx).has_value());
    tx = test::monad_transaction_from_vector();
    tx.data = byte_string(226, 0x01);
    tx.gas_limit = 30000;
    expect_validation_error(
        validate_native(tx), TransactionError::IntrinsicGasGreaterThanLimit);
}

TEST(MonadValidation, NativeBoundsDoNotChangeDecoderOrEthereumValidation)
{
    // The codec preserves quantities wider than the execution profile.
    auto tx = test::monad_transaction_from_vector("wide-fees");
    expect_validation_error(
        validate_native(tx), TransactionError::NativeQuantityOverflow);
    tx.type = TransactionType::eip1559;
    EXPECT_TRUE(validate_native(tx).has_value());

    tx = test::monad_transaction_from_vector();
    tx.max_priority_fee_per_gas = uint256_t{1} << 128;
    expect_validation_error(
        validate_native(tx), TransactionError::NativeQuantityOverflow);
    tx.max_priority_fee_per_gas = 1;
    tx.sc.chain_id = std::numeric_limits<uint64_t>::max();
    expect_validation_error(
        validate_native(tx), TransactionError::WrongChainId);
    tx.sc.chain_id = uint256_t{1} << 64;
    expect_validation_error(
        validate_native(tx), TransactionError::NativeQuantityOverflow);
    tx = test::monad_transaction_from_vector("wide-chain-id");
    expect_validation_error(
        validate_native(tx), TransactionError::NativeQuantityOverflow);
}
