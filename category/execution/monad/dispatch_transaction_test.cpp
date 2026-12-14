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
#include <category/core/int.hpp>
#include <category/core/keccak.hpp>
#include <category/core/result.hpp>
#include <category/execution/ethereum/block_hash_buffer.hpp>
#include <category/execution/ethereum/chain/chain.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/core/units.hpp>
#include <category/execution/ethereum/create_contract_address.hpp>
#include <category/execution/ethereum/metrics/block_metrics.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/test/monad_transaction_fixture.hpp>
#include <category/execution/ethereum/test/test_traits_state.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/validate_transaction_error.hpp>
#include <category/execution/monad/chain/monad_chain.hpp>
#include <category/execution/monad/chain/monad_devnet.hpp>
#include <category/execution/monad/dispatch_transaction.hpp>
#include <category/vm/evm/monad/revision.h>
#include <category/vm/evm/traits.hpp>

#include <ankerl/unordered_dense.h>

#include <boost/fiber/future/promise.hpp>

#include <gtest/gtest.h>

#include <cstdint>
#include <optional>
#include <string_view>
#include <variant>
#include <vector>

using namespace monad;

namespace
{
    constexpr auto SENDER = 0x7e5f4552091a69125d5dfcb7b8c2659029395bdf_address;
    constexpr auto RECIPIENT = 0xbeef_address;
    constexpr auto BENEFICIARY = 0xcafe_address;
    constexpr auto INITIAL_BALANCE = 20_ether;
    constexpr uint64_t INITIAL_NONCE = 7;
    constexpr auto BASE_FEE = 7_gwei;
    constexpr auto PRIORITY_FEE = 2_gwei;

    class MonadTransactionDispatchTest
        : public ::testing::Test
        , protected InMemoryStateTestBase
    {
    protected:
        void SetUp() override
        {
            state.add_to_balance(SENDER, INITIAL_BALANCE);
            state.set_nonce(SENDER, INITIAL_NONCE);
            block_state.merge(state);
        }

        template <monad_revision rev>
        Result<Receipt> dispatch(Transaction const &tx, Address const &sender)
        {
            using T = MonadTraits<rev>;
            std::vector<Address> const senders{sender};
            std::vector<std::vector<std::optional<Address>>> const authorities(
                1);
            ankerl::unordered_dense::segmented_set<Address> const ancestors;
            auto const current =
                combine_senders_and_authorities(senders, authorities);
            ChainContext<T> const context{
                .grandparent_senders_and_authorities = ancestors,
                .parent_senders_and_authorities = ancestors,
                .senders_and_authorities = current,
                .senders = senders,
                .authorities = authorities};
            BlockHeader const header{
                .number = 1,
                .beneficiary = BENEFICIARY,
                .base_fee_per_gas = BASE_FEE};
            BlockHashBufferFinalized const hashes;
            BlockMetrics metrics;
            NoopCallTracer call_tracer;
            trace::StateTracer state_tracer = std::monostate{};
            boost::fibers::promise<void> predecessor;
            auto prev = predecessor.get_future();
            predecessor.set_value();
            return dispatch_transaction<T>(
                MonadDevnet{},
                0,
                tx,
                sender,
                authorities.front(),
                header,
                hashes,
                block_state,
                metrics,
                prev,
                call_tracer,
                state_tracer,
                context,
                nullptr,
                false);
        }

        void expect_success(
            std::string_view fixture, Address const &destination,
            uint256_t const value, uint64_t const gas)
        {
            auto const tx = test::monad_transaction_from_vector(fixture);
            auto const sender = recover_sender(tx);
            ASSERT_EQ(sender, SENDER);
            auto const result = dispatch<MONAD_NEXT>(tx, *sender);
            ASSERT_TRUE(result.has_value()) << result.error().message().c_str();
            auto const &receipt = result.value();
            EXPECT_EQ(receipt.type, TransactionType::monad);
            EXPECT_EQ(receipt.status, 1u);
            EXPECT_EQ(receipt.gas_used, gas);
            EXPECT_TRUE(receipt.logs.empty());

            State post{block_state, Incarnation{1, 1}};
            EXPECT_EQ(post.get_nonce(SENDER), INITIAL_NONCE + 1);
            EXPECT_EQ(
                post.get_balance(SENDER),
                INITIAL_BALANCE - value - gas * (BASE_FEE + PRIORITY_FEE));
            EXPECT_EQ(post.get_balance(BENEFICIARY), gas * PRIORITY_FEE);
            EXPECT_EQ(post.get_balance(destination), value);
        }
    };
}

// A FLEX_AUTH transfer signed with OpenSSL, from an account funded like SENDER
class MonadFlexAuthDispatchTest : public MonadTransactionDispatchTest
{
protected:
    Address fund(Transaction const &tx)
    {
        auto const sender = recover_sender(tx);
        MONAD_ASSERT(sender.has_value());
        State funding{block_state, Incarnation{0, 0}};
        funding.add_to_balance(*sender, INITIAL_BALANCE);
        funding.set_nonce(*sender, INITIAL_NONCE);
        block_state.merge(funding);
        return *sender;
    }

    void expect_transfer(std::string_view const vector)
    {
        auto const tx = test::monad_flex_transaction(vector);
        ASSERT_TRUE(tx.to.has_value());
        auto const sender = fund(tx);
        auto const result = dispatch<MONAD_NEXT>(tx, sender);
        ASSERT_TRUE(result.has_value()) << result.error().message().c_str();
        EXPECT_EQ(result.value().status, 1u);
        // No authentication gas: the transfer costs what an ECDSA one does
        EXPECT_EQ(result.value().gas_used, 21'000);

        State post{block_state, Incarnation{1, 1}};
        EXPECT_EQ(post.get_nonce(sender), INITIAL_NONCE + 1);
        EXPECT_EQ(
            post.get_balance(sender),
            INITIAL_BALANCE - tx.value - 21'000 * (BASE_FEE + PRIORITY_FEE));
        EXPECT_EQ(post.get_balance(*tx.to), tx.value);
        EXPECT_EQ(post.get_balance(BENEFICIARY), 21'000 * PRIORITY_FEE);
    }
};

TEST_F(MonadFlexAuthDispatchTest, MlDsa65Transfer)
{
    expect_transfer("ml-dsa-65-transfer");
}

TEST_F(MonadFlexAuthDispatchTest, SlhDsaSha2128sTransfer)
{
    expect_transfer("slh-dsa-sha2-128s-transfer");
}

TEST_F(MonadFlexAuthDispatchTest, RejectedBeforeActivation)
{
    auto const tx = test::monad_flex_transaction("ml-dsa-65-transfer");
    auto const sender = fund(tx);
    auto const result = dispatch<MONAD_TEN>(tx, sender);
    ASSERT_TRUE(result.has_error());
    EXPECT_EQ(result.error(), TransactionError::TypeNotSupported);
    State post{block_state, Incarnation{1, 1}};
    EXPECT_EQ(post.get_nonce(sender), INITIAL_NONCE);
    EXPECT_EQ(post.get_balance(sender), INITIAL_BALANCE);
}

TEST_F(MonadTransactionDispatchTest, SignedTransfer)
{
    expect_success("execution-transfer", RECIPIENT, 1_ether, 21'000);
}

TEST_F(MonadTransactionDispatchTest, SignedContractCreation)
{
    auto const contract = create_contract_address(SENDER, INITIAL_NONCE);
    ASSERT_NO_FATAL_FAILURE(
        expect_success("execution-creation", contract, 2_ether, 100'000));
    State post{block_state, Incarnation{1, 1}};
    EXPECT_EQ(post.get_nonce(contract), 1u);
    EXPECT_EQ(
        post.get_code_hash(contract), to_bytes(keccak256(byte_string{0x00})));
}

TEST_F(MonadTransactionDispatchTest, RejectsSignedTransactionsBeforeActivation)
{
    for (std::string_view const fixture :
         {"execution-transfer", "execution-creation"}) {
        SCOPED_TRACE(fixture);
        auto const tx = test::monad_transaction_from_vector(fixture);
        auto const sender = recover_sender(tx);
        ASSERT_EQ(sender, SENDER);
        auto const result = dispatch<MONAD_TEN>(tx, *sender);
        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(result.error(), TransactionError::TypeNotSupported);
    }

    State post{block_state, Incarnation{1, 1}};
    EXPECT_EQ(post.get_nonce(SENDER), INITIAL_NONCE);
    EXPECT_EQ(post.get_balance(SENDER), INITIAL_BALANCE);
    EXPECT_EQ(post.get_balance(BENEFICIARY), 0);
    EXPECT_FALSE(post.account_exists(RECIPIENT));
    EXPECT_FALSE(
        post.account_exists(create_contract_address(SENDER, INITIAL_NONCE)));
}
