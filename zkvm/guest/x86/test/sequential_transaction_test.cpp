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
#include <category/core/int.hpp>
#include <category/core/result.hpp>
#include <category/execution/ethereum/block_hash_buffer.hpp>
#include <category/execution/ethereum/chain/chain.hpp>
#include <category/execution/ethereum/chain/ethereum_mainnet.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/db/trie_db.hpp>
#include <category/execution/ethereum/db/util.hpp>
#include <category/execution/ethereum/execution_header.hpp>
#include <category/execution/ethereum/metrics/block_metrics.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/validate_transaction_error.hpp>
#include <category/mpt/db.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/vm.hpp>
#include <monad/test/traits_test.hpp>
#include <zkvm/guest/sequential_execute_transaction.hpp>

#include <gtest/gtest.h>

#include <boost/fiber/future/promise.hpp>

#include <cstdint>
#include <initializer_list>
#include <memory>
#include <variant>

using namespace monad;

namespace
{
    constexpr Address SENDER{0x1234};
    constexpr Address RECIPIENT{0x5678};
    constexpr uint64_t INITIAL_NONCE = 5;
    constexpr uint64_t INITIAL_BALANCE = 1'000'000;

    struct SequentialFixture
    {
        mpt::Db db{std::make_unique<InMemoryMachine>()};
        TrieDb trie_db{db};
        vm::VM vm{};
        BlockState block_state{trie_db, vm};

        SequentialFixture()
        {
            State state{block_state, Incarnation{0, 0}};
            state.add_to_balance(SENDER, INITIAL_BALANCE);
            state.set_nonce(SENDER, INITIAL_NONCE);
            block_state.merge(state);
        }

        template <Traits traits>
        Result<Receipt> execute(uint64_t const nonce, uint64_t const index = 0)
        {
            Transaction const tx{
                .sc = {.signature = {.r = 1, .s = 1}},
                .nonce = nonce,
                .max_fee_per_gas = 1,
                .gas_limit = 21'000,
                .value = 7,
                .to = RECIPIENT,
                .max_priority_fee_per_gas = 1,
            };
            EthereumMainnet const chain{};
            ExecutionHeader const header{
                BlockHeader{.number = 1, .base_fee_per_gas = 0}, chain};
            BlockHashBufferFinalized const hashes{};
            BlockMetrics metrics{};
            boost::fibers::promise<void> predecessor;
            auto previous = predecessor.get_future();
            predecessor.set_value();
            NoopCallTracer call_tracer{};
            trace::StateTracer state_tracer{std::monostate{}};
            ChainContext<traits> const context{};
            zkvm::SequentialExecuteTransaction<traits> executor{
                chain,
                index,
                tx,
                SENDER,
                {},
                header,
                hashes,
                block_state,
                metrics,
                previous,
                call_tracer,
                state_tracer,
                context,
                nullptr};
            return executor.execute_sequentially();
        }
    };
}

TYPED_TEST(EvmTraitsTest, sequential_rejects_incorrect_nonce_without_merging)
{
    using Trait = typename TestFixture::Trait;
    for (uint64_t const nonce : {INITIAL_NONCE - 1, INITIAL_NONCE + 1}) {
        SequentialFixture fixture;
        auto const result = fixture.execute<Trait>(nonce);
        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(result.error(), TransactionError::BadNonce);
        State probe{fixture.block_state, Incarnation{1, 2}};
        EXPECT_EQ(probe.get_nonce(SENDER), INITIAL_NONCE);
        EXPECT_EQ(probe.get_balance(SENDER), uint256_t{INITIAL_BALANCE});
        EXPECT_FALSE(probe.account_exists(RECIPIENT));
    }
}

TYPED_TEST(
    EvmTraitsTest, sequential_accepts_exact_nonce_and_requires_next_nonce)
{
    using Trait = typename TestFixture::Trait;
    SequentialFixture fixture;
    auto const first = fixture.execute<Trait>(INITIAL_NONCE);
    ASSERT_TRUE(first.has_value());
    EXPECT_EQ(first.value().status, 1u);
    EXPECT_EQ(first.value().gas_used, 21'000u);
    {
        State probe{fixture.block_state, Incarnation{1, 2}};
        EXPECT_EQ(probe.get_nonce(SENDER), INITIAL_NONCE + 1);
        EXPECT_EQ(
            probe.get_balance(SENDER), uint256_t{INITIAL_BALANCE - 21'007});
        EXPECT_EQ(probe.get_balance(RECIPIENT), uint256_t{7});
    }
    auto const stale = fixture.execute<Trait>(INITIAL_NONCE, 1);
    ASSERT_TRUE(stale.has_error());
    EXPECT_EQ(stale.error(), TransactionError::BadNonce);
    auto const next = fixture.execute<Trait>(INITIAL_NONCE + 1, 1);
    ASSERT_TRUE(next.has_value());
    EXPECT_EQ(next.value().status, 1u);
    State probe{fixture.block_state, Incarnation{1, 3}};
    EXPECT_EQ(probe.get_nonce(SENDER), INITIAL_NONCE + 2);
    EXPECT_EQ(probe.get_balance(SENDER), uint256_t{INITIAL_BALANCE - 42'014});
    EXPECT_EQ(probe.get_balance(RECIPIENT), uint256_t{14});
}
