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
#include <category/core/bytes.hpp>
#include <category/core/fiber/priority_pool.hpp>
#include <category/core/int.hpp>
#include <category/core/keccak.hpp>
#include <category/execution/domain/derive_domain_block.hpp>
#include <category/execution/domain/execute_domain_block.hpp>
#include <category/execution/domain/spoke.hpp>
#include <category/execution/domain/system_transaction.hpp>
#include <category/execution/ethereum/block_hash_buffer.hpp>
#include <category/execution/ethereum/block_hash_history.hpp>
#include <category/execution/ethereum/chain/genesis_state.hpp>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/create_contract_address.hpp>
#include <category/execution/ethereum/db/test/commit_simple.hpp>
#include <category/execution/ethereum/db/trie_db.hpp>
#include <category/execution/ethereum/db/util.hpp>
#include <category/execution/ethereum/process_requests.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state2/state_deltas.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/transaction_gas.hpp>
#include <category/execution/monad/chain/monad_chain.hpp>
#include <category/execution/monad/reserve_balance/reserve_balance_contract.hpp>
#include <category/execution/monad/staking/util/constants.hpp>
#include <category/mpt/db.hpp>
#include <category/vm/code.hpp>
#include <category/vm/evm/monad/revision.h>
#include <category/vm/evm/traits.hpp>
#include <category/vm/vm.hpp>

#include <gtest/gtest.h>

#include <algorithm>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <vector>

using namespace monad;
using namespace monad::domain;
using namespace monad::test;

namespace
{
    using traits = MonadTraits<MONAD_TEN>;

    constexpr uint64_t NETWORK_CHAIN_ID = 20143;
    constexpr uint64_t DOMAIN = 0x114eaf;
    constexpr uint64_t NUMBER = 5;
    constexpr uint64_t TIMESTAMP = 1'000;
    Address const SENDER{0x5e};
    Address const COUNTER{0xc0};
    Address const ENV{0xe0};
    Address const HUB{0xab};
    Address const DENYING_POLICY{0xa0};

    // Increments slot 1.
    byte_string const COUNTER_CODE{
        0x60, 0x01, 0x54, 0x60, 0x01, 0x01, 0x60, 0x01, 0x55, 0x00};
    // Returns COUNTER_CODE.
    byte_string const COUNTER_INITCODE =
        byte_string{
            0x60,
            0x0a,
            0x60,
            0x0c,
            0x60,
            0x00,
            0x39,
            0x60,
            0x0a,
            0x60,
            0x00,
            0xf3} +
        COUNTER_CODE;
    // Stores CHAINID, NUMBER, COINBASE, BASEFEE, BLOCKHASH(NUMBER - 1) and
    // TIMESTAMP in slots 0 to 5.
    byte_string const ENV_CODE{0x46, 0x60, 0x00, 0x55, 0x43, 0x60, 0x01, 0x55,
                               0x41, 0x60, 0x02, 0x55, 0x48, 0x60, 0x03, 0x55,
                               0x60, 0x01, 0x43, 0x03, 0x40, 0x60, 0x04, 0x55,
                               0x42, 0x60, 0x05, 0x55, 0x00};

    // canCall returns false.
    byte_string const DENYING_POLICY_CODE{
        0x5f, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3};

    struct TestL1Chain final : MonadChain
    {
        uint256_t get_chain_id() const override
        {
            return NETWORK_CHAIN_ID;
        }

        monad_revision get_monad_revision(uint64_t) const override
        {
            return traits::monad_rev();
        }

        GenesisState get_genesis_state() const override
        {
            return GenesisState{};
        }
    };

    Transaction transaction(
        uint64_t const nonce, std::optional<Address> const to,
        byte_string data = {}, uint256_t const value = 0)
    {
        return Transaction{
            .sc = {.signature = {.r = 1, .s = 1}, .chain_id = DOMAIN},
            .nonce = nonce,
            .max_fee_per_gas = DOMAIN_GAS_PRICE,
            .gas_limit = 200'000,
            .value = value,
            .to = to,
            .data = std::move(data)};
    }

    struct ExecuteDomainBlockTest : public ::testing::Test
    {
        mpt::Db db{std::make_unique<MonadInMemoryMachine>()};
        TrieDb tdb{db};
        vm::VM vm;
        fiber::PriorityPool pool{1, 1};
        TestL1Chain l1_chain;
        BlockHashBufferFinalized block_hashes;

        ExecuteDomainBlockTest()
        {
            auto const account = [](byte_string const &code) {
                return StateDelta{
                    .account = {
                        std::nullopt,
                        Account{.code_hash = to_bytes(keccak256(code))}}};
            };
            // The domain's state holds its spoke, as from its genesis.
            auto const spoke_code =
                domain_spoke_code(DOMAIN, NETWORK_CHAIN_ID, HUB);
            commit_simple(
                tdb,
                StateDeltas{
                    {COUNTER, account(COUNTER_CODE)},
                    {ENV, account(ENV_CODE)},
                    {DOMAIN_SPOKE, account(spoke_code)},
                    {DENYING_POLICY, account(DENYING_POLICY_CODE)}},
                Code{
                    {to_bytes(keccak256(COUNTER_CODE)),
                     vm::make_shared_intercode(COUNTER_CODE)},
                    {to_bytes(keccak256(ENV_CODE)),
                     vm::make_shared_intercode(ENV_CODE)},
                    {to_bytes(keccak256(spoke_code)),
                     vm::make_shared_intercode(spoke_code)},
                    {to_bytes(keccak256(DENYING_POLICY_CODE)),
                     vm::make_shared_intercode(DENYING_POLICY_CODE)}},
                bytes32_t{1},
                BlockHeader{.number = 0});
            for (uint64_t n = 0; n < NUMBER; ++n) {
                block_hashes.set(n, bytes32_t{0x100 + n});
            }
        }

        // Executes a domain block with these transactions against the
        // committed state, returning its receipts and leaving its state in
        // `block_state`.
        std::vector<Receipt> execute(
            BlockState &block_state, std::vector<Transaction> transactions,
            std::vector<Address> senders)
        {
            DerivedDomainBlock const derived{
                .number = NUMBER,
                .timestamp = TIMESTAMP,
                .prev_randao = bytes32_t{7},
                .transactions = std::move(transactions),
                .senders = std::move(senders)};
            auto const header = domain_execution_inputs<traits>(
                derived, block_hashes.get(NUMBER - 1));
            auto receipts = execute_domain_block<traits>(
                DomainChain{l1_chain, DOMAIN},
                derived,
                header,
                block_state,
                block_hashes,
                pool);
            EXPECT_TRUE(receipts.has_value());
            return std::move(receipts).value();
        }
    };

    bytes32_t
    read_storage(State &state, Address const &address, bytes32_t const &key)
    {
        // State reads storage only of an account it has loaded.
        EXPECT_TRUE(state.account_exists(address));
        return state.get_storage(address, key);
    }

    std::vector<uint64_t> statuses(std::vector<Receipt> const &receipts)
    {
        std::vector<uint64_t> result;
        result.reserve(receipts.size());
        for (auto const &receipt : receipts) {
            result.push_back(receipt.status);
        }
        return result;
    }
}

TEST_F(ExecuteDomainBlockTest, transactions_pay_no_gas)
{
    BlockState block_state{tdb, vm};
    auto const receipts = execute(
        block_state,
        {transaction(0, COUNTER),
         // A second transaction from the same sender in the block.
         transaction(1, COUNTER),
         // Bad nonce: skipped.
         transaction(1, COUNTER),
         // Carries value: skipped.
         transaction(2, COUNTER, {}, 1),
         transaction(2, std::nullopt, COUNTER_INITCODE)},
        std::vector(5, SENDER));

    EXPECT_EQ(statuses(receipts), (std::vector<uint64_t>{1, 1, 0, 0, 1}));
    // gas_used is cumulative, and a skipped transaction uses none.
    EXPECT_GT(receipts[0].gas_used, 0);
    EXPECT_GT(receipts[1].gas_used, receipts[0].gas_used);
    EXPECT_EQ(receipts[2].gas_used, receipts[1].gas_used);
    EXPECT_EQ(receipts[3].gas_used, receipts[1].gas_used);
    EXPECT_GT(receipts[4].gas_used, receipts[1].gas_used);

    State state{block_state, Incarnation{NUMBER + 1, 0}};
    EXPECT_EQ(state.get_nonce(SENDER), 3);
    EXPECT_EQ(state.get_balance(SENDER), 0);
    EXPECT_FALSE(state.account_exists(Address{}));
    EXPECT_EQ(read_storage(state, COUNTER, bytes32_t{1}), bytes32_t{2});
    auto const created = create_contract_address(SENDER, 2);
    EXPECT_EQ(state.get_code_hash(created), to_bytes(keccak256(COUNTER_CODE)));
}

TEST_F(ExecuteDomainBlockTest, deliveries_keep_the_relayer_nonce)
{
    BlockState block_state{tdb, vm};
    auto const delivery = [](uint64_t const message_nonce) {
        return make_domain_system_transaction(
            DOMAIN,
            COUNTER,
            DOMAIN_GAS_PRICE,
            100'000,
            NETWORK_CHAIN_ID,
            Address{0xf0},
            Address{0xf1},
            byte_string{0x01, 0x02},
            message_nonce);
    };
    auto const receipts = execute(
        block_state,
        {transaction(0, COUNTER), delivery(7), delivery(8)},
        {SENDER, DOMAIN_SYSTEM_RELAYER, DOMAIN_SYSTEM_RELAYER});

    EXPECT_EQ(statuses(receipts), (std::vector<uint64_t>{1, 1, 1}));
    State state{block_state, Incarnation{NUMBER + 1, 0}};
    EXPECT_EQ(read_storage(state, COUNTER, bytes32_t{1}), bytes32_t{3});
    EXPECT_FALSE(state.account_exists(DOMAIN_SYSTEM_RELAYER));
}

TEST_F(ExecuteDomainBlockTest, block_environment_is_the_domain_block)
{
    BlockState block_state{tdb, vm};
    auto const receipts = execute(block_state, {transaction(0, ENV)}, {SENDER});
    ASSERT_EQ(statuses(receipts), std::vector<uint64_t>{1});

    State state{block_state, Incarnation{NUMBER + 1, 0}};
    auto const slot = [&](uint64_t const n) {
        return read_storage(state, ENV, bytes32_t{n});
    };
    EXPECT_EQ(slot(0), bytes32_t{DOMAIN});
    EXPECT_EQ(slot(1), bytes32_t{NUMBER});
    EXPECT_EQ(slot(2), bytes32_t{});
    EXPECT_EQ(slot(3), bytes32_t{static_cast<uint64_t>(DOMAIN_GAS_PRICE)});
    EXPECT_EQ(slot(4), bytes32_t{0x100 + NUMBER - 1});
    EXPECT_EQ(slot(5), bytes32_t{TIMESTAMP});
}

TEST_F(ExecuteDomainBlockTest, parent_hash_is_kept_in_state)
{
    BlockState block_state{tdb, vm};
    // A block without transactions stores it too.
    execute(block_state, {}, {});

    State state{block_state, Incarnation{NUMBER + 1, 0}};
    EXPECT_EQ(
        read_storage(
            state,
            BLOCK_HISTORY_ADDRESS,
            bytes32_t{(NUMBER - 1) % BLOCK_HISTORY_LENGTH}),
        bytes32_t{0x100 + NUMBER - 1});
}

TEST_F(ExecuteDomainBlockTest, call_frames_are_checked_against_the_spoke)
{
    BlockState block_state{tdb, vm};
    {
        // The spoke names the counter's policy in accessPolicies, its fourth
        // storage variable.
        byte_string key(64, 0);
        std::ranges::copy(COUNTER.bytes, key.begin() + 12);
        key[63] = 3;
        bytes32_t policy{};
        std::ranges::copy(DENYING_POLICY.bytes, policy.bytes + 12);
        State state{block_state, Incarnation{NUMBER, 0}};
        EXPECT_TRUE(state.account_exists(DOMAIN_SPOKE));
        state.set_storage(DOMAIN_SPOKE, to_bytes(keccak256(key)), policy);
        ASSERT_TRUE(block_state.can_merge(state));
        block_state.merge(state);
    }

    auto const receipts = execute(
        block_state,
        {transaction(0, COUNTER), transaction(1, ENV)},
        {SENDER, SENDER});

    EXPECT_EQ(statuses(receipts), (std::vector<uint64_t>{0, 1}));
    State state{block_state, Incarnation{NUMBER + 1, 0}};
    EXPECT_EQ(read_storage(state, COUNTER, bytes32_t{1}), bytes32_t{});
}

TEST_F(ExecuteDomainBlockTest, monad_precompiles_are_off)
{
    BlockState block_state{tdb, vm};
    // On the L1 these calls reach the staking and reserve balance contracts
    // and revert on the unknown selector; on a domain the addresses are
    // empty accounts.
    auto const receipts = execute(
        block_state,
        {transaction(0, staking::STAKING_CA, {0xde, 0xad, 0xbe, 0xef}),
         transaction(1, RESERVE_BALANCE_CA, {0xde, 0xad, 0xbe, 0xef})},
        {SENDER, SENDER});
    EXPECT_EQ(statuses(receipts), (std::vector<uint64_t>{1, 1}));
}

TEST_F(ExecuteDomainBlockTest, monad_precompile_addresses_are_cold)
{
    BlockState block_state{tdb, vm};
    // A creation whose initcode reads the balance of an address (PUSH20,
    // BALANCE, POP, STOP), with gas for a warm read but not for a cold one.
    auto const read_balance = [](uint64_t const nonce, Address const &address) {
        auto tx = transaction(
            nonce,
            std::nullopt,
            byte_string{0x73} +
                byte_string{address.bytes, sizeof(address.bytes)} +
                byte_string{0x31, 0x50, 0x00});
        tx.gas_limit = intrinsic_gas<traits>(tx) + 1'000;
        return tx;
    };
    static_assert(traits::cold_account_cost() > 1'000);
    // The ecrecover precompile is warm; the Monad precompile addresses are
    // ordinary accounts on a domain, so their first access is cold.
    auto const receipts = execute(
        block_state,
        {read_balance(0, Address{0x01}),
         read_balance(1, staking::STAKING_CA),
         read_balance(2, RESERVE_BALANCE_CA)},
        {SENDER, SENDER, SENDER});
    EXPECT_EQ(statuses(receipts), (std::vector<uint64_t>{1, 0, 0}));
}

TEST(DomainExecutionInputs, follow_the_derived_block_and_the_revision)
{
    DerivedDomainBlock const block{
        .number = NUMBER,
        .l1_block_number = 100,
        .timestamp = TIMESTAMP,
        .prev_randao = bytes32_t{7},
        .slot_number = 3};

    // Cancun's fields.
    auto const header =
        domain_execution_inputs<MonadTraits<MONAD_ZERO>>(block, bytes32_t{9});
    EXPECT_EQ(header.parent_hash, bytes32_t{9});
    EXPECT_EQ(header.number, NUMBER);
    EXPECT_EQ(header.timestamp, TIMESTAMP);
    EXPECT_EQ(header.prev_randao, bytes32_t{7});
    EXPECT_EQ(header.gas_limit, DOMAIN_BLOCK_GAS_LIMIT);
    EXPECT_EQ(header.base_fee_per_gas, DOMAIN_GAS_PRICE);
    EXPECT_EQ(header.beneficiary, Address{});
    EXPECT_EQ(header.withdrawals_root, NULL_ROOT);
    EXPECT_EQ(header.blob_gas_used, 0);
    EXPECT_EQ(header.excess_blob_gas, 0);
    EXPECT_EQ(header.parent_beacon_block_root, bytes32_t{});
    EXPECT_EQ(header.requests_hash, std::nullopt);
    EXPECT_EQ(header.block_access_list_hash, std::nullopt);
    EXPECT_EQ(header.slot_number, std::nullopt);

    // Amsterdam's.
    auto const next =
        domain_execution_inputs<MonadTraits<MONAD_NEXT_AMSTERDAM>>(
            block, bytes32_t{9});
    EXPECT_EQ(next.requests_hash, compute_requests_hash({}));
    EXPECT_EQ(next.block_access_list_hash, bytes32_t{});
    EXPECT_EQ(next.slot_number, 3);
}

TEST(DomainChainRevision, is_never_a_stable_revision)
{
    struct L1 final : MonadChain
    {
        monad_revision revision;

        explicit L1(monad_revision const revision)
            : revision{revision}
        {
        }

        uint256_t get_chain_id() const override
        {
            return NETWORK_CHAIN_ID;
        }

        monad_revision get_monad_revision(uint64_t) const override
        {
            return revision;
        }

        GenesisState get_genesis_state() const override
        {
            return GenesisState{};
        }
    };

    for (auto const &[l1_revision, expected] :
         {std::pair{MONAD_NINE, MONAD_NEXT},
          std::pair{MONAD_TEN, MONAD_NEXT},
          std::pair{MONAD_NEXT, MONAD_NEXT},
          std::pair{MONAD_NEXT_AMSTERDAM, MONAD_NEXT_AMSTERDAM}}) {
        L1 const l1{l1_revision};
        DomainChain const domain{l1, DOMAIN};
        EXPECT_EQ(domain.get_monad_revision(0), expected);
    }
}
