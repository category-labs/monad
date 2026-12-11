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
#include <category/execution/domain/chain_id.hpp>
#include <category/execution/domain/code_access.hpp>
#include <category/execution/domain/derive_domain_block.hpp>
#include <category/execution/domain/domain_block.hpp>
#include <category/execution/domain/execute_domain_block.hpp>
#include <category/execution/domain/spoke.hpp>
#include <category/execution/ethereum/block_hash_buffer.hpp>
#include <category/execution/ethereum/chain/genesis_state.hpp>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/db/test/commit_simple.hpp>
#include <category/execution/ethereum/db/trie_db.hpp>
#include <category/execution/ethereum/db/util.hpp>
#include <category/execution/ethereum/execute_block.hpp>
#include <category/execution/ethereum/execution_modalities.hpp>
#include <category/execution/ethereum/metrics/block_metrics.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state2/state_deltas.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/types/incarnation.hpp>
#include <category/execution/monad/chain/monad_chain.hpp>
#include <category/mpt/db.hpp>
#include <category/vm/code.hpp>
#include <category/vm/evm/monad/revision.h>
#include <category/vm/evm/traits.hpp>
#include <category/vm/vm.hpp>

#include <ankerl/unordered_dense.h>

#include <gtest/gtest.h>

#include <algorithm>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

using namespace monad;
using namespace monad::domain;
using namespace monad::test;

namespace
{
    using traits = MonadTraits<MONAD_TEN>;

    constexpr uint64_t DOMAIN = 0x114eaf;
    constexpr uint64_t NUMBER = 5;
    Address const HUB{0xab};
    // The account the policy admits, and one it does not.
    Address const MEMBER{0x5e};
    Address const STRANGER{0x5f};
    // Contracts with the counter's code: one without a policy, one whose
    // policy admits MEMBER, and one whose policy makes a call.
    Address const OPEN{0xc0};
    Address const GUARDED{0xc1};
    Address const BADLY_GUARDED{0xc2};
    Address const POLICY{0xa0};
    Address const CALLING_POLICY{0xa1};
    Address const FORWARDER{0xf0};
    Address const GAUGE{0xf1};
    Address const DELEGATOR{0xf2};
    Address const HALTER{0xf3};

    // Increments slot 1.
    byte_string const COUNTER_CODE{
        0x60, 0x01, 0x54, 0x60, 0x01, 0x01, 0x60, 0x01, 0x55, 0x00};
    // canCall returns whether the caller is the account in slot 0.
    byte_string const POLICY_CODE{
        0x60, 0x04, 0x35, 0x5f, 0x54, 0x14, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3};
    // canCall calls the identity precompile and returns true.
    byte_string const CALLING_POLICY_CODE{
        0x5f,
        0x5f,
        0x5f,
        0x5f,
        0x60,
        0x04,
        0x5a,
        0xfa,
        0x50,
        0x60,
        0x01,
        0x5f,
        0x52,
        0x60,
        0x20,
        0x5f,
        0xf3};
    // Calls the address in its calldata with all its gas, ignores the outcome
    // and stores 7 in slot 2.
    byte_string const FORWARDER_CODE{
        0x5f,
        0x5f,
        0x5f,
        0x5f,
        0x5f,
        0x5f,
        0x35,
        0x5a,
        0xf1,
        0x50,
        0x60,
        0x07,
        0x60,
        0x02,
        0x55,
        0x00};

    // Runs the code of the address in its calldata as its own, with all its
    // gas, and ignores the outcome.
    byte_string const DELEGATOR_CODE{
        0x5f, 0x5f, 0x5f, 0x5f, 0x5f, 0x35, 0x5a, 0xf4, 0x50, 0x00};

    // Stores the gas it starts with in slot 0.
    byte_string const GAUGE_CODE{0x5a, 0x5f, 0x55, 0x00};

    // Initcode that calls `target` with all its gas, ignores the outcome and
    // deploys no code.
    byte_string calling_initcode(Address const &target)
    {
        return byte_string{0x5f, 0x5f, 0x5f, 0x5f, 0x5f, 0x73} +
               byte_string{target.bytes, sizeof(target.bytes)} +
               byte_string{0x5a, 0xf1, 0x00};
    }

    // Calls `target` with all its gas and then halts on an invalid opcode.
    byte_string halting_code(Address const &target)
    {
        return byte_string{0x5f, 0x5f, 0x5f, 0x5f, 0x5f, 0x73} +
               byte_string{target.bytes, sizeof(target.bytes)} +
               byte_string{0x5a, 0xf1, 0xfe};
    }

    byte_string word(Address const &address)
    {
        byte_string result(32, 0);
        std::copy_n(address.bytes, sizeof(address.bytes), result.data() + 12);
        return result;
    }

    // The slot of DomainSpoke's accessPolicies[target]: the mapping is the
    // contract's fourth storage variable.
    bytes32_t access_policy_slot(Address const &target)
    {
        byte_string encoded = word(target);
        encoded.resize(64, 0);
        encoded[63] = 3;
        return to_bytes(keccak256(encoded));
    }

    struct TestL1Chain final : MonadChain
    {
        uint256_t get_chain_id() const override
        {
            return DOMAIN & NETWORK_CHAIN_ID_MASK;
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
        std::optional<Address> const to, byte_string data = {},
        uint64_t const gas_limit = 300'000, uint64_t const nonce = 0)
    {
        return Transaction{
            .sc = {.signature = {.r = 1, .s = 1}, .chain_id = DOMAIN},
            .nonce = nonce,
            .max_fee_per_gas = DOMAIN_GAS_PRICE,
            .gas_limit = gas_limit,
            .to = to,
            .data = std::move(data)};
    }

    struct DomainAccessCheckTest : public ::testing::Test
    {
        mpt::Db db{std::make_unique<MonadInMemoryMachine>()};
        TrieDb tdb{db};
        vm::VM vm;
        fiber::PriorityPool pool{1, 1};
        TestL1Chain l1_chain;
        BlockHashBufferFinalized block_hashes;
        BlockState block_state{tdb, vm};

        DomainAccessCheckTest()
        {
            StateDeltas accounts;
            Code code;
            auto const add = [&](Address const &address,
                                 byte_string const &bytes) {
                auto const hash = to_bytes(keccak256(bytes));
                accounts.emplace(
                    address,
                    StateDelta{
                        .account = {std::nullopt, Account{.code_hash = hash}}});
                code.emplace(hash, vm::make_shared_intercode(bytes));
            };
            add(DOMAIN_SPOKE,
                domain_spoke_code(DOMAIN, DOMAIN & NETWORK_CHAIN_ID_MASK, HUB));
            add(OPEN, COUNTER_CODE);
            add(GUARDED, COUNTER_CODE);
            add(BADLY_GUARDED, COUNTER_CODE);
            add(POLICY, POLICY_CODE);
            add(CALLING_POLICY, CALLING_POLICY_CODE);
            add(FORWARDER, FORWARDER_CODE);
            add(GAUGE, GAUGE_CODE);
            add(DELEGATOR, DELEGATOR_CODE);
            add(HALTER, halting_code(GUARDED));
            // Only the public chain charges STRANGER for gas.
            accounts.emplace(
                STRANGER,
                StateDelta{
                    .account = {
                        std::nullopt,
                        Account{.balance = 1000000000000000000000_u256}}});
            commit_simple(
                tdb, accounts, code, bytes32_t{1}, BlockHeader{.number = 0});
            for (uint64_t n = 0; n < NUMBER; ++n) {
                block_hashes.set(n, bytes32_t{0x100 + n});
            }

            // The spoke names the policies, and POLICY admits MEMBER.
            State state{block_state, Incarnation{NUMBER, 0}};
            auto const set = [&](Address const &address,
                                 bytes32_t const &key,
                                 Address const &value) {
                EXPECT_TRUE(state.account_exists(address));
                state.set_storage(address, key, to_bytes(word(value)));
            };
            set(DOMAIN_SPOKE, access_policy_slot(GUARDED), POLICY);
            set(DOMAIN_SPOKE,
                access_policy_slot(BADLY_GUARDED),
                CALLING_POLICY);
            set(POLICY, bytes32_t{}, MEMBER);
            EXPECT_TRUE(block_state.can_merge(state));
            block_state.merge(state);
        }

        // Executes a block of one transaction from `sender` by the rules of
        // `chain_kind`, and returns the transaction's receipt. Only a private
        // domain's call frames are checked against the spoke.
        Receipt execute(
            Address const &sender, Transaction const &tx,
            ChainKind const chain_kind = ChainKind::PrivateDomain)
        {
            DerivedDomainBlock const derived{
                .number = NUMBER,
                .timestamp = 1'000,
                .prev_randao = bytes32_t{7},
                .transactions = {tx},
                .senders = {sender}};
            auto const header = domain_execution_inputs<traits>(
                derived, block_hashes.get(NUMBER - 1));
            DomainChain const chain{l1_chain, DOMAIN};

            auto const authorities =
                recover_authorities(derived.transactions, pool);
            auto const senders_and_authorities =
                combine_senders_and_authorities(derived.senders, authorities);
            ankerl::unordered_dense::segmented_set<Address> const none;
            ChainContext<traits> const chain_ctx{
                .grandparent_senders_and_authorities = none,
                .parent_senders_and_authorities = none,
                .senders_and_authorities = senders_and_authorities,
                .senders = derived.senders,
                .authorities = authorities,
                .mode = LiveExecution{chain_kind}};
            std::vector<std::unique_ptr<CallTracerBase>> call_tracers;
            call_tracers.push_back(std::make_unique<NoopCallTracer>());
            std::vector<std::unique_ptr<trace::StateTracer>> state_tracers;
            state_tracers.push_back(
                std::make_unique<trace::StateTracer>(std::monostate{}));
            BlockMetrics block_metrics;
            auto receipts = execute_block_transactions<traits>(
                chain,
                header,
                derived.transactions,
                derived.senders,
                authorities,
                block_state,
                block_hashes,
                pool.fiber_group(),
                block_metrics,
                call_tracers,
                state_tracers,
                chain_ctx,
                nullptr,
                false);
            EXPECT_TRUE(receipts.has_value());
            EXPECT_EQ(receipts.value().size(), 1);
            return std::move(receipts.value()[0]);
        }

        void set_code(Address const &address, byte_string const &bytes)
        {
            State state{block_state, Incarnation{NUMBER, 0}};
            if (!state.account_exists(address)) {
                state.create_contract(address);
            }
            state.set_code(address, bytes);
            EXPECT_TRUE(block_state.can_merge(state));
            block_state.merge(state);
        }

        void set_storage_slot(
            Address const &address, bytes32_t const &key,
            bytes32_t const &value)
        {
            State state{block_state, Incarnation{NUMBER, 0}};
            EXPECT_TRUE(state.account_exists(address));
            state.set_storage(address, key, value);
            EXPECT_TRUE(block_state.can_merge(state));
            block_state.merge(state);
        }

        bytes32_t storage(Address const &address, uint64_t const slot)
        {
            State state{block_state, Incarnation{NUMBER + 1, 0}};
            // State reads storage only of an account it has loaded.
            EXPECT_TRUE(state.account_exists(address));
            return state.get_storage(address, bytes32_t{slot});
        }
    };
}

TEST_F(DomainAccessCheckTest, contract_without_a_policy_admits_everyone)
{
    auto const receipt = execute(STRANGER, transaction(OPEN));

    EXPECT_EQ(receipt.status, 1);
    EXPECT_EQ(storage(OPEN, 1), bytes32_t{1});
}

TEST_F(DomainAccessCheckTest, frame_pays_for_its_check)
{
    auto const gas = [this] {
        return static_cast<uint64_t>(
            load_be<uint256_t>(storage(GAUGE, 0).bytes));
    };

    EXPECT_EQ(
        execute(STRANGER, transaction(GAUGE), ChainKind::Public).status, 1);
    auto const unchecked = gas();
    EXPECT_EQ(execute(MEMBER, transaction(GAUGE)).status, 1);
    auto const checked = gas();

    EXPECT_LT(checked, unchecked);
    // The check may use at most 50,000 gas.
    EXPECT_GE(checked + 50'000, unchecked);
}

TEST_F(DomainAccessCheckTest, policy_admits_whom_it_names)
{
    auto const receipt = execute(MEMBER, transaction(GUARDED));

    EXPECT_EQ(receipt.status, 1);
    EXPECT_EQ(storage(GUARDED, 1), bytes32_t{1});
}

TEST_F(DomainAccessCheckTest, policy_denies_everyone_else)
{
    auto const receipt = execute(STRANGER, transaction(GUARDED));

    EXPECT_EQ(receipt.status, 0);
    EXPECT_EQ(storage(GUARDED, 1), bytes32_t{});
}

TEST_F(DomainAccessCheckTest, no_frame_is_checked_on_the_public_chain)
{
    auto const receipt =
        execute(STRANGER, transaction(GUARDED), ChainKind::Public);

    EXPECT_EQ(receipt.status, 1);
    EXPECT_EQ(storage(GUARDED, 1), bytes32_t{1});
}

TEST_F(DomainAccessCheckTest, inner_frames_are_checked)
{
    auto const receipt = execute(STRANGER, transaction(FORWARDER, word(OPEN)));

    EXPECT_EQ(receipt.status, 1);
    EXPECT_EQ(storage(OPEN, 1), bytes32_t{1});
    EXPECT_EQ(storage(FORWARDER, 2), bytes32_t{7});
}

// The forwarder ignores that its call failed, and the transaction reverts all
// the same.
TEST_F(DomainAccessCheckTest, denied_frame_reverts_the_transaction)
{
    // The policy sees the forwarder as the caller, which it does not admit.
    auto const receipt = execute(MEMBER, transaction(FORWARDER, word(GUARDED)));

    EXPECT_EQ(receipt.status, 0);
    EXPECT_EQ(storage(GUARDED, 1), bytes32_t{});
    EXPECT_EQ(storage(FORWARDER, 2), bytes32_t{});
}

// The delegator has no policy, and borrowing a contract's code via
// DELEGATECALL is governed by DomainSpoke's code-access table keyed on the
// borrowing context (`DELEGATOR`), not on `msg.sender`.
TEST_F(DomainAccessCheckTest, frame_is_checked_against_the_code_it_runs)
{
    // OPEN has no policy, so its code is public by default.
    auto const open = execute(STRANGER, transaction(DELEGATOR, word(OPEN)));
    EXPECT_EQ(open.status, 1);
    EXPECT_EQ(storage(DELEGATOR, 1), bytes32_t{1});

    // GUARDED has a policy, so its code is private by default: neither
    // STRANGER nor MEMBER may run GUARDED's code in DELEGATOR's context unless
    // DELEGATOR is authorized in codeReaders[GUARDED].
    auto const denied_stranger =
        execute(STRANGER, transaction(DELEGATOR, word(GUARDED), 300'000, 1));
    EXPECT_EQ(denied_stranger.status, 0);
    EXPECT_EQ(storage(DELEGATOR, 1), bytes32_t{1});

    auto const denied_member =
        execute(MEMBER, transaction(DELEGATOR, word(GUARDED)));
    EXPECT_EQ(denied_member.status, 0);
    EXPECT_EQ(storage(DELEGATOR, 1), bytes32_t{1});

    // Authorizing DELEGATOR in codeReaders[GUARDED][DELEGATOR] lets DELEGATOR
    // borrow GUARDED's code.
    set_storage_slot(
        DOMAIN_SPOKE,
        spoke_nested_mapping_slot(
            GUARDED, DELEGATOR, DOMAIN_SPOKE_CODE_READERS_SLOT),
        bytes32_t{1});
    auto const admitted =
        execute(MEMBER, transaction(DELEGATOR, word(GUARDED), 300'000, 1));
    EXPECT_EQ(admitted.status, 1);
    EXPECT_EQ(storage(DELEGATOR, 1), bytes32_t{2});
    EXPECT_EQ(storage(GUARDED, 1), bytes32_t{});
}

// The compiler may halt the frame before it makes the denied call, so the
// denial must not outlive the frame.
TEST_F(DomainAccessCheckTest, exceptional_halt_forgets_the_denials_within_it)
{
    // The policy sees the halter as the caller, which it does not admit. The
    // forwarder keeps a 64th of its gas, which must cover its store.
    auto const receipt =
        execute(MEMBER, transaction(FORWARDER, word(HALTER), 5'000'000));

    EXPECT_EQ(receipt.status, 1);
    EXPECT_EQ(storage(GUARDED, 1), bytes32_t{});
    EXPECT_EQ(storage(FORWARDER, 2), bytes32_t{7});
}

TEST_F(DomainAccessCheckTest, denied_frame_reverts_a_creation)
{
    auto const admitted =
        execute(STRANGER, transaction(std::nullopt, calling_initcode(OPEN)));
    auto const denied =
        execute(MEMBER, transaction(std::nullopt, calling_initcode(GUARDED)));

    EXPECT_EQ(admitted.status, 1);
    EXPECT_EQ(storage(OPEN, 1), bytes32_t{1});
    EXPECT_EQ(denied.status, 0);
    EXPECT_EQ(storage(GUARDED, 1), bytes32_t{});
}

TEST_F(DomainAccessCheckTest, policy_may_call_nothing)
{
    auto const receipt = execute(MEMBER, transaction(BADLY_GUARDED));

    EXPECT_EQ(receipt.status, 0);
    EXPECT_EQ(storage(BADLY_GUARDED, 1), bytes32_t{});
}

TEST_F(DomainAccessCheckTest, frame_without_gas_for_its_check_is_denied)
{
    // 21,000 of the gas limit is intrinsic: under 50,000 is left.
    auto const receipt = execute(STRANGER, transaction(OPEN, {}, 70'000));

    EXPECT_EQ(receipt.status, 0);
    EXPECT_EQ(storage(OPEN, 1), bytes32_t{});
}

// Implicit checks invoke DomainSpoke.canCall with CALLER == DOMAIN_SPOKE and
// the outer caller in calldata, so direct external calls fail a self-call check.
TEST_F(DomainAccessCheckTest, check_calls_spoke_as_itself_with_real_caller_arg)
{
    // Reverts unless CALLER == ADDRESS; returns (calldataload(4) == MEMBER).
    byte_string self_only_spoke{
        0x33, 0x30, 0x14, 0x60, 0x09, 0x57, 0x5f, 0x5f, 0xfd, 0x5b,
        0x60, 0x04, 0x35, 0x73};
    self_only_spoke.append(MEMBER.bytes, sizeof(MEMBER.bytes));
    self_only_spoke.append(
        byte_string{0x14, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3});
    set_code(DOMAIN_SPOKE, self_only_spoke);

    auto const admitted = execute(MEMBER, transaction(OPEN));
    EXPECT_EQ(admitted.status, 1);
    EXPECT_EQ(storage(OPEN, 1), bytes32_t{1});

    auto const denied = execute(STRANGER, transaction(OPEN));
    EXPECT_EQ(denied.status, 0);
    EXPECT_EQ(storage(OPEN, 1), bytes32_t{1});

    // Direct call sees CALLER == MEMBER != DOMAIN_SPOKE and reverts.
    byte_string direct_calldata{0xf0, 0xf9, 0x67, 0xe8};
    direct_calldata += word(MEMBER);
    auto const direct =
        execute(MEMBER, transaction(DOMAIN_SPOKE, direct_calldata, 300'000, 1));
    EXPECT_EQ(direct.status, 0);
}

// An EIP-7702 delegated policy EOA is rejected fail-closed so it cannot run
// another contract's bytecode while nested access checks are suppressed.
TEST_F(DomainAccessCheckTest, delegated_policy_eoa_is_rejected_in_access_check)
{
    Address const PROTECTED_ORACLE{0xc9};
    Address const DELEGATED_POLICY{0xa9};

    // Unconditionally returns ABI true; protected by POLICY (denies STRANGER).
    byte_string const oracle_code{
        0x60, 0x01, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3};
    set_code(PROTECTED_ORACLE, oracle_code);
    set_storage_slot(
        DOMAIN_SPOKE,
        access_policy_slot(PROTECTED_ORACLE),
        to_bytes(word(POLICY)));

    // Delegate DELEGATED_POLICY -> PROTECTED_ORACLE (0xef0100 || target).
    byte_string delegation_code{0xef, 0x01, 0x00};
    delegation_code.append(
        PROTECTED_ORACLE.bytes, sizeof(PROTECTED_ORACLE.bytes));
    set_code(DELEGATED_POLICY, delegation_code);
    set_storage_slot(
        DOMAIN_SPOKE,
        access_policy_slot(OPEN),
        to_bytes(word(DELEGATED_POLICY)));

    auto const receipt = execute(STRANGER, transaction(OPEN));
    EXPECT_EQ(receipt.status, 0);
    EXPECT_EQ(storage(OPEN, 1), bytes32_t{});
}

// A non-7702 leaf DELEGATECALL from DomainSpoke (e.g. to an external library)
// stays allowed at depth domain_access_check_depth_ + 1.
TEST_F(DomainAccessCheckTest, spoke_leaf_delegatecall_is_allowed_in_access_check)
{
    Address const HELPER_LIB{0xa7};
    // Returns ABI true (1).
    byte_string const helper_code{
        0x60, 0x01, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3};
    set_code(HELPER_LIB, helper_code);

    // DELEGATECALL(gas, HELPER_LIB, 0, 0, 0, 32); return memory[0..32].
    byte_string delegating_spoke{0x60, 0x20, 0x5f, 0x5f, 0x5f, 0x73};
    delegating_spoke.append(HELPER_LIB.bytes, sizeof(HELPER_LIB.bytes));
    delegating_spoke.append(
        byte_string{0x5a, 0xf4, 0x50, 0x60, 0x20, 0x5f, 0xf3});
    set_code(DOMAIN_SPOKE, delegating_spoke);

    auto const receipt = execute(MEMBER, transaction(OPEN));
    EXPECT_EQ(receipt.status, 1);
    EXPECT_EQ(storage(OPEN, 1), bytes32_t{1});
}

// A policy enforcing msg.sender == DOMAIN_SPOKE admits MEMBER and denies
// STRANGER during implicit checks.
TEST_F(
    DomainAccessCheckTest,
    policy_enforcing_caller_is_spoke_works_with_implicit_check)
{
    Address const ONLY_SPOKE_POLICY{0xa8};
    // Returns (CALLER == DOMAIN_SPOKE) && (calldataload(4) == sload(0)).
    byte_string policy_code{0x33, 0x73};
    policy_code.append(DOMAIN_SPOKE.bytes, sizeof(DOMAIN_SPOKE.bytes));
    policy_code.append(byte_string{
        0x14, 0x60, 0x04, 0x35, 0x5f, 0x54, 0x14, 0x16,
        0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3});
    set_code(ONLY_SPOKE_POLICY, policy_code);
    set_storage_slot(ONLY_SPOKE_POLICY, bytes32_t{}, to_bytes(word(MEMBER)));
    set_storage_slot(
        DOMAIN_SPOKE,
        access_policy_slot(GUARDED),
        to_bytes(word(ONLY_SPOKE_POLICY)));

    auto const admitted = execute(MEMBER, transaction(GUARDED));
    EXPECT_EQ(admitted.status, 1);
    EXPECT_EQ(storage(GUARDED, 1), bytes32_t{1});

    auto const denied = execute(STRANGER, transaction(GUARDED));
    EXPECT_EQ(denied.status, 0);
    EXPECT_EQ(storage(GUARDED, 1), bytes32_t{1});
}

// A contract whose installed policy admits every caller (modeling a
// DomainAccessRules contract with default-Open selectors) still has private
// code by default (`accessPolicies[target] != 0`), so an unapproved contract
// cannot borrow its bytecode via DELEGATECALL.
TEST_F(DomainAccessCheckTest, delegatecall_blocked_even_when_policy_is_open)
{
    Address const ALLOW_ALL_POLICY{0xa7};
    Address const SELECTIVE_CONTRACT{0xc7};
    byte_string const allow_all_code{
        0x60, 0x01, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3};
    set_code(ALLOW_ALL_POLICY, allow_all_code);
    set_code(SELECTIVE_CONTRACT, COUNTER_CODE);
    set_storage_slot(
        DOMAIN_SPOKE,
        access_policy_slot(SELECTIVE_CONTRACT),
        to_bytes(word(ALLOW_ALL_POLICY)));

    // Direct call succeeds under ALLOW_ALL_POLICY.
    auto const direct = execute(STRANGER, transaction(SELECTIVE_CONTRACT));
    EXPECT_EQ(direct.status, 1);
    EXPECT_EQ(storage(SELECTIVE_CONTRACT, 1), bytes32_t{1});

    // Borrowing SELECTIVE_CONTRACT's code from unapproved DELEGATOR is denied.
    auto const borrowed =
        execute(STRANGER, transaction(DELEGATOR, word(SELECTIVE_CONTRACT), 300'000, 1));
    EXPECT_EQ(borrowed.status, 0);
    EXPECT_EQ(storage(DELEGATOR, 1), bytes32_t{});
}

// An EIP-7702 delegated EOA cannot borrow a private contract's bytecode even
// when called by an account admitted by that contract's call policy, unless
// the EOA is explicitly granted code-reader access.
TEST_F(DomainAccessCheckTest, eip7702_delegated_eoa_cannot_borrow_private_code)
{
    Address const DELEGATED_EOA{0xe7};
    byte_string delegation{0xef, 0x01, 0x00};
    delegation.append(GUARDED.bytes, sizeof(GUARDED.bytes));
    set_code(DELEGATED_EOA, delegation);

    // Even MEMBER (admitted by GUARDED's policy) is denied because
    // DELEGATED_EOA is not in codeReaders[GUARDED].
    auto const denied = execute(MEMBER, transaction(DELEGATED_EOA));
    EXPECT_EQ(denied.status, 0);
    EXPECT_EQ(storage(DELEGATED_EOA, 1), bytes32_t{});

    // Granting codeReaders[GUARDED][DELEGATED_EOA] allows the delegation.
    set_storage_slot(
        DOMAIN_SPOKE,
        spoke_nested_mapping_slot(
            GUARDED, DELEGATED_EOA, DOMAIN_SPOKE_CODE_READERS_SLOT),
        bytes32_t{1});
    auto const allowed = execute(MEMBER, transaction(DELEGATED_EOA, {}, 300'000, 1));
    EXPECT_EQ(allowed.status, 1);
    EXPECT_EQ(storage(DELEGATED_EOA, 1), bytes32_t{1});
}

// A private implementation that denies all direct calls (`DENY_ALL`) can
// authorize its proxy via `codeReaders[IMPL][PROXY] = true`. The proxy then
// succeeds under its own call policy with O(1) code-access checks and no
// second 50,000-gas canCall stipend.
TEST_F(DomainAccessCheckTest, private_proxy_with_deny_all_impl_succeeds)
{
    Address const DENY_ALL_POLICY{0xa6};
    Address const IMPL{0xc6};
    Address const PROXY{0xf6};
    byte_string const deny_all_code{
        0x5f, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3};
    set_code(DENY_ALL_POLICY, deny_all_code);
    set_code(IMPL, COUNTER_CODE);
    set_code(PROXY, DELEGATOR_CODE);
    set_storage_slot(
        DOMAIN_SPOKE, access_policy_slot(IMPL), to_bytes(word(DENY_ALL_POLICY)));
    set_storage_slot(
        DOMAIN_SPOKE, access_policy_slot(PROXY), to_bytes(word(POLICY)));
    set_storage_slot(
        DOMAIN_SPOKE,
        spoke_nested_mapping_slot(IMPL, PROXY, DOMAIN_SPOKE_CODE_READERS_SLOT),
        bytes32_t{1});

    // Direct call to IMPL fails even from MEMBER.
    auto const direct = execute(MEMBER, transaction(IMPL));
    EXPECT_EQ(direct.status, 0);
    EXPECT_EQ(storage(IMPL, 1), bytes32_t{});

    // Call to PROXY from STRANGER fails under PROXY's policy.
    auto const stranger = execute(STRANGER, transaction(PROXY, word(IMPL)));
    EXPECT_EQ(stranger.status, 0);
    EXPECT_EQ(storage(PROXY, 1), bytes32_t{});

    // Call to PROXY from MEMBER succeeds under 100,000 gas (not enough for two
    // inner 50,000-gas stipends if IMPL had run a second canCall check).
    auto const member =
        execute(MEMBER, transaction(PROXY, word(IMPL), 135'000, 1));
    EXPECT_EQ(member.status, 1);
    EXPECT_EQ(storage(PROXY, 1), bytes32_t{1});
    EXPECT_EQ(storage(IMPL, 1), bytes32_t{});
}

// EXTCODESIZE, EXTCODEHASH, and EXTCODECOPY are gated by can_read_code:
// unauthorized callers see masked values (size 1 for non-empty / 0 for empty,
// hash 0, copy 0 bytes), while self, policyOwner, codeReaders, and
// CodeAccess::Public targets expose real code. Nested EIP-7702 delegation
// continues to resolve unmasked code.
TEST_F(DomainAccessCheckTest, extcode_masking_and_intact_nested_eip7702)
{
    Address const INSPECTOR{0xf7};
    Address const EMPTY_PRIVATE{0xc8};
    Address const EOA_TO_OPEN{0xe8};

    // Takes 32-byte target in calldata[0..32]; stores:
    //   slot 1 = EXTCODESIZE(target)
    //   slot 2 = EXTCODEHASH(target)
    //   slot 3 = first 32 bytes of EXTCODECOPY(target, 0, 32) over 0xff..ff
    byte_string const inspector_code{
        0x5f, 0x35,
        0x80, 0x3b, 0x60, 0x01, 0x55,
        0x80, 0x3f, 0x60, 0x02, 0x55,
        0x5f, 0x19, 0x5f, 0x52,
        0x60, 0x20, 0x5f, 0x5f, 0x83, 0x3c,
        0x5f, 0x51, 0x60, 0x03, 0x55,
        0x00};
    set_code(INSPECTOR, inspector_code);

    // 1. Unauthorized INSPECTOR querying GUARDED sees masked code (1, 0, 0).
    auto const masked = execute(STRANGER, transaction(INSPECTOR, word(GUARDED)));
    EXPECT_EQ(masked.status, 1);
    EXPECT_EQ(storage(INSPECTOR, 1), bytes32_t{1});
    EXPECT_EQ(storage(INSPECTOR, 2), bytes32_t{});
    EXPECT_EQ(storage(INSPECTOR, 3), bytes32_t{});

    // 2. Empty address marked CodeAccess::Private still reports EXTCODESIZE 0.
    set_storage_slot(
        DOMAIN_SPOKE,
        spoke_mapping_slot(EMPTY_PRIVATE, DOMAIN_SPOKE_CODE_ACCESS_SLOT),
        bytes32_t{static_cast<uint64_t>(CodeAccess::Private)});
    auto const empty_priv =
        execute(STRANGER, transaction(INSPECTOR, word(EMPTY_PRIVATE), 300'000, 1));
    EXPECT_EQ(empty_priv.status, 1);
    EXPECT_EQ(storage(INSPECTOR, 1), bytes32_t{});
    EXPECT_EQ(storage(INSPECTOR, 2), bytes32_t{});
    EXPECT_EQ(storage(INSPECTOR, 3), bytes32_t{});

    // 3. Unpolicied OPEN exposes real EXTCODE*.
    bytes32_t expected_copy{};
    std::copy_n(COUNTER_CODE.data(), COUNTER_CODE.size(), expected_copy.bytes);
    auto const open_res = execute(STRANGER, transaction(INSPECTOR, word(OPEN), 300'000, 2));
    EXPECT_EQ(open_res.status, 1);
    EXPECT_EQ(storage(INSPECTOR, 1), bytes32_t{COUNTER_CODE.size()});
    EXPECT_EQ(storage(INSPECTOR, 2), to_bytes(keccak256(COUNTER_CODE)));
    EXPECT_EQ(storage(INSPECTOR, 3), expected_copy);

    // 4. Granting codeReaders[GUARDED][INSPECTOR] exposes real EXTCODE*.
    set_storage_slot(
        DOMAIN_SPOKE,
        spoke_nested_mapping_slot(
            GUARDED, INSPECTOR, DOMAIN_SPOKE_CODE_READERS_SLOT),
        bytes32_t{1});
    auto const unmasked =
        execute(STRANGER, transaction(INSPECTOR, word(GUARDED), 300'000, 3));
    EXPECT_EQ(unmasked.status, 1);
    EXPECT_EQ(storage(INSPECTOR, 1), bytes32_t{COUNTER_CODE.size()});
    EXPECT_EQ(storage(INSPECTOR, 2), to_bytes(keccak256(COUNTER_CODE)));
    EXPECT_EQ(storage(INSPECTOR, 3), expected_copy);

    // 5. Revoking codeReader and setting CodeAccess::Public exposes real code.
    set_storage_slot(
        DOMAIN_SPOKE,
        spoke_nested_mapping_slot(
            GUARDED, INSPECTOR, DOMAIN_SPOKE_CODE_READERS_SLOT),
        bytes32_t{});
    set_storage_slot(
        DOMAIN_SPOKE,
        spoke_mapping_slot(GUARDED, DOMAIN_SPOKE_CODE_ACCESS_SLOT),
        bytes32_t{static_cast<uint64_t>(CodeAccess::Public)});
    auto const pub_res =
        execute(STRANGER, transaction(INSPECTOR, word(GUARDED), 300'000, 4));
    EXPECT_EQ(pub_res.status, 1);
    EXPECT_EQ(storage(INSPECTOR, 1), bytes32_t{COUNTER_CODE.size()});

    // 6. Nested EIP-7702 call through EOA_TO_OPEN -> OPEN works even if
    // EOA_TO_OPEN itself is marked CodeAccess::Private (because
    // resolve_delegation uses unmasked copy_code_impl).
    byte_string eoa_delegation{0xef, 0x01, 0x00};
    eoa_delegation.append(OPEN.bytes, sizeof(OPEN.bytes));
    set_code(EOA_TO_OPEN, eoa_delegation);
    set_storage_slot(
        DOMAIN_SPOKE,
        spoke_mapping_slot(EOA_TO_OPEN, DOMAIN_SPOKE_CODE_ACCESS_SLOT),
        bytes32_t{static_cast<uint64_t>(CodeAccess::Private)});
    auto const nested_7702 =
        execute(STRANGER, transaction(FORWARDER, word(EOA_TO_OPEN), 300'000, 5));
    EXPECT_EQ(nested_7702.status, 1);
    EXPECT_EQ(storage(EOA_TO_OPEN, 1), bytes32_t{1});
    EXPECT_EQ(storage(FORWARDER, 2), bytes32_t{7});
}

// O(1) can_read_code storage lookups must not warm DOMAIN_SPOKE or any of its
// storage slots in EIP-2929 access sets.
TEST_F(DomainAccessCheckTest, can_read_code_does_not_warm_spoke_access_sets)
{
    State state{block_state, Incarnation{NUMBER, 0}};
    EXPECT_FALSE(can_read_code(state, DOMAIN_SPOKE, DELEGATOR, GUARDED));

    EXPECT_EQ(state.access_account(DOMAIN_SPOKE), AccessStatus::Cold);
    EXPECT_EQ(
        state.access_storage<traits>(
            DOMAIN_SPOKE,
            spoke_mapping_slot(GUARDED, DOMAIN_SPOKE_POLICY_OWNERS_SLOT)),
        AccessStatus::Cold);
    EXPECT_EQ(
        state.access_storage<traits>(
            DOMAIN_SPOKE,
            spoke_mapping_slot(GUARDED, DOMAIN_SPOKE_ACCESS_POLICIES_SLOT)),
        AccessStatus::Cold);
    EXPECT_EQ(
        state.access_storage<traits>(
            DOMAIN_SPOKE,
            spoke_mapping_slot(GUARDED, DOMAIN_SPOKE_CODE_ACCESS_SLOT)),
        AccessStatus::Cold);
    EXPECT_EQ(
        state.access_storage<traits>(
            DOMAIN_SPOKE,
            spoke_nested_mapping_slot(
                GUARDED, DELEGATOR, DOMAIN_SPOKE_CODE_READERS_SLOT)),
        AccessStatus::Cold);
}
