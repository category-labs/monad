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
#include <category/execution/domain/domain_block.hpp>
#include <category/execution/domain/execute_domain_block.hpp>
#include <category/execution/domain/spoke.hpp>
#include <category/execution/ethereum/block_hash_buffer.hpp>
#include <category/execution/ethereum/chain/genesis_state.hpp>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/contract/abi_encode.hpp>
#include <category/execution/ethereum/core/contract/abi_signatures.hpp>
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

    constexpr uint64_t NETWORK_CHAIN_ID = 20143;
    constexpr uint64_t DOMAIN = 0x114eaf;
    constexpr uint64_t NUMBER = 5;
    Address const HUB{0xab};
    // The account the policy admits, and two it does not.
    Address const MEMBER{0x5e};
    Address const STRANGER{0x5f};
    Address const OUTSIDER{0x60};
    // Contracts with the counter's code: one without a policy, one whose
    // policy admits MEMBER, and one whose policy admits if its call succeeds.
    Address const OPEN{0xc0};
    Address const GUARDED{0xc1};
    Address const BADLY_GUARDED{0xc2};
    Address const POLICY{0xa0};
    Address const CALLING_POLICY{0xa1};
    // A contract that answers true to every call, and an account delegated
    // to it that a contract with the counter's code names as its policy.
    Address const YES{0xa2};
    Address const DELEGATED_POLICY{0xa3};
    Address const GUARDED_BY_DELEGATE{0xc3};
    Address const FORWARDER{0xf0};
    Address const GAUGE{0xf1};
    Address const DELEGATOR{0xf2};

    // Increments slot 1.
    byte_string const COUNTER_CODE{
        0x60, 0x01, 0x54, 0x60, 0x01, 0x01, 0x60, 0x01, 0x55, 0x00};
    // canCall returns whether the caller is the account in slot 0.
    byte_string const POLICY_CODE{
        0x60, 0x04, 0x35, 0x5f, 0x54, 0x14, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3};
    // canCall calls the identity precompile and returns whether the call
    // succeeded.
    byte_string const CALLING_POLICY_CODE{
        0x5f,
        0x5f,
        0x5f,
        0x5f,
        0x60,
        0x04,
        0x5a,
        0xfa,
        0x5f,
        0x52,
        0x60,
        0x20,
        0x5f,
        0xf3};
    // Returns true.
    byte_string const YES_CODE{0x60, 0x01, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3};

    // The code of an account that EIP-7702 delegates to `delegate`.
    byte_string delegation_to(Address const &delegate)
    {
        return byte_string{0xef, 0x01, 0x00} +
               byte_string{delegate.bytes, sizeof(delegate.bytes)};
    }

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

        explicit DomainAccessCheckTest(vm::VM::Mode const mode = vm::VM::Dual)
            : vm{mode}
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
            add(DOMAIN_SPOKE, domain_spoke_code(DOMAIN, NETWORK_CHAIN_ID, HUB));
            add(OPEN, COUNTER_CODE);
            add(GUARDED, COUNTER_CODE);
            add(BADLY_GUARDED, COUNTER_CODE);
            add(POLICY, POLICY_CODE);
            add(CALLING_POLICY, CALLING_POLICY_CODE);
            add(YES, YES_CODE);
            add(DELEGATED_POLICY, delegation_to(YES));
            add(GUARDED_BY_DELEGATE, COUNTER_CODE);
            add(FORWARDER, FORWARDER_CODE);
            add(GAUGE, GAUGE_CODE);
            add(DELEGATOR, DELEGATOR_CODE);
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
            set(DOMAIN_SPOKE,
                access_policy_slot(GUARDED_BY_DELEGATE),
                DELEGATED_POLICY);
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

// A denied frame fails like one that reverts: the forwarder ignores that its
// call failed and carries on.
TEST_F(DomainAccessCheckTest, denied_frame_fails_alone)
{
    // The policy sees the forwarder as the caller, which it does not admit.
    auto const receipt = execute(MEMBER, transaction(FORWARDER, word(GUARDED)));

    EXPECT_EQ(receipt.status, 1);
    EXPECT_EQ(storage(GUARDED, 1), bytes32_t{});
    EXPECT_EQ(storage(FORWARDER, 2), bytes32_t{7});
}

// The delegator has no policy, and the frame that runs the guarded contract's
// code as the delegator is checked against the guarded contract's all the
// same.
TEST_F(DomainAccessCheckTest, frame_is_checked_against_the_code_it_runs)
{
    auto const open = execute(OUTSIDER, transaction(DELEGATOR, word(OPEN)));
    EXPECT_EQ(open.status, 1);
    EXPECT_EQ(storage(DELEGATOR, 1), bytes32_t{1});

    // The delegator ignores that the denied frame failed.
    auto const denied =
        execute(STRANGER, transaction(DELEGATOR, word(GUARDED)));
    EXPECT_EQ(denied.status, 1);
    EXPECT_EQ(storage(DELEGATOR, 1), bytes32_t{1});

    // A delegated frame keeps its caller's caller: the policy sees MEMBER.
    auto const admitted =
        execute(MEMBER, transaction(DELEGATOR, word(GUARDED)));
    EXPECT_EQ(admitted.status, 1);
    EXPECT_EQ(storage(DELEGATOR, 1), bytes32_t{2});
    EXPECT_EQ(storage(GUARDED, 1), bytes32_t{});
}

// The policy sees the contract being created as the caller, which it does not
// admit. The initcode ignores that its call failed.
TEST_F(DomainAccessCheckTest, frames_of_a_creation_are_checked)
{
    auto const admitted =
        execute(STRANGER, transaction(std::nullopt, calling_initcode(OPEN)));
    auto const denied =
        execute(MEMBER, transaction(std::nullopt, calling_initcode(GUARDED)));

    EXPECT_EQ(admitted.status, 1);
    EXPECT_EQ(storage(OPEN, 1), bytes32_t{1});
    EXPECT_EQ(denied.status, 1);
    EXPECT_EQ(storage(GUARDED, 1), bytes32_t{});
}

TEST_F(DomainAccessCheckTest, call_of_a_policy_fails)
{
    auto const receipt = execute(MEMBER, transaction(BADLY_GUARDED));

    EXPECT_EQ(receipt.status, 0);
    EXPECT_EQ(storage(BADLY_GUARDED, 1), bytes32_t{});
}

// DELEGATED_POLICY delegates to YES via EIP-7702. If the spoke's STATICCALL
// ran YES's code, it would return true and allow the counter to increment.
TEST_F(DomainAccessCheckTest, policy_may_not_run_the_code_of_another)
{
    auto const receipt = execute(MEMBER, transaction(GUARDED_BY_DELEGATE));

    EXPECT_EQ(receipt.status, 0);
    EXPECT_EQ(storage(GUARDED_BY_DELEGATE, 1), bytes32_t{});
}

TEST_F(DomainAccessCheckTest, frame_without_gas_for_its_check_is_denied)
{
    // 21,000 of the gas limit is intrinsic, and the check needs 50,000 of
    // what is left. An account without code runs on no gas beyond its check.
    auto const one_short =
        execute(STRANGER, transaction(OUTSIDER, {}, 21'000 + 49'999));
    auto const enough =
        execute(MEMBER, transaction(OUTSIDER, {}, 21'000 + 50'000));

    EXPECT_EQ(one_short.status, 0);
    EXPECT_EQ(enough.status, 1);
}

namespace
{
    byte_string encode_can_call_calldata(
        Address const &caller, Address const &context,
        byte_string_view const data = {})
    {
        constexpr uint32_t selector =
            abi_encode_selector("canCall(address,address,bytes)");
        byte_string calldata{
            static_cast<uint8_t>(selector >> 24),
            static_cast<uint8_t>(selector >> 16),
            static_cast<uint8_t>(selector >> 8),
            static_cast<uint8_t>(selector)};
        AbiEncoder encoder;
        encoder.add_address(caller);
        encoder.add_address(context);
        encoder.add_bytes(data);
        calldata += encoder.encode_final();
        return calldata;
    }

    // Reverts with 32-byte word(CALLER) unless CALLER == ADDRESS; returns
    // (ORIGIN == expected_origin) && (calldataload(4) ==
    // sload(calldataload(36))).
    byte_string self_only_spoke_by_context_slot(Address const &expected_origin)
    {
        byte_string code{
            0x33,
            0x30,
            0x14,
            0x60,
            0x0d,
            0x57,
            0x33,
            0x5f,
            0x52,
            0x60,
            0x20,
            0x5f,
            0xfd,
            0x5b,
            0x32,
            0x73};
        code.append(expected_origin.bytes, sizeof(expected_origin.bytes));
        code.append(byte_string{
            0x14,
            0x60,
            0x04,
            0x35,
            0x60,
            0x24,
            0x35,
            0x54,
            0x14,
            0x16,
            0x5f,
            0x52,
            0x60,
            0x20,
            0x5f,
            0xf3});
        return code;
    }

    // Forwards its calldata directly to DOMAIN_SPOKE using `call_opcode`
    // (CALL = 0xf1 or STATICCALL = 0xfa) and stores (success + 1) in slot 0,
    // RETURNDATASIZE in slot 1, and the first 32 bytes of returndata
    // (zero-padded) in slot 2.
    byte_string direct_spoke_caller_code(uint8_t const call_opcode)
    {
        byte_string code{0x36, 0x5f, 0x5f, 0x37, 0x5f, 0x5f, 0x36, 0x5f};
        if (call_opcode == 0xf1) {
            code.push_back(0x5f); // value = 0 for CALL
        }
        code.push_back(0x73);
        code.append(DOMAIN_SPOKE.bytes, sizeof(DOMAIN_SPOKE.bytes));
        code.push_back(0x5a);
        code.push_back(call_opcode);
        // sstore(0, success + 1); sstore(1, returndatasize)
        byte_string const store_status{
            0x60, 0x01, 0x01, 0x5f, 0x55, 0x3d, 0x60, 0x01, 0x55};
        code.append(store_status);
        // mstore(0, 0); returndatacopy(0, 0, returndatasize)
        byte_string const copy_returndata{
            0x5f, 0x5f, 0x52, 0x3d, 0x5f, 0x5f, 0x3e};
        code.append(copy_returndata);
        // sstore(2, mload(0)); stop
        byte_string const store_word{0x5f, 0x51, 0x60, 0x02, 0x55, 0x00};
        code.append(store_word);
        return code;
    }

    struct DomainAccessCheckVmModeTest
        : public DomainAccessCheckTest
        , public ::testing::WithParamInterface<vm::VM::Mode>
    {
        DomainAccessCheckVmModeTest()
            : DomainAccessCheckTest{GetParam()}
        {
        }
    };
}

// Under a self-call-only spoke, implicit checks admit MEMBER and deny
// STRANGER, while a direct EOA call to canCall reverts.
TEST_P(
    DomainAccessCheckVmModeTest,
    check_calls_spoke_as_itself_with_real_caller_arg)
{
    // Reverts unless CALLER == ADDRESS; returns (calldataload(4) == MEMBER).
    byte_string self_only_spoke{
        0x33,
        0x30,
        0x14,
        0x60,
        0x09,
        0x57,
        0x5f,
        0x5f,
        0xfd,
        0x5b,
        0x60,
        0x04,
        0x35,
        0x73};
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

    // Direct call with canonical ABI-encoded canCall(address,address,bytes)
    // sees CALLER == MEMBER != DOMAIN_SPOKE and reverts.
    auto const direct_calldata = encode_can_call_calldata(MEMBER, OPEN);
    auto const direct =
        execute(MEMBER, transaction(DOMAIN_SPOKE, direct_calldata, 300'000, 1));
    EXPECT_EQ(direct.status, 0);
}

// Under a self-call-only spoke, direct contract CALL and STATICCALL to
// canCall revert with the calling contract as CALLER (versus empty
// returndata when denied by the implicit check).
TEST_P(
    DomainAccessCheckVmModeTest,
    contract_direct_call_and_staticcall_to_spoke_revert)
{
    Address const CALL_PROXY{0xa9};
    Address const STATICCALL_PROXY{0xaa};
    set_code(DOMAIN_SPOKE, self_only_spoke_by_context_slot(MEMBER));
    set_code(CALL_PROXY, direct_spoke_caller_code(0xf1));
    set_code(STATICCALL_PROXY, direct_spoke_caller_code(0xfa));

    set_storage_slot(
        DOMAIN_SPOKE, to_bytes(word(CALL_PROXY)), to_bytes(word(MEMBER)));
    set_storage_slot(
        DOMAIN_SPOKE, to_bytes(word(STATICCALL_PROXY)), to_bytes(word(MEMBER)));

    auto const direct_calldata = encode_can_call_calldata(MEMBER, OPEN);

    // Admit entering DOMAIN_SPOKE from CALL_PROXY so the implicit check
    // succeeds and DOMAIN_SPOKE itself runs, reverting with word(CALL_PROXY).
    set_storage_slot(
        DOMAIN_SPOKE, to_bytes(word(DOMAIN_SPOKE)), to_bytes(word(CALL_PROXY)));
    auto const via_call =
        execute(MEMBER, transaction(CALL_PROXY, direct_calldata, 300'000, 0));
    EXPECT_EQ(via_call.status, 1);
    EXPECT_EQ(storage(CALL_PROXY, 0), bytes32_t{1});
    EXPECT_EQ(storage(CALL_PROXY, 1), bytes32_t{32});
    EXPECT_EQ(storage(CALL_PROXY, 2), to_bytes(word(CALL_PROXY)));

    set_storage_slot(
        DOMAIN_SPOKE,
        to_bytes(word(DOMAIN_SPOKE)),
        to_bytes(word(STATICCALL_PROXY)));
    auto const via_staticcall = execute(
        MEMBER, transaction(STATICCALL_PROXY, direct_calldata, 300'000, 1));
    EXPECT_EQ(via_staticcall.status, 1);
    EXPECT_EQ(storage(STATICCALL_PROXY, 0), bytes32_t{1});
    EXPECT_EQ(storage(STATICCALL_PROXY, 1), bytes32_t{32});
    EXPECT_EQ(storage(STATICCALL_PROXY, 2), to_bytes(word(STATICCALL_PROXY)));

    // Negative control: when the implicit check denies entering DOMAIN_SPOKE,
    // the inner call fails with empty returndata rather than spoke revert data.
    set_storage_slot(DOMAIN_SPOKE, to_bytes(word(DOMAIN_SPOKE)), bytes32_t{});
    auto const via_call_denied =
        execute(MEMBER, transaction(CALL_PROXY, direct_calldata, 300'000, 2));
    EXPECT_EQ(via_call_denied.status, 1);
    EXPECT_EQ(storage(CALL_PROXY, 0), bytes32_t{1});
    EXPECT_EQ(storage(CALL_PROXY, 1), bytes32_t{0});
    EXPECT_EQ(storage(CALL_PROXY, 2), bytes32_t{0});
}

INSTANTIATE_TEST_SUITE_P(
    VmModes, DomainAccessCheckVmModeTest,
    ::testing::Values(vm::VM::InterpreterOnly, vm::VM::CompilerOnly),
    [](::testing::TestParamInfo<vm::VM::Mode> const &info) {
        return info.param == vm::VM::InterpreterOnly ? "InterpreterOnly"
                                                     : "CompilerOnly";
    });
