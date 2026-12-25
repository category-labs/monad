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

#pragma once

// The zkVM guest's state backend: one State per block over the witness trie.
// Transaction scope is an epoch stamp on each row, and reverts are an undo
// journal.

#include <category/core/address.hpp>
#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/core/likely.h>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/db/offset_trie.hpp>
#include <category/execution/ethereum/state3/state_interface.hpp>
#include <category/execution/ethereum/types/incarnation.hpp>
#include <category/vm/code.hpp>
#include <category/vm/evm/access_status.hpp>
#include <category/vm/evm/storage_status.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/vm.hpp>
#include <zkvm/state/account_state.hpp>
#include <zkvm/state/journal.hpp>
#include <zkvm/state/slot_map.hpp>
#include <zkvm/state/sstore_status.hpp>

#include <ankerl/unordered_dense.h>

#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <utility>
#include <vector>

MONAD_NAMESPACE_BEGIN

namespace zkvm
{
    class State : public StateBase<State>
    {
        friend class StateBase<State>;

    public:
        using CodeTable = ankerl::unordered_dense::segmented_map<
            bytes32_t, vm::SharedVarcode>;

    private:
        // Pre-state until commit, post-state after.
        mpt::OffsetTrie trie_;
        // Witness and deployed code by hash. Rows point into it, so it never
        // shrinks.
        CodeTable codes_;
        vm::SharedVarcode const *empty_code_{nullptr};
        vm::VM &vm_;

        AccountStateMap accounts_;

        uint64_t const block_number_;
        // 0 during the block prologue, i + 1 while transaction i runs.
        uint64_t epoch_{0};
        // The rows that began the current epoch.
        std::vector<AccountState *> epoch_account_states_;
        Journal journal_;

        AccountState &account_state_for(Address const &);
        void resolve_account(Address const &, AccountState &);
        SlotState &slot(AccountState &, bytes32_t const &key);
        // Write a slot already located in its account.
        [[gnu::always_inline]] inline StorageStatus
        write_slot(AccountState &, SlotState &, bytes32_t const &value);
        void begin_epoch(AccountState &);
        // Creates the account if absent.
        Account &ensure_account(AccountState &);

        // True if any slot was written to the trie.
        bool commit_storage(AccountState &, mpt::NodeId &storage);

        // The stamp of accounts the current transaction creates. Never
        // persisted, only compared within the block.
        Incarnation incarnation() const
        {
            return Incarnation{block_number_, epoch_};
        }

        // Aborts on an unproven account.
        std::optional<Account> const &recent_account(Address const &);

        vm::SharedVarcode const &code_of(AccountState &, Account const &);

        // MIP-8 does not apply to the guest: the `page` instantiation aborts.
        template <bool page>
        AccessStatus access_storage_impl(Address const &, bytes32_t const &key);

        template <SelfdestructRule rule>
        std::pair<bool, uint256_t>
        selfdestruct_impl(Address const &, Address const &beneficiary);

        template <SelfdestructRule rule>
        void destruct_suicides_impl();

    public:
        // seed_map_hash must be called before building the CodeTable or the
        // State.
        State(mpt::OffsetTrie, CodeTable, vm::VM &, uint64_t block_number);

        State(State &&) = delete;
        State(State const &) = delete;
        State &operator=(State &&) = delete;
        State &operator=(State const &) = delete;

        ////////////////////////////////////////
        // Block lifecycle, guest-only

        // Transactions begin in order, with no frame open and the logs taken.
        void begin_transaction(uint64_t i);

        std::vector<Receipt::Log> take_logs();

        void commit();

        // The pre-state root until commit, the post-state root after.
        bytes32_t state_root();

        ////////////////////////////////////////
        // StateInterface

        void push();

        void pop_accept();

        void pop_reject();

        vm::VM &vm();

        uint256_t get_balance(Address const &);

        bool is_destructed(Address const &);

        bool is_current_incarnation(Address const &);

        bool is_touched(Address const &);

        void set_nonce(Address const &, uint64_t nonce);

        void add_to_balance(Address const &, uint256_t const &delta);

        void subtract_from_balance(Address const &, uint256_t const &delta);

        void touch(Address const &);

        void create_contract(Address const &);

        void create_account_no_rollback(Address const &);

        void set_to_state_incarnation(Address const &);

        void destruct_touched_dead();

        bytes32_t get_storage(Address const &, bytes32_t const &key);

        // Guest-only: warm a slot and return its previous access status, with
        // one account and one slot lookup. Read the slot into out only if it
        // was warm or can_pay_cold_access is true, decoded straight into the
        // EVM stack word; the caller charges a cold access before using out.
        template <Traits traits>
        AccessStatus sload_into(
            Address const &, bytes32_t const &key, bool can_pay_cold_access,
            uint256_t &out);

        // Guest-only: whether the account exists and has code, without
        // warming it.
        bool has_code(Address const &);

        // Guest-only: the EIP-7702 delegate, read in place from the account's
        // code: the result of vm::Host::resolve_delegation without copying the
        // code's prefix.
        std::optional<Address> delegate_of(Address const &);

        // Guest-only: warm a slot and write it, with one account and one slot
        // lookup. Skip the write if the slot was cold and can_pay_cold_access
        // is false.
        template <Traits traits>
        vm::runtime::SstoreStatus sstore_into(
            Address const &, bytes32_t const &key, bytes32_t const &value,
            bool can_pay_cold_access);

        // Guest-only: get_storage that answers nullopt, rather than aborting,
        // when the witness does not prove the slot.
        std::optional<bytes32_t>
        try_get_storage(Address const &, bytes32_t const &key);

        StorageStatus set_storage(
            Address const &, bytes32_t const &key, bytes32_t const &value);

        bytes32_t get_transient_storage(Address const &, bytes32_t const &key);

        void set_transient_storage(
            Address const &, bytes32_t const &key, bytes32_t const &value);

        AccessStatus access_account(Address const &);

        vm::SharedVarcode read_code(bytes32_t const &code_hash);

        vm::SharedVarcode get_code(Address const &);

        size_t get_code_size(Address const &);

        size_t copy_code(
            Address const &, size_t offset, uint8_t *buffer,
            size_t buffer_size);

        void set_code(Address const &, byte_string_view code);

        std::span<Receipt::Log const> logs();

        void store_log(Receipt::Log const &);

        void store_log(Receipt::Log &&);

        bool record_balance_constraint_for_debit(
            Address const &, uint256_t const &debit);

        // Original state: not implemented, all four abort.
        void set_original_nonce(Address const &, uint64_t nonce);

        void set_validate_exact_balance(Address const &);

        uint256_t get_original_balance(Address const &);

        bytes32_t get_original_code_hash(Address const &);
    };

    static_assert(StateInterface<State>);
}

MONAD_NAMESPACE_END
