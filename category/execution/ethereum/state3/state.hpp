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

#pragma once

#ifdef MONAD_ZKVM_GUEST
    #error "native state3/state.hpp included in a zkVM guest build"
#endif

#include <category/core/address.hpp>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/reserve_balance.hpp>
#include <category/execution/ethereum/state3/account_state.hpp>
#include <category/execution/ethereum/state3/state_interface.hpp>
#include <category/execution/ethereum/state3/version_stack.hpp>
#include <category/execution/ethereum/types/incarnation.hpp>
#include <category/execution/monad/page_cache/page_cache.hpp>
#include <category/execution/monad/reserve_balance.hpp>
#include <category/vm/evm/access_status.hpp>
#include <category/vm/evm/page_storage_status.hpp>
#include <category/vm/evm/storage_status.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/vm.hpp>

#include <ankerl/unordered_dense.h>

#include <immer/vector.hpp>

#include <cstddef>
#include <cstdint>
#include <deque>
#include <optional>
#include <vector>

MONAD_NAMESPACE_BEGIN

class BlockState;

class State : public StateBase<State>
{
    friend class StateBase<State>;

    template <typename K, typename V>
    using Map = ankerl::unordered_dense::segmented_map<K, V>;

    template <typename K>
    using Set = ankerl::unordered_dense::segmented_set<K>;

    BlockState &block_state_;

    Incarnation const incarnation_;

    Map<Address, OriginalAccountState> original_{};

    Map<Address, VersionStack<AccountState>> current_{};

    VersionStack<immer::vector<Receipt::Log>> logs_{{}};

    Map<bytes32_t, vm::SharedVarcode> code_{};

    unsigned version_{0};

    std::deque<Set<Address>> dirty_;

    struct PageLookup
    {
        Address address;
        bytes32_t page_key;
        uint32_t first_ticket;
    };

    // The pages passed to record_page_lookup, by page hash.
    Map<bytes32_t, PageLookup> page_lookups_{};

    bool const relaxed_validation_{false};
    ReserveBalance rb_;

    template <Traits traits>
    friend bool revert_transaction_cached(State &);
    template <Traits traits>
        requires is_monad_trait_v<traits>
    friend void init_reserve_balance_context(
        State &, Address const &, Transaction const &,
        std::optional<uint256_t> const &, uint64_t, trace::StateTracer &,
        ChainContext<traits> const &);

public:
    OriginalAccountState &original_account_state(Address const &);

private:
    AccountState const &recent_account_state(Address const &);

    AccountState &current_account_state(Address const &);

    void zero_storage(Address const &, AccountState &);

    std::optional<Account> const &recent_account(Address const &);

    std::optional<Account> &current_account(Address const &);

    template <bool page>
    AccessStatus access_storage_impl(Address const &, bytes32_t const &key);

    PageStorageStatus update_page_impl(
        Address const &, bytes32_t const &key, StorageStatus status);

    template <SelfdestructRule rule>
    std::pair<bool, uint256_t>
    selfdestruct_impl(Address const &, Address const &beneficiary);

    template <SelfdestructRule rule>
    void destruct_suicides_impl();

public:
    State(BlockState &, Incarnation, bool relaxed_validation = false);

    State(State &&) = delete;
    State(State const &) = delete;
    State &operator=(State &&) = delete;
    State &operator=(State const &) = delete;

    Map<Address, OriginalAccountState> const &original() const;

    Map<Address, VersionStack<AccountState>> const &current() const;

    Map<bytes32_t, vm::SharedVarcode> const &code() const;

    void push();

    void pop_accept();

    void pop_reject();

    // Return addresses marked dirty (including touched/accessed accounts) in
    // the currently pushed frame. Intended for observers that must inspect
    // frame-local metadata immediately before pop_accept() or pop_reject();
    // callers must not retain references beyond the frame pop.
    Set<Address> const &current_frame_dirty_accounts() const;

    ////////////////////////////////////////

    vm::VM &vm();

public:
    void set_original_nonce(Address const &, uint64_t nonce);

    void set_validate_exact_balance(Address const &);

    ////////////////////////////////////////

    uint256_t get_balance(Address const &);

    uint256_t get_original_balance(Address const &);

    bytes32_t get_original_code_hash(Address const &);

    bool is_destructed(Address const &);

    bool is_current_incarnation(Address const &);

    bytes32_t get_storage(Address const &, bytes32_t const &key);

    // Reads a storage slot from block state without adding the slot or its
    // account to the set this transaction is validated against at merge.
    // Only for slots that no transaction of the current block can write.
    bytes32_t read_storage_unvalidated(Address const &, bytes32_t const &key);

    bytes32_t get_transient_storage(Address const &, bytes32_t const &key);

    bool is_touched(Address const &);

    ////////////////////////////////////////

    void set_nonce(Address const &, uint64_t nonce);

    void add_to_balance(Address const &, uint256_t const &delta);

    void subtract_from_balance(Address const &, uint256_t const &delta);

    StorageStatus
    set_storage(Address const &, bytes32_t const &key, bytes32_t const &value);

    void set_transient_storage(
        Address const &, bytes32_t const &key, bytes32_t const &value);

    void touch(Address const &);

    AccessStatus access_account(Address const &);

    // The seed of the page cache tickets of the block.
    byte_string_view page_cache_seed() const;

    // The page cache tables of the block in memory, if it has them.
    page_cache::Tables const *page_cache_tables() const;

    // Records that this transaction looked up a page in the page cache.
    void record_page_lookup(
        Address const &, bytes32_t const &page_key, page_cache::Draw const &);

    // The draws of the pages that this transaction looked up and still has
    // accessed. A page whose accesses were all undone by reverts, including
    // an access that ran out of gas, is not drawn.
    std::vector<page_cache::Draw> page_draws() const;

    ////////////////////////////////////////

    // YP (88)
    void destruct_touched_dead();

    ////////////////////////////////////////

    vm::SharedVarcode read_code(bytes32_t const &code_hash);

    vm::SharedVarcode get_code(Address const &);

    size_t get_code_size(Address const &);

    size_t copy_code(
        Address const &, size_t offset, uint8_t *buffer, size_t buffer_size);

    void set_code(Address const &, byte_string_view code);

    ////////////////////////////////////////

    void create_contract(Address const &);

    /**
     * Creates an account that cannot be selfdestructed after Cancun.
     *
     * From Cancun onwards, only accounts created in the same transaction can be
     * selfdestructed. This method creates an account with a .tx incarnation
     * component that is guaranteed to be different from that of any actual
     * transaction; it will therefore never be selfdestructed.
     *
     * This is currently used to create authority accounts during EIP-7702
     * authority processing; changes to the state during that step are specified
     * to take place before any of the actual transactions in a block.
     */
    void create_account_no_rollback(Address const &);

    ////////////////////////////////////////

    immer::vector<Receipt::Log> const &logs();

    void store_log(Receipt::Log const &);

    ////////////////////////////////////////

    void set_to_state_incarnation(Address const &);

    // RELAXED MERGE
    // if original and current can be adjusted to satisfy min balance, adjust
    // both values for merge
    bool try_fix_account_mismatch(
        Address const &, std::optional<Account> const &actual);

    /**
     * Checks whether the account currently has enough balance to cover `debit`
     * and records the relaxed-merge constraints needed for that debit.
     *
     * NOTE: This method mutates the account's OriginalAccountState by either
     * tightening the recorded `min_balance` or demanding exact balance
     * validation when the balance is insufficient. Callers should treat it as
     * a stateful helper rather than a pure predicate.
     */
    bool record_balance_constraint_for_debit(
        Address const &, uint256_t const &debit);
};

static_assert(StateInterface<State>);

MONAD_NAMESPACE_END
