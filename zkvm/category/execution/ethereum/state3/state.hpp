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

#include <category/core/address.hpp>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/reserve_balance.hpp>
#include <category/execution/ethereum/state3/account_state.hpp>
#include <category/execution/ethereum/state3/state_interface.hpp>
#include <category/execution/ethereum/types/incarnation.hpp>
#include <category/execution/monad/reserve_balance.hpp>
#include <category/vm/evm/access_status.hpp>
#include <category/vm/evm/page_storage_status.hpp>
#include <category/vm/evm/storage_status.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/runtime/host_calls.hpp>
#include <category/vm/vm.hpp>

#include <ankerl/unordered_dense.h>

#include <cstddef>
#include <cstdint>
#include <optional>
#include <vector>

MONAD_NAMESPACE_BEGIN

class BlockState;

class State : public StateBase<State>
{
    friend class StateBase<State>;

    template <typename K, typename V>
    using Map = ankerl::unordered_dense::segmented_map<K, V>;

    BlockState &block_state_;

    Incarnation const incarnation_;

    Map<Address, OriginalAccountState> original_{};

    // Accounts are mutated in place and restored from the undo log on rollback.
    Map<Address, AccountState> current_{};

    // Replay mutations backward to the frame mark; acceptance retains them
    // for parent rollback. payload_index selects the previous-value vector.
    // Store addresses because erasing rows can invalidate pointers.
    //
    // Every append to a payload vector comes with its own record, whose
    // payload_index is the vector's size before the append: pop_reject finds
    // each vector's size at the frame mark in the payload_index of the
    // frame's earliest record of a kind that uses it.
    struct Undo
    {
        enum class Kind : unsigned char
        {
            // Erase the entry created in current_.
            Created,
            // undo_accounts_[payload_index]: previous account_, including
            // presence and incarnation.
            AccountWhole,
            // undo_words_[payload_index]: previous balance, copied as raw
            // bytes.
            Balance,
            // undo_words_[payload_index]
            CodeHash,
            // undo_u64_[payload_index]
            Nonce,
            // Recorded only on a false-to-true transition.
            FlagTouched,
            FlagDestructed,
            FlagAccessed,
            // No payload, and payload_index is 0: the warm slot to remove is
            // the row's last.
            WarmSlot,
            // undo_slots_[payload_index]
            Slot,
            Transient,
            // undo_pages_[payload_index]: previous page-tracker handle.
            Pages,
        };

        Address address;
        Kind kind;
        // A full-width payload index avoids zero-extension and keeps Undo
        // at 32 bytes, so vector::size() can use a shift to count elements.
        std::uint64_t payload_index;
    };

    static_assert(sizeof(Undo) == 32);

    struct SlotUndo
    {
        bytes32_t key;
        bytes32_t value;
        // If absent before the write, erase the slot on rollback; keeping it
        // would incorrectly include it in the commit set.
        bool had_value;
        // Power-of-two size for cheaper vector::size(), as in Undo.
        // Padding is never read; leave it uninitialized to avoid zeroing
        // the entire record before constructing its fields.
        unsigned char pad_[63];

        // vector::resize requires this even though we only use it to shrink.
        SlotUndo() = default;

        SlotUndo(
            bytes32_t const &slot_key, bytes32_t const &previous_value,
            bool const was_present)
            : key{slot_key}
            , value{previous_value}
            , had_value{was_present}
        {
        }
    };

    static_assert(sizeof(SlotUndo) == 128);

    // Record a new current_ entry so rollback can erase it.
    void journal_created(Address const &address);

    void journal_account(Address const &address, AccountState const &row);
    void
    journal_balance(Address const &address, uint256_t const &previous_value);
    void
    journal_code_hash(Address const &address, bytes32_t const &previous_value);
    void journal_nonce(Address const &address, std::uint64_t previous_value);
    void journal_flag(Address const &address, Undo::Kind kind);
    void journal_warm_slot(Address const &address);
    void journal_slot(
        Address const &address, bytes32_t const &key,
        bytes32_t const *previous_value);
    void journal_transient(
        Address const &address, AccountState const &row, bytes32_t const &key);
    void journal_pages(Address const &address, AccountState const &row);

    // True when a frame is open, i.e. when anything could still roll back.
    [[nodiscard]] bool journalling() const
    {
        // One load where the vector test is two: push and both pops assert
        // undo_marks_.size() == version_, and no journal is written between
        // a pop's mark and its decrement.
        return version_ != 0;
    }

    std::vector<Undo> undo_{};
    std::vector<std::optional<Account>> undo_accounts_{};
    std::vector<bytes32_t> undo_words_{};
    std::vector<std::uint64_t> undo_u64_{};
    std::vector<SlotUndo> undo_slots_{};
    std::vector<PageTracker> undo_pages_{};

    // Save undo_ and logs_ byte offsets for each frame. Rollback recovers
    // payload-vector sizes from payload_index instead of saving them here.
    struct UndoMark
    {
        size_t undo_position;
        size_t log_position;

        // Built through a constructor, as SlotUndo is: an aggregate mark would
        // be zeroed whole before its fields are written.
        UndoMark(size_t const undo_at, size_t const log_at)
            : undo_position{undo_at}
            , log_position{log_at}
        {
        }
    };

    static_assert(sizeof(UndoMark) == 16);

    std::vector<UndoMark> undo_marks_{};

    // Append-only logs; frame marks let rollback discard the appended suffix.
    std::vector<Receipt::Log> logs_{};

    Map<bytes32_t, vm::SharedVarcode> code_{};

    // Open frame count. Match vector sizes and avoid costly 32-bit accesses
    // on ZisK.
    size_t version_{0};

    // Inserts preserve this pointer; rollback clears it before erasing rows.
    // Align cached addresses for ZisK word comparisons.
    alignas(8) Address current_memo_address_{};
    AccountState *current_memo_state_{nullptr};

    // Original rows are never erased; inserts preserve the cached pointer.
    alignas(8) Address original_memo_address_{};
    OriginalAccountState *original_memo_state_{nullptr};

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
    // Reads may reuse the memo but never populate it; only
    // current_account_state sets it.
    [[nodiscard]] AccountState *cached_current_account(Address const &address)
    {
        if (current_memo_state_ != nullptr &&
            address == current_memo_address_) {
            return current_memo_state_;
        }
        return nullptr;
    }

    AccountState const &recent_account_state(Address const &);

    // Return the visible state and its original row without looking up
    // the original again when a current row already exists.
    struct AccountReadRows
    {
        AccountState const *visible;
        OriginalAccountState *original;
    };

    AccountReadRows rows_for_read(Address const &);

    AccountState &current_account_state(Address const &);

    void zero_storage(Address const &, AccountState &);

    // Warm a slot in an already located account.
    template <bool page>
    AccessStatus
    access_storage_of(AccountState &, Address const &, bytes32_t const &key);

    // Read a slot from an account already located in current_.
    template <typename Output>
    [[gnu::always_inline]] inline void current_storage_into(
        AccountState const &, Address const &, bytes32_t const &key,
        Output &out);

    // Keep slow paths out of line. Account arguments come last to preserve
    // sload_into's argument registers when tail-calling these helpers.
    [[gnu::noinline]] AccessStatus sload_cold(
        Address const &, bytes32_t const &key, bool can_pay_cold_access,
        uint256_t &out, AccountState &);

    [[gnu::noinline]] AccessStatus sload_cold_uncached(
        Address const &, bytes32_t const &key, bool can_pay_cold_access,
        uint256_t &out, AccountState &);

    [[gnu::noinline]] AccessStatus sload_read(
        Address const &, bytes32_t const &key, uint256_t &out,
        OriginalAccountState &);

    template <Traits traits>
    [[gnu::noinline]] AccessStatus sload_full(
        Address const &, bytes32_t const &key, bool can_pay_cold_access,
        uint256_t &out);

    [[gnu::always_inline]] inline StorageStatus set_storage_of(
        AccountState &, Address const &, bytes32_t const &key,
        bytes32_t const &value);
    // Null pointers indicate values absent from the corresponding cache.
    [[gnu::always_inline]] inline StorageStatus set_storage_with_cached_values(
        AccountState &, Address const &, bytes32_t const &key,
        bytes32_t const &value, bytes32_t const *stored_value,
        bytes32_t const *cached_original_value);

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

    Map<Address, AccountState> const &current() const;

    Map<bytes32_t, vm::SharedVarcode> const &code() const;

    void push();
    // Grow the mark vector, then retry push with enough capacity.
    [[gnu::noinline, gnu::cold]] void push_after_growing();

    void pop_accept();

    void pop_reject();

    ////////////////////////////////////////

    vm::VM &vm();

public:
    void set_original_nonce(Address const &, uint64_t nonce);

    void set_validate_exact_balance(Address const &);

    ////////////////////////////////////////

    uint256_t get_balance(Address const &);

    uint256_t get_original_balance(Address const &);

    bytes32_t get_original_code_hash(Address const &);

    bool has_code(Address const &address)
    {
        auto const &account = recent_account(address);
        return account.has_value() && account->code_hash != NULL_HASH;
    }

    bool is_destructed(Address const &);

    bool is_current_incarnation(Address const &);

    bytes32_t get_storage(Address const &address, bytes32_t const &key)
    {
        bytes32_t value;
        get_storage_into(address, key, value);
        return bytes32_t{value};
    }

    // Write into the caller's buffer to avoid copies between word types.
    void
    get_storage_into(Address const &, bytes32_t const &key, bytes32_t &out);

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

    // Warm a slot and return its previous access status, with one account
    // lookup. Read the slot into out only if it was warm or
    // can_pay_cold_access is true; the caller charges a cold access before
    // using out.
    template <Traits traits>
    AccessStatus sload_into(
        Address const &, bytes32_t const &key, bool can_pay_cold_access,
        uint256_t &out);

    // Warm a slot and write it, with one account lookup. Skip the write if
    // the slot was cold and can_pay_cold_access is false.
    template <Traits traits>
    vm::runtime::SstoreStatus sstore_into(
        Address const &, bytes32_t const &key, bytes32_t const &value,
        bool can_pay_cold_access);

    ////////////////////////////////////////

    // YP (88)
    void destruct_touched_dead();

    ////////////////////////////////////////

    vm::SharedVarcode read_code(bytes32_t const &code_hash);

    // Borrow the cached shared_ptr without changing its reference count.
    // Use it immediately: a later code lookup may replace the cached value.
    vm::SharedVarcode const &read_code_ref(bytes32_t const &code_hash);

    vm::SharedVarcode get_code(Address const &);

    size_t get_code_size(Address const &);

    size_t copy_code(
        Address const &, size_t offset, uint8_t *buffer, size_t buffer_size);

    struct AccountCode
    {
        bytes32_t const &hash;
        // Null when the account does not exist.
        vm::SharedVarcode const *code;
    };

    // The visible code hash and its code, cached in the account's block entry.
    AccountCode account_code(Address const &);

    // The EIP-7702 delegate, read in place from the cached code: the result of
    // vm::Host::resolve_delegation without copying the code's prefix.
    std::optional<Address> delegate_of(Address const &);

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

    std::vector<Receipt::Log> const &logs();
    // Transfer the logs to the receipt after all frames have closed.
    // Later event processing reads them from the receipt.
    std::vector<Receipt::Log> take_logs();

    void store_log(Receipt::Log const &);
    void store_log(Receipt::Log &&);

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
