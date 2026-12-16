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
#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/likely.h>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/db/offset_trie.hpp>
#include <category/execution/ethereum/types/incarnation.hpp>
#include <category/mpt/nibbles_view.hpp>
#include <category/vm/code.hpp>
#include <zkvm/state/slot_map.hpp>

#include <ankerl/unordered_dense.h>

#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>

MONAD_NAMESPACE_BEGIN

namespace zkvm
{
    class Journal;

    // A code of the block's code table. A witness code views its bytes in
    // the input, which outlives the block; its Intercode is built the first
    // time a frame runs it, so a code the block only measures, copies or
    // never reaches takes no heap. A deployed code has its Varcode at once.
    struct CodeEntry
    {
        vm::SharedVarcode varcode;
        byte_string_view bytes;

        std::span<uint8_t const> code() const
        {
            return varcode ? varcode->intercode()->code_span()
                           : std::span<uint8_t const>{bytes};
        }
    };

    // Unproven: the witness proves neither presence nor absence; aborts on use.
    enum class AccountResolution : uint8_t
    {
        Unproven,
        Absent,
        Present,
    };

    // The stamp of accounts decoded from the witness; no transaction's stamp
    // equals it.
    inline Incarnation const WITNESS_INCARNATION{0, 0};

    inline mpt::NibblesView key_path(bytes32_t const &hash)
    {
        return mpt::NibblesView{
            byte_string_view{hash.bytes, sizeof(hash.bytes)}};
    }

    struct SlotState
    {
        bytes32_t key{};
        // keccak(key), set when the slot is resolved or committed.
        bytes32_t key_hash{};
        // Pre-state trie value, zero if absent. Valid once `resolved`.
        bytes32_t block_start{};
        // EIP-2200 original. Meaningful once `written` under the account's
        // current incarnation.
        bytes32_t tx_start{};
        bytes32_t current{};
        // Transaction-local cache of the original; like native
        // State::original_, not rolled back.
        std::optional<bytes32_t> original{};
        // `current` is a surviving write of this transaction. Journalled.
        bool tx_written{false};
        // The account's incarnation at the last write; on a mismatch the slot
        // reads as zero.
        Incarnation incarnation{0, 0};
        // The State epoch that last reset the transaction-scoped fields.
        uint64_t epoch{0};
        bool resolved{false};
        // EIP-2929 warmth.
        bool accessed{false};
        // Block-scoped and sticky: makes the slot a commit candidate.
        bool written{false};
    };

    // EIP-1153. Cleared as a whole per transaction, never erased singly.
    struct TransientSlot
    {
        bytes32_t key{};
        bytes32_t value{};
    };

    // One per address for the whole block. Never moved or erased, so pointers
    // to it stay valid.
    struct AccountState
    {
        // Aborts on an unproven row.
        std::optional<Account> const &account() const
        {
            if (MONAD_UNLIKELY(resolution == AccountResolution::Unproven)) {
                MONAD_ABORT("zkvm State: account not in the witness");
            }
            return account_;
        }

        std::optional<Account> &account()
        {
            if (MONAD_UNLIKELY(resolution == AccountResolution::Unproven)) {
                MONAD_ABORT("zkvm State: account not in the witness");
            }
            return account_;
        }

        // False once the account was destroyed or re-created after the slot's
        // last write.
        bool stamp_is_live(SlotState const &) const;
        // Walks the storage trie once. False if the witness does not prove the
        // slot.
        bool resolve_slot(SlotState &, mpt::OffsetTrie const &) const;
        // Aborts on an unproven slot. The account must be present.
        bytes32_t const &
        current_value(SlotState &, mpt::OffsetTrie const &) const;
        // nullptr for an unproven slot.
        bytes32_t const *
        try_current_value(SlotState &, mpt::OffsetTrie const &) const;
        // EIP-2200 original.
        bytes32_t const &
        tx_original_value(SlotState &, mpt::OffsetTrie const &) const;

        AccountResolution resolution{AccountResolution::Unproven};
        // The State epoch that last reset the transaction-scoped fields.
        uint64_t epoch{0};
        // Transaction-scoped, reset by begin_epoch.
        bool accessed{false};
        bool touched{false};
        bool destructed{false};
        // The account's incarnation at the start of this row's epoch.
        std::optional<Incarnation> original_incarnation{};
        // Block-scoped and sticky: makes the row a commit candidate.
        bool written{false};
        // keccak(address)
        bytes32_t addr_hash{};
        // `leaf` is also the pre-state account, which commit decodes.
        mpt::NodeId leaf{mpt::NULL_ID};
        mpt::NodeId storage_root{mpt::NULL_ID};
        // Code table entry, valid while `resolved_code_hash` equals the
        // account's code hash.
        CodeEntry *code{nullptr};
        bytes32_t resolved_code_hash{};
        SlotMap<SlotState> storage;
        SlotMap<TransientSlot> transient_storage;

    private:
        friend class State;
        friend class Journal;

        // Read through account() unless the row is known to be proven.
        std::optional<Account> account_{};
    };

    // Segmented, so rows never move. Remembers the last row found, since
    // lookups mostly repeat an address.
    class AccountStateMap
    {
        ankerl::unordered_dense::segmented_map<Address, AccountState> map_;
        Address last_address_{};
        AccountState *last_{nullptr};

    public:
        explicit AccountStateMap(size_t const floor)
            : map_{floor}
        {
        }

        struct Found
        {
            AccountState &account_state;
            bool inserted;
        };

        [[nodiscard]] [[gnu::always_inline]] inline Found
        find_or_emplace(Address const &address)
        {
            if (last_ != nullptr && address == last_address_) {
                return {*last_, false};
            }
            auto const [it, inserted] = map_.try_emplace(address);
            last_address_ = address;
            last_ = &it->second;
            return {it->second, inserted};
        }

        [[nodiscard]] size_t size() const noexcept
        {
            return map_.size();
        }

        [[nodiscard]] auto begin() noexcept
        {
            return map_.begin();
        }

        [[nodiscard]] auto end() noexcept
        {
            return map_.end();
        }

        [[nodiscard]] auto begin() const noexcept
        {
            return map_.begin();
        }

        [[nodiscard]] auto end() const noexcept
        {
            return map_.end();
        }
    };

}

MONAD_NAMESPACE_END
