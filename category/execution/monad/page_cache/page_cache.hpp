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
#include <category/execution/ethereum/core/contract/big_endian.hpp>
#include <category/execution/ethereum/state2/state_deltas.hpp>

#include <algorithm>
#include <bit>
#include <cstdint>
#include <memory>
#include <optional>
#include <vector>

// Storage page cache.
//
// The first access to a storage page in a transaction is charged
// cached_storage_cost() instead of cold_storage_cost() if the page is in one
// of two tables in the storage of CACHE_TABLE_ADDRESS. A page is identified
// by h = keccak256(address || page_key). Its set is the low SET_BITS bits of
// h and its tag the first TAG_BYTES bytes. Way w of set s in table t is slot
// (2s + t) * WAYS + w, which holds tag || ticket || epoch.
//
// The sets form GROUPS groups by their top bits. Group g runs epochs of
// EPOCH_LENGTH blocks, group_offset(g) blocks ahead of group 0. In epoch e
// of its group, a page is cached if table (e + 1) mod 2 holds it with epoch
// e - 1, or table e mod 2 holds it with epoch e, as of the start of the
// block.
//
// At the end of a block, a page draws a ticket for each transaction that
// loaded it and did not revert the load, and keeps the lowest. Pages whose
// ticket is below ADMISSION_BOUND are applied to table e mod 2 in ascending
// order of h. A page that holds a way keeps the lower ticket. Otherwise it
// takes the first empty way, or replaces the way with the highest ticket,
// the first among equals, if its own is lower. A way is empty if its epoch
// is not e.

MONAD_NAMESPACE_BEGIN

struct Db;
class State;

// the last 20 bytes of keccak256("MONAD_PAGE_CACHE_TABLE")
inline constexpr Address CACHE_TABLE_ADDRESS =
    0x57aea29a0563cce35736c088cdc890c0ca7a4fe3_address;

namespace page_cache
{
    inline constexpr unsigned SET_BITS = 16;
    inline constexpr uint64_t SETS = uint64_t{1} << SET_BITS;
    inline constexpr uint64_t WAYS = 2;
    inline constexpr unsigned TAG_BYTES = 24;
    inline constexpr unsigned GROUP_BITS = 6;
    inline constexpr uint64_t GROUPS = uint64_t{1} << GROUP_BITS;
    inline constexpr uint64_t EPOCH_LENGTH = 12'000;
    inline constexpr uint32_t ADMISSION_BOUND = uint32_t{1} << 30;

    bytes32_t page_hash(Address const &, bytes32_t const &page_key);

    inline uint64_t set_of(bytes32_t const &hash) noexcept
    {
        static_assert(SET_BITS == 16);
        return load_be_unsafe<uint16_t>(hash.bytes + 30);
    }

    constexpr uint64_t group_of(uint64_t const set) noexcept
    {
        return set >> (SET_BITS - GROUP_BITS);
    }

    constexpr uint64_t group_offset(uint64_t const group) noexcept
    {
        return group * EPOCH_LENGTH / GROUPS;
    }

    // Epochs count from 1. Epoch 0 has no table: it is the epoch of a slot
    // that was never written.
    constexpr uint32_t
    epoch_of(uint64_t const group, uint64_t const block_number) noexcept
    {
        return static_cast<uint32_t>(
            (block_number + group_offset(group)) / EPOCH_LENGTH + 1);
    }

    // The value of a table slot.
    struct Entry
    {
        uint8_t tag[TAG_BYTES];
        u32_be ticket;
        u32_be epoch;
    };

    static_assert(sizeof(Entry) == sizeof(bytes32_t));

    constexpr bytes32_t make_entry(
        bytes32_t const &hash, uint32_t const page_ticket,
        uint32_t const epoch) noexcept
    {
        auto entry = std::bit_cast<Entry>(hash);
        entry.ticket = page_ticket;
        entry.epoch = epoch;
        return std::bit_cast<bytes32_t>(entry);
    }

    constexpr uint32_t entry_ticket(bytes32_t const &entry) noexcept
    {
        return std::bit_cast<Entry>(entry).ticket.native();
    }

    constexpr uint32_t entry_epoch(bytes32_t const &entry) noexcept
    {
        return std::bit_cast<Entry>(entry).epoch.native();
    }

    constexpr bool
    entry_has_tag(bytes32_t const &entry, bytes32_t const &hash) noexcept
    {
        return std::equal(entry.bytes, entry.bytes + TAG_BYTES, hash.bytes);
    }

    constexpr bytes32_t slot_key(uint64_t const index) noexcept
    {
        return bytes32_t{index};
    }

    // The number of slots of both tables.
    inline constexpr uint64_t TABLE_SLOTS = 2 * SETS * WAYS;

    // The index of the slot of a way of a set in the table that holds
    // `epoch`.
    constexpr uint64_t table_slot(
        uint32_t const epoch, uint64_t const set, uint64_t const way) noexcept
    {
        return (2 * set + (epoch & 1)) * WAYS + way;
    }

    constexpr bytes32_t table_slot_key(
        uint32_t const epoch, uint64_t const set, uint64_t const way) noexcept
    {
        return slot_key(table_slot(epoch, set, way));
    }

    // The index of the table slot with this key.
    uint64_t slot_index(bytes32_t const &key);

    // The slots of both tables as of the end of one block, in memory. A
    // block executed on that block reads the tables here instead of in
    // storage.
    class Tables
    {
        std::unique_ptr<bytes32_t[]> slots_;
        std::optional<bytes32_t> block_id_;

    public:
        bytes32_t const &slot(uint64_t const index) const
        {
            return slots_[index];
        }

        // Makes the slots those at the end of block `block_id`, which `db`
        // must be set to, unless they already are.
        void load(Db &db, bytes32_t const &block_id);

        // Moves the slots from the end of the parent of block `block_id` to
        // the end of the block, given the state deltas of the block.
        void advance(bytes32_t const &block_id, StateDeltas const &);
    };

    // A page that a transaction drew, with the ticket of the first draw of
    // the page in the block, which the transaction computes.
    struct Draw
    {
        bytes32_t page_hash;
        uint32_t first_ticket;

        bool operator==(Draw const &) const = default;
    };

    // Creates the account of the tables, with nonce 1 so that it is never
    // removed as empty, unless it has code or a nonce. Runs at the start of
    // every block.
    void create_table_account(State &);

    // Whether either table holds the page, as of the start of the block.
    bool is_cached(State &, uint64_t block_number, bytes32_t const &hash);

    // Records the first access of the transaction to a page, which draws a
    // ticket at the end of the block unless a revert undoes it. Returns
    // whether the page is cached.
    bool access_cold_page(
        State &, uint64_t block_number, Address const &,
        bytes32_t const &page_key);

    // The first 4 bytes of keccak256(seed || hash || draw), with the draw
    // in 4 bytes. A page drawn by k transactions draws 1 to k.
    uint32_t
    ticket(byte_string_view seed, bytes32_t const &hash, uint32_t draw);

    // Applies the draws of a block, one per transaction that drew a page.
    // `seed` must not be known to the block's transactions.
    void apply_block_draws(
        State &, uint64_t block_number, byte_string_view seed,
        std::vector<Draw> draws);
}

MONAD_NAMESPACE_END
