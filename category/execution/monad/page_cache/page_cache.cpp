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
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/core/keccak.hpp>
#include <category/core/likely.h>
#include <category/execution/ethereum/core/contract/big_endian.hpp>
#include <category/execution/ethereum/db/db.hpp>
#include <category/execution/ethereum/state2/state_deltas.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/monad/db/storage_page.hpp>
#include <category/execution/monad/page_cache/page_cache.hpp>

#include <ankerl/unordered_dense.h>

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <memory>
#include <vector>

MONAD_ANONYMOUS_NAMESPACE_BEGIN

using namespace page_cache;

// The ticket of an empty way, above every ticket.
constexpr uint64_t EMPTY_WAY = uint64_t{1} << 32;

// Whether a way of the page's set in the table of `epoch` holds the page with
// that epoch.
bool holds(State &state, uint32_t const epoch, bytes32_t const &hash)
{
    Tables const *const tables = state.page_cache_tables();
    uint64_t const set = set_of(hash);
    for (uint64_t way = 0; way < WAYS; ++way) {
        // The tables are written after the last transaction of the block, so
        // the read needs no validation at merge.
        bytes32_t const entry =
            tables != nullptr
                ? tables->slot(table_slot(epoch, set, way))
                : state.read_storage_unvalidated(
                      CACHE_TABLE_ADDRESS, table_slot_key(epoch, set, way));
        if (entry_epoch(entry) == epoch && entry_has_tag(entry, hash)) {
            return true;
        }
    }
    return false;
}

// The slots of the tables while the end of a block updates them: with the
// in-memory tables of the block, the slots it wrote over those at its start,
// and otherwise storage.
class Slots
{
    State &state_;
    Tables const *const tables_;
    ankerl::unordered_dense::map<uint64_t, bytes32_t> written_;

public:
    explicit Slots(State &state)
        : state_{state}
        , tables_{state.page_cache_tables()}
    {
    }

    bytes32_t get(uint64_t const index)
    {
        if (tables_ == nullptr) {
            return state_.get_storage(CACHE_TABLE_ADDRESS, slot_key(index));
        }
        auto const it = written_.find(index);
        return it == written_.end() ? tables_->slot(index) : it->second;
    }

    void set(uint64_t const index, bytes32_t const &entry)
    {
        state_.set_storage(CACHE_TABLE_ADDRESS, slot_key(index), entry);
        if (tables_ != nullptr) {
            written_[index] = entry;
        }
    }
};

void apply_ticket(
    State &state, Slots &slots, uint64_t const block_number,
    bytes32_t const &hash, uint32_t const page_ticket)
{
    uint64_t const set = set_of(hash);
    uint32_t const epoch = epoch_of(group_of(set), block_number);
    // The header of the block created the account; this also loads it.
    MONAD_ASSERT(state.account_exists(CACHE_TABLE_ADDRESS));
    bytes32_t const entry = make_entry(hash, page_ticket, epoch);
    // The way with the highest ticket, the first among equals.
    uint64_t victim = 0;
    uint64_t highest = 0;
    for (uint64_t way = 0; way < WAYS; ++way) {
        uint64_t const index = table_slot(epoch, set, way);
        bytes32_t const stored = slots.get(index);
        uint64_t stored_ticket = EMPTY_WAY;
        if (entry_epoch(stored) == epoch) {
            if (entry_has_tag(stored, hash)) {
                if (page_ticket < entry_ticket(stored)) {
                    slots.set(index, entry);
                }
                return;
            }
            stored_ticket = entry_ticket(stored);
        }
        if (stored_ticket > highest) {
            victim = way;
            highest = stored_ticket;
        }
    }
    if (page_ticket < highest) {
        slots.set(table_slot(epoch, set, victim), entry);
    }
}

MONAD_ANONYMOUS_NAMESPACE_END

MONAD_NAMESPACE_BEGIN

namespace page_cache
{
    uint64_t slot_index(bytes32_t const &key)
    {
        uint64_t const index = load_be_unsafe<uint64_t>(key.bytes + 24);
        MONAD_ASSERT(index < TABLE_SLOTS && slot_key(index) == key);
        return index;
    }

    void Tables::load(Db &db, bytes32_t const &block_id)
    {
        if (block_id_ == block_id) {
            return;
        }
        slots_ = std::make_unique<bytes32_t[]>(TABLE_SLOTS);
        if (auto const account = db.read_account(CACHE_TABLE_ADDRESS)) {
            static_assert(TABLE_SLOTS % storage_page_t::SLOTS == 0);
            for (uint64_t first = 0; first < TABLE_SLOTS;
                 first += storage_page_t::SLOTS) {
                storage_page_t const page = db.read_storage_page(
                    CACHE_TABLE_ADDRESS,
                    account->incarnation,
                    compute_page_key(slot_key(first)));
                for (uint8_t offset = 0; offset < storage_page_t::SLOTS;
                     ++offset) {
                    slots_[first + offset] = page[offset];
                }
            }
        }
        block_id_ = block_id;
    }

    void Tables::advance(bytes32_t const &block_id, StateDeltas const &deltas)
    {
        MONAD_ASSERT(block_id_.has_value());
        StateDeltas::const_accessor it{};
        if (deltas.find(it, CACHE_TABLE_ADDRESS)) {
            for (auto const &[key, value] : it->second.storage) {
                slots_[slot_index(key)] = value.second;
            }
        }
        block_id_ = block_id;
    }

    bytes32_t page_hash(Address const &address, bytes32_t const &page_key)
    {
        uint8_t buf[sizeof(Address) + sizeof(bytes32_t)];
        std::memcpy(buf, address.bytes, sizeof(Address));
        std::memcpy(buf + sizeof(Address), page_key.bytes, sizeof(bytes32_t));
        return to_bytes(keccak256(buf));
    }

    void create_table_account(State &state)
    {
        if (MONAD_UNLIKELY(
                !state.account_has_code_or_nonce(CACHE_TABLE_ADDRESS))) {
            state.create_contract(CACHE_TABLE_ADDRESS);
            state.set_nonce(CACHE_TABLE_ADDRESS, 1);
        }
    }

    bool
    is_cached(State &state, uint64_t const block_number, bytes32_t const &hash)
    {
        uint32_t const epoch = epoch_of(group_of(set_of(hash)), block_number);
        return holds(state, epoch - 1, hash) || holds(state, epoch, hash);
    }

    bool access_cold_page(
        State &state, uint64_t const block_number, Address const &address,
        bytes32_t const &page_key)
    {
        bytes32_t const hash = page_hash(address, page_key);
        // Transactions run in parallel, so the ticket of the first draw is
        // drawn here rather than at the end of the block.
        state.record_page_lookup(
            address,
            page_key,
            Draw{
                .page_hash = hash,
                .first_ticket = ticket(state.page_cache_seed(), hash, 1)});
        return is_cached(state, block_number, hash);
    }

    uint32_t ticket(
        byte_string_view const seed, bytes32_t const &hash, uint32_t const draw)
    {
        byte_string input{seed};
        input.append(hash.bytes, sizeof(hash.bytes));
        u32_be const index{draw};
        input.append(index.bytes, sizeof(index.bytes));
        auto const digest = keccak256(input);
        return load_be_unsafe<uint32_t>(digest.bytes);
    }

    void apply_block_draws(
        State &state, uint64_t const block_number, byte_string_view const seed,
        std::vector<Draw> draws)
    {
        std::ranges::sort(draws, {}, &Draw::page_hash);
        Slots slots{state};
        for (auto it = draws.begin(); it != draws.end();) {
            bytes32_t const hash = it->page_hash;
            auto const end =
                std::find_if(it, draws.end(), [&hash](Draw const &draw) {
                    return draw.page_hash != hash;
                });
            uint32_t lowest = it->first_ticket;
            auto const count = static_cast<uint32_t>(end - it);
            for (uint32_t draw = 2; draw <= count; ++draw) {
                lowest = std::min(lowest, ticket(seed, hash, draw));
            }
            if (lowest < ADMISSION_BOUND) {
                apply_ticket(state, slots, block_number, hash, lowest);
            }
            it = end;
        }
    }
}

MONAD_NAMESPACE_END
