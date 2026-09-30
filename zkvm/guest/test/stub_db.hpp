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

// The database of the guest self-tests that run State over a fixed pre-state:
// test/revert_semantics_test.cpp and test/deferred_gas_test.cpp.

#include <category/core/address.hpp>
#include <category/core/bytes.hpp>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/db/commit_builder.hpp>
#include <category/execution/ethereum/db/db.hpp>
#include <category/execution/ethereum/state2/state_deltas.hpp>
#include <category/vm/vm.hpp>

#include <cstdint>
#include <functional>
#include <optional>

namespace monad::test
{
    // The address whose last byte is n, the others zero.
    inline Address addr(unsigned char const n)
    {
        Address a{};
        a.bytes[19] = n;
        return a;
    }

    // The key whose last byte is n, the others zero.
    inline bytes32_t key(unsigned char const n)
    {
        bytes32_t k{};
        k.bytes[31] = n;
        return k;
    }

    // A pre-state of up to eight accounts and eight slots, found by the last
    // byte of the address and of the key. Everything else answers empty.
    struct StubDb final : Db
    {
        // Fixed arrays avoid std::map runtime helpers unavailable in the guest.
        struct AccountEntry
        {
            unsigned char id;
            Account account;
            bool set;
        };

        struct StorageEntry
        {
            unsigned char id, slot;
            bytes32_t value;
            bool set;
        };

        AccountEntry accounts[8]{};
        StorageEntry storage[8]{};

        void put_account(unsigned char const id, Account const &a)
        {
            for (auto &entry : accounts) {
                if (!entry.set) {
                    entry = {id, a, true};
                    return;
                }
            }
        }

        void put_storage(
            unsigned char const id, unsigned char const slot,
            bytes32_t const &v)
        {
            for (auto &entry : storage) {
                if (!entry.set) {
                    entry = {id, slot, v, true};
                    return;
                }
            }
        }

        bool is_page_encoded() const override
        {
            return false;
        }

        std::optional<Account> read_account(Address const &a) override
        {
            for (auto const &entry : accounts) {
                if (entry.set && entry.id == a.bytes[19]) {
                    return entry.account;
                }
            }
            return std::nullopt;
        }

        bytes32_t
        read_storage(Address const &a, Incarnation, bytes32_t const &k) override
        {
            for (auto const &entry : storage) {
                if (entry.set && entry.id == a.bytes[19] &&
                    entry.slot == k.bytes[31]) {
                    return entry.value;
                }
            }
            return bytes32_t{};
        }

        storage_page_t read_storage_page(
            Address const &, Incarnation, bytes32_t const &) override
        {
            return {};
        }

        vm::SharedIntercode read_code(bytes32_t const &) override
        {
            return {};
        }

        BlockHeader read_eth_header() override
        {
            return {};
        }

        bytes32_t state_root() override
        {
            return {};
        }

        bytes32_t receipts_root() override
        {
            return {};
        }

        bytes32_t transactions_root() override
        {
            return {};
        }

        std::optional<bytes32_t> withdrawals_root() override
        {
            return std::nullopt;
        }

        void set_block_and_prefix(uint64_t, bytes32_t const &) override {}

        void finalize(uint64_t, bytes32_t const &) override {}

        void update_verified_block(uint64_t) override {}

        void update_voted_metadata(uint64_t, bytes32_t const &) override {}

        void update_proposed_metadata(uint64_t, bytes32_t const &) override {}

        uint64_t get_block_number() const override
        {
            return 0;
        }

        void commit(
            bytes32_t const &, CommitBuilder &, BlockHeader const &,
            StateDeltas const &, std::function<void(BlockHeader &)>) override
        {
        }
    };
}
