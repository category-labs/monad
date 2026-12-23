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

#include <category/execution/ethereum/access_list_prefetch.hpp>

#include <category/core/address.hpp>
#include <category/core/assert.h>
#include <category/core/bytes.hpp>
#include <category/core/bytes_hash_compare.hpp>
#include <category/core/config.hpp>
#include <category/core/fiber/fiber_group.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>

#include <ankerl/unordered_dense.h>
#include <boost/fiber/future/promise.hpp>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <exception>
#include <memory>
#include <span>
#include <vector>

MONAD_ANONYMOUS_NAMESPACE_BEGIN

struct AddressKey
{
    static constexpr size_t k_bytes = sizeof(Address) + sizeof(bytes32_t);

    uint8_t bytes[k_bytes];

    AddressKey() = default;

    AddressKey(Address const &addr, bytes32_t const &key)
    {
        memcpy(bytes, addr.bytes, sizeof(Address));
        memcpy(&bytes[sizeof(Address)], key.bytes, sizeof(bytes32_t));
    }

    bool operator==(AddressKey const &other) const
    {
        return memcmp(bytes, other.bytes, k_bytes) == 0;
    }
};

// Consecutive runs of `entries` with about equal reads each.
std::vector<std::span<AccessEntry const>> split(
    std::span<AccessEntry const> const entries, size_t const reads,
    size_t const parts)
{
    std::vector<std::span<AccessEntry const>> out;
    size_t const target = (reads + parts - 1) / parts;
    size_t begin = 0;
    size_t weight = 0;
    for (size_t i = 0; i < entries.size(); ++i) {
        weight += 1 + entries[i].keys.size();
        if (weight >= target && out.size() + 1 < parts) {
            out.push_back(entries.subspan(begin, i + 1 - begin));
            begin = i + 1;
            weight = 0;
        }
    }
    if (begin < entries.size()) {
        out.push_back(entries.subspan(begin));
    }
    return out;
}

MONAD_ANONYMOUS_NAMESPACE_END

MONAD_NAMESPACE_BEGIN

AccessListPrefetchCounts prefetch_access_lists(
    std::span<Transaction const> const transactions, BlockState &block_state,
    fiber::FiberGroup &fibers, AccessListPrefetchConfig const &config)
{
    MONAD_ASSERT(config.max_parts > 0 && config.min_reads_per_part > 0);

    AccessList entries;
    ankerl::unordered_dense::map<Address, size_t> entry_index;
    ankerl::unordered_dense::set<AddressKey, BytesHashCompare<AddressKey>>
        listed_keys;
    for (Transaction const &tx : transactions) {
        for (AccessEntry const &ae : tx.access_list) {
            auto const [it, inserted] =
                entry_index.try_emplace(ae.a, entries.size());
            if (inserted) {
                entries.push_back(AccessEntry{.a = ae.a, .keys = {}});
            }
            auto &keys = entries[it->second].keys;
            for (bytes32_t const &key : ae.keys) {
                if (listed_keys.emplace(ae.a, key).second) {
                    keys.push_back(key);
                }
            }
        }
    }
    AccessListPrefetchCounts const counts{
        .accounts = entries.size(), .keys = listed_keys.size()};

    size_t const reads = counts.accounts + counts.keys;
    size_t const parts = std::clamp<size_t>(
        reads / config.min_reads_per_part, 1, config.max_parts);
    auto const runs = split(entries, reads, parts);
    if (runs.size() <= 1) {
        block_state.prefetch(entries);
        return counts;
    }

    // Shared with the tasks, which may still be inside set_value when the
    // wait below returns.
    std::shared_ptr<boost::fibers::promise<void>[]> const promises{
        new boost::fibers::promise<void>[runs.size() - 1]};
    for (size_t i = 1; i < runs.size(); ++i) {
        fibers.submit(0, [promises, i, run = runs[i], &block_state] {
            auto &promise = promises[static_cast<std::ptrdiff_t>(i - 1)];
            try {
                block_state.prefetch(run);
                promise.set_value();
            }
            catch (...) {
                promise.set_exception(std::current_exception());
            }
        });
    }
    std::exception_ptr first_exception = nullptr;
    try {
        block_state.prefetch(runs.front());
    }
    catch (...) {
        first_exception = std::current_exception();
    }
    for (size_t i = 0; i + 1 < runs.size(); ++i) {
        auto const e = promises[static_cast<std::ptrdiff_t>(i)]
                           .get_future()
                           .get_exception_ptr();
        if (e && !first_exception) {
            first_exception = e;
        }
    }
    if (first_exception) {
        std::rethrow_exception(first_exception);
    }
    return counts;
}

MONAD_NAMESPACE_END
