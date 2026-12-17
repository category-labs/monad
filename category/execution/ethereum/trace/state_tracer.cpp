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

#include <category/core/address.hpp>
#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/cases.hpp>
#include <category/core/config.hpp>
#include <category/core/hex.hpp>
#include <category/core/int.hpp>
#include <category/core/likely.h>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/precompiles.hpp>
#include <category/execution/ethereum/state2/state_deltas.hpp>
#include <category/execution/ethereum/state3/account_state.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/monad/db/storage_page.hpp>
#include <category/execution/monad/reserve_balance/reserve_balance_contract.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/traits.hpp>

#include <ankerl/unordered_dense.h>
#include <nlohmann/json.hpp>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <span>
#include <string>
#include <utility>
#include <variant>
#include <vector>

MONAD_NAMESPACE_BEGIN

namespace trace
{
    using json = nlohmann::json;

    template <size_t N>
    std::string bytes_to_hex(uint8_t const (&input)[N])
    {
        return std::format("0x{}", to_hex(to_byte_string_view(input)));
    }

    std::string byte_string_to_hex(byte_string_view const view)
    {
        return std::format("0x{}", to_hex(view));
    }

    bool PrestateTracer::retain_beneficiary(State const &state) const
    {
        // The following logic determines whether to include the beneficiary in
        // the prestate trace. Since the Shanghai revision, we access the
        // beneficiary before execution, which causes the beneficiary to show up
        // in the prestate trace, even if it did not participate in the block.

        // First check that the beneficiary is in the `original` accounts and
        // `current` accounts. If not, then just return.
        auto const orig_it = state.original().find(beneficiary_);
        auto const curr_it = state.current().find(beneficiary_);
        if (orig_it == state.original().end() ||
            curr_it == state.current().end()) {
            return true;
        }

        OriginalAccountState const &original_state = orig_it->second;
        AccountState const &current_state = curr_it->second.recent();

        // If the original state has no account, then the beneficiary was
        // created during the block and if the current state has an account,
        // then it means that the account is still alive. Thus we must retain it
        // in the prestate trace.
        if (!original_state.has_account() && current_state.has_account()) {
            return true;
        }

        // If neither the original state or the current state have an account,
        // then the beneficiary was created and destroyed during the block,
        // hence we omit it from the prestate trace.
        if (!original_state.has_account() && !current_state.has_account()) {
            return false;
        }

        // If the current state has no account, then the beneficiary was
        // destroyed during the block. Thus we must retain it in the prestate
        // trace.
        if (!current_state.has_account()) {
            return true;
        }

        Account const &original =
            get_account_for_trace(orig_it->second).value();
        Account const &current =
            get_account_for_trace(curr_it->second.recent()).value();

        // If `original` and `current` are the same and *have* empty storages,
        // then it must be that the beneficiary did not participate in the block
        // and show up here because of the pre-execution access. Therefore we
        // can omit the beneficiary account from the prestate trace.
        if (original == current &&
            // NOTE(dhil): We piggyback on the fact that the `storage_`
            // is lazily populated, i.e. a slot binding appears only if
            // the slot has been read or written to during execution.
            original_state.storage_.empty() && current_state.storage_.empty()) {
            return false;
        }

        // Otherwise the beneficiary must have participate in the block.
        return true;
    }

    void PrestateTracer::encode(
        Map<Address, OriginalAccountState> const &prestate, State &state)
    {
        state_to_json(
            prestate,
            state,
            retain_beneficiary(state) ? std::nullopt
                                      : std::optional<Address>{beneficiary_},
            storage_);
    }

    StorageDeltas generate_storage_deltas(
        AccountState::StorageMap const &original,
        AccountState::StorageMap const &current)
    {
        StorageDeltas deltas{};
        for (auto const &[key, value] : current) {
            auto const *it = original.find(key);
            MONAD_ASSERT(it != nullptr);
            if (value != *it) {
                deltas.emplace(key, std::make_pair(*it, value));
            }
        }
        return deltas;
    }

    StateDeltas StateDiffTracer::trace(State const &state)
    {
        StateDeltas state_deltas{};

        auto const &current = state.current();
        auto const &original = state.original();

        for (auto const &[address, current_stack] : current) {
            auto const it = original.find(address);
            MONAD_ASSERT(it != original.end());

            // Possible diff.
            auto const &current_account_state = current_stack.recent();
            auto const &current_account =
                get_account_for_trace(current_account_state);
            auto const &current_storage = current_account_state.storage_;
            auto const &original_account_state = it->second;
            auto const &original_account =
                get_account_for_trace(original_account_state);
            auto const &original_storage = original_account_state.storage_;

            // Nothing to do if the account has been created and destructed
            // during the same tx.
            if (!original_account.has_value() && !current_account.has_value()) {
                continue;
            }

            StateDelta state_delta{
                .account = {original_account, current_account},
                .storage =
                    generate_storage_deltas(original_storage, current_storage)};
            state_deltas.emplace(address, std::move(state_delta));
        }
        return state_deltas;
    }

    void StateDiffTracer::encode(StateDeltas const &state_deltas, State &state)
    {
        state_deltas_to_json(state_deltas, state, storage_);
    }

    AccessListTracer::AccessListTracer(
        nlohmann::json &storage, Address const &sender,
        Address const &beneficiary, std::optional<Address> const &to)
        : storage_(storage)
    {
        excluded_addresses_.insert(RESERVE_BALANCE_CA);
        excluded_addresses_.insert(sender);
        excluded_addresses_.insert(beneficiary);

        if (to.has_value()) {
            excluded_addresses_.insert(*to);
        }
    }

    void AccessListTracer::exclude_authorities(
        std::span<std::optional<Address> const> const authorities)
    {
        for (auto const &authority : authorities) {
            if (authority.has_value()) {
                excluded_addresses_.insert(*authority);
            }
        }
    }

    void AccessListTracer::capture_accesses(
        Address const &address, AccountState const &account_state)
    {
        auto &storage_keys = accesses_[address];
        for (auto const &key : account_state.get_accessed_storage()) {
            storage_keys.insert(key);
        }
    }

    void AccessListTracer::capture_accesses(State const &state)
    {
        for (auto const &[address, current_stack] : state.current()) {
            capture_accesses(address, current_stack.recent());
        }
    }

    void AccessListTracer::capture_rejected_frame_accesses(State const &state)
    {
        auto const &current = state.current();
        for (auto const &address : state.current_frame_dirty_accounts()) {
            auto const it = current.find(address);
            MONAD_ASSERT(it != current.end());
            capture_accesses(address, it->second.recent());
        }
    }

    void AccessListTracer::reset()
    {
        accesses_.clear();
    }

    template <Traits traits>
    void AccessListTracer::encode(State &state)
    {
        // Merge accepted-frame accesses still visible in State with any
        // failed-frame accesses captured before rollback.
        capture_accesses(state);

        struct AccessListEntry
        {
            Address address;
            std::vector<bytes32_t> storage_keys;
        };

        std::vector<AccessListEntry> entries;
        entries.reserve(accesses_.size());
        for (auto const &[address, storage_keys] : accesses_) {
            auto &entry = entries.emplace_back();
            entry.address = address;
            // Match go-ethereum's access-list tracer output order: storage
            // keys are sorted within each address, then entries are sorted by
            // address below.
            entry.storage_keys.assign(storage_keys.begin(), storage_keys.end());
            std::ranges::sort(entry.storage_keys);
            if constexpr (traits::mip_8_active()) {
                // Under page-gas (MIP-8), warming one slot warms all 128 slots
                // on its page, so keep only one representative per page. The
                // keys are already sorted ascending, so each page's slots are
                // contiguous and unique() retains the first (= minimum) of
                // each run -- avoiding charging users for redundant entries.
                auto const dups = std::ranges::unique(
                    entry.storage_keys, {}, compute_page_key);
                entry.storage_keys.erase(dups.begin(), dups.end());
            }
        }
        std::ranges::sort(entries, {}, &AccessListEntry::address);

        auto access_list = json::array();
        for (auto const &[address, storage_keys] : entries) {
            // If an address is excluded because it's always considered warm, we
            // still want to include it in the access list if it's had storage
            // keys set by this transaction.
            if (storage_keys.empty() &&
                should_exclude_address<traits>(address)) {
                continue;
            }

            auto keys = json::array();
            for (auto const &key : storage_keys) {
                keys.push_back(bytes_to_hex(key.bytes));
            }

            access_list.push_back(json::object({
                {"address", bytes_to_hex(address.bytes)},
                {"storageKeys", std::move(keys)},
            }));
        }

        storage_ = std::move(access_list);
    }

    EXPLICIT_TRAITS_MEMBER(AccessListTracer::encode);

    template <Traits traits>
    bool AccessListTracer::should_exclude_address(Address const &addr) const
    {
        return excluded_addresses_.contains(addr) ||
               is_precompile<traits>(addr);
    }

    EXPLICIT_TRAITS_MEMBER(AccessListTracer::should_exclude_address);

    void on_frame_reject(StateTracer &tracer, State &state)
    {
        if (auto *access_list = std::get_if<AccessListTracer>(&tracer)) {
            access_list->capture_rejected_frame_accesses(state);
        }
    }

    void reset(StateTracer &tracer)
    {
        if (auto *access_list = std::get_if<AccessListTracer>(&tracer)) {
            access_list->reset();
        }
    }

    void exclude_authorities(
        StateTracer &tracer,
        std::span<std::optional<Address> const> const authorities)
    {
        if (auto *access_list = std::get_if<AccessListTracer>(&tracer)) {
            access_list->exclude_authorities(authorities);
        }
    }

    template <Traits traits>
    void run_tracer(StateTracer &tracer, State &state)
    {
        return std::visit(
            Cases{
                [](std::monostate) {},
                [&state](PrestateTracer &prestate) {
                    prestate.encode(state.original(), state);
                },
                [&state](StateDiffTracer &statediff) {
                    statediff.encode(statediff.trace(state), state);
                },
                [&state](AccessListTracer &access_list) {
                    access_list.encode<traits>(state);
                },
                [](CodeTracer &) {}},
            tracer);
    }

    EXPLICIT_TRAITS(run_tracer);

    // Json serialization
    json storage_to_json(AccountState::StorageMap const &storage)
    {
        json res = json::object();
        for (auto const &[key, value] : storage) {
            auto const key_json = bytes_to_hex(key.bytes);
            auto const value_json = bytes_to_hex(value.bytes);
            res[key_json] = value_json;
        }
        return res;
    }

    json account_to_json(std::optional<Account> const &account, State &state)
    {
        json res = json::object();
        if (MONAD_UNLIKELY(!account.has_value())) {
            // If account is created, then only show 'balance = "0x0"'
            res["balance"] = "0x0";
        }
        else {
            res["balance"] =
                std::format("0x{}", to_string(account->balance, 16));
            if (account->code_hash != NULL_HASH) {
                auto const icode =
                    state.read_code(account->code_hash)->intercode();
                res["code"] = byte_string_to_hex(
                    byte_string_view(icode->code(), *icode->code_size()));
            }
            // nonce == 0 is not included in the output.
            if (account->nonce != 0) {
                res["nonce"] = account->nonce; // decimal format
            }
        }
        return res;
    }

    json PrestateTracer::account_state_to_json(
        OriginalAccountState const &as, State &state)
    {
        auto const &account = get_account_for_trace(as);
        auto const &storage = as.storage_;
        json res = account_to_json(account, state);
        if (!storage.empty() && account.has_value()) {
            json storage_result = storage_to_json(storage);
            // It is possible for `storage_to_json(storage)` to return an empty
            // object for a non-empty `storage`. It happens when the `storage`
            // contains zero values only.
            if (!storage_result.empty()) {
                res["storage"] = std::move(storage_result);
            }
        }
        return res;
    }

    json PrestateTracer::reserve_balance_state_to_json(
        OriginalAccountState const &original_reserve_balance_state,
        State &state)
    {
        json result; // initially (json) `null`.
        // Exclude the reserve balance contract from the prestate trace if there
        // were no storage changes.
        auto const curr_it = state.current().find(RESERVE_BALANCE_CA);
        if (curr_it == state.current().end()) {
            return result;
        }

        AccountState const &current_state = curr_it->second.recent();
        StorageDeltas const storage_deltas = generate_storage_deltas(
            original_reserve_balance_state.storage_, current_state.storage_);

        // If there are no storage deltas, then return `null`.
        if (storage_deltas.empty()) {
            return result;
        }

        for (auto const &[key, values] : storage_deltas) {
            auto const &[original_value, _] = values;
            if (original_value == bytes32_t{}) {
                // Zero values should not appear in the output.
                continue;
            }
            auto const key_json = bytes_to_hex(key.bytes);
            result["storage"][key_json] = bytes_to_hex(original_value.bytes);
        }

        // If the original storage values were all zeroes, then return the
        // `null`.
        if (result.is_null()) {
            return result;
        }

        // Otherwise construct the reserve balance contract entry.
        json entry = account_to_json(
            get_account_for_trace(original_reserve_balance_state), state);
        entry["storage"] = std::move(result["storage"]);
        return entry;
    }

    void PrestateTracer::state_to_json(
        Map<Address, OriginalAccountState> const &trace, State &state,
        std::optional<Address> const &beneficiary, json &result)
    {
        for (auto const &[address, account_state] : trace) {
            // Skip beneficiary account, if present
            if (address == beneficiary) {
                continue;
            }

            // We handle the reserve balance contract specially
            if (address == RESERVE_BALANCE_CA) {
                if (auto entry =
                        reserve_balance_state_to_json(account_state, state);
                    !entry.is_null()) {
                    result[bytes_to_hex(RESERVE_BALANCE_CA.bytes)] = entry;
                }
                continue;
            }

            // TODO: Because this address is "touched". Should we keep this for
            // monad?
            if (MONAD_UNLIKELY(address == monad::ripemd_address)) {
                continue;
            }
            auto const key = bytes_to_hex(address.bytes);
            result[key] = account_state_to_json(account_state, state);
        }
    }

    json PrestateTracer::state_to_json(
        Map<Address, OriginalAccountState> const &trace, State &state,
        std::optional<Address> const &beneficiary)
    {
        json result = json::object();
        state_to_json(trace, state, beneficiary, result);
        return result;
    }

    void state_to_json(
        Map<Address, OriginalAccountState> const &trace, State &state,
        std::optional<Address> const &beneficiary, json &result)
    {
        PrestateTracer::state_to_json(trace, state, beneficiary, result);
    }

    json state_to_json(
        Map<Address, OriginalAccountState> const &trace, State &state,
        std::optional<Address> const &beneficiary)
    {
        return PrestateTracer::state_to_json(trace, state, beneficiary);
    }

    void state_deltas_to_json(
        StateDeltas const &state_deltas, State &state, json &result)
    {
        json pre = json::object();
        json post = json::object();
        for (auto const &[address, state_delta] : state_deltas) {
            if (address == RESERVE_BALANCE_CA && state_delta.storage.empty()) {
                // Skip the reserve balance contract, if there are no storage
                // changes. This has the effect that creation/deletion of the
                // reserve balance contract do not show up in the statediff
                // trace, but this is OK, since it is a built-in write-only
                // contract.
                continue;
            }

            auto const address_key = bytes_to_hex(address.bytes);

            // Account
            {
                auto const &original_account = state_delta.account.first;
                auto const &current_account = state_delta.account.second;

                // Specification (copied from
                // https://geth.ethereum.org/docs/developers/evm-tracing/built-in-tracers)

                // * The accounts in the pre object will still contain all of
                // their basic fields—nonce, balance, and code—even if those
                // fields have not been modified. Storage slots, however, are an
                // exception. Only non-empty slots that have been modified will
                // be included. In other words, if a new slot was written to, it
                // will not appear in the pre object.

                // * The post object is more selective - it only contains the
                // specific fields that were actually modified during the
                // transaction. For example, if only the storage was modified,
                // post will not include unchanged fields like nonce, balance,
                // or code.

                // * Deletion operations are represented by:
                //   - Account selfdestruct: Account appears in pre but not in
                //     post. Under EIP-8246 one holding a balance is preserved
                //     and appears in both, with nonce 0 and no code.
                //   - Storage clearing (setting a storage value to zero is also
                //     treated as clearing): Storage slot appears in pre but not
                //     in post

                // * Insertion operations are represented by:
                //   - New account creation: Account appears in post but not in
                //     pre
                //   - New storage slot: Storage slot appears in post but not in
                //     pre

                if (!original_account.has_value() &&
                    current_account.has_value()) {
                    // Case: Account created.
                    post[address_key] = account_to_json(current_account, state);
                }
                else if (
                    original_account.has_value() &&
                    !current_account.has_value()) {
                    // Case: Account deleted.
                    pre[address_key] = account_to_json(original_account, state);
                }
                else {
                    // SAFETY: By construction of StateDeltas (assuming they
                    // were constructed by the statediff tracer) cannot contain
                    // the pattern (null, null).
                    MONAD_ASSERT(original_account.has_value());
                    MONAD_ASSERT(current_account.has_value());

                    if (original_account->balance != current_account->balance) {
                        post[address_key]["balance"] = std::format(
                            "0x{}", to_string(current_account->balance, 16));
                    }
                    if (original_account->code_hash !=
                        current_account->code_hash) {
                        auto const icode =
                            state.read_code(current_account->code_hash)
                                ->intercode();
                        post[address_key]["code"] =
                            byte_string_to_hex(byte_string_view(
                                icode->code(), *icode->code_size()));
                    }
                    // TODO: Geth has begun including code_hash aswell.
                    if (original_account->nonce != current_account->nonce) {
                        post[address_key]["nonce"] = current_account->nonce;
                    }

                    if (state_delta.storage.empty() &&
                        !post.contains(address_key)) {
                        continue;
                    }
                    pre[address_key] = account_to_json(original_account, state);
                }
            }
            // Storage
            {
                json pre_storage = json::object();
                json post_storage = json::object();
                for (auto const &[key, storage_delta] : state_delta.storage) {
                    auto const key_json = bytes_to_hex(key.bytes);
                    auto const &original_storage = storage_delta.first;
                    auto const &current_storage = storage_delta.second;
                    if (MONAD_LIKELY(original_storage != bytes32_t{})) {
                        pre_storage[key_json] =
                            bytes_to_hex(original_storage.bytes);
                    }
                    if (MONAD_LIKELY(current_storage != bytes32_t{})) {
                        post_storage[key_json] =
                            bytes_to_hex(current_storage.bytes);
                    }
                }
                if (!pre_storage.empty()) {
                    pre[address_key]["storage"] = std::move(pre_storage);
                }
                if (!post_storage.empty()) {
                    post[address_key]["storage"] = std::move(post_storage);
                }
            }
        }
        result["pre"] = std::move(pre);
        result["post"] = std::move(post);
    }

    json state_deltas_to_json(StateDeltas const &state_deltas, State &state)
    {
        json result = json::object();
        state_deltas_to_json(state_deltas, state, result);
        return result;
    }
}

MONAD_NAMESPACE_END
