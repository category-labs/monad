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

#include <category/core/assert.h>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/core/likely.h>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/state3/account_substate.hpp>
#include <category/execution/ethereum/state3/page_tracker.hpp>
#include <category/vm/evm/storage_status.hpp>

// TODO immer known to trigger incorrect warning
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Warray-bounds"
#include <immer/map.hpp>
#pragma GCC diagnostic pop

#include <cstdint>
#include <limits>
#include <optional>
#include <utility>

MONAD_NAMESPACE_BEGIN

class State;
class BlockState;

namespace trace
{
    struct PrestateTracer;
    struct StateDiffTracer;
}

class AccountState : public AccountSubstate
{
public: // TODO
    using StorageMap = immer::map<
        bytes32_t, bytes32_t, ankerl::unordered_dense::hash<monad::bytes32_t>>;

private:
    std::optional<Account> account_{};

    friend class State;
    friend class BlockState;
    friend class OriginalAccountState;

    friend std::optional<Account> const &
    get_account_for_trace(AccountState const &as)
    {
        return as.account_;
    }

public:
    StorageMap storage_{};
    StorageMap transient_storage_{};
    PageTracker page_tracker_{};

    StorageStatus zero_out_key(
        bytes32_t const &key, bytes32_t const &original_value,
        bytes32_t const &current_value);

    StorageStatus set_current_value(
        bytes32_t const &key, bytes32_t const &value,
        bytes32_t const &original_value, bytes32_t const &current_value);

public:
    explicit AccountState(std::optional<Account> &&account)
        : account_{std::move(account)}
    {
    }

    explicit AccountState(std::optional<Account> const &account)
        : account_{account}
    {
    }

    AccountState(AccountState &&) noexcept = default;
    AccountState(AccountState const &) = default;
    AccountState &operator=(AccountState &&) noexcept = default;
    AccountState &operator=(AccountState const &) = default;

    [[nodiscard]] bool has_account() const
    {
        return account_.has_value();
    }

    [[nodiscard]] bytes32_t get_code_hash() const
    {
        if (MONAD_LIKELY(account_.has_value())) {
            return account_->code_hash;
        }
        return NULL_HASH;
    }

    [[nodiscard]] uint64_t get_nonce() const
    {
        if (MONAD_LIKELY(account_.has_value())) {
            return account_->nonce;
        }
        return 0;
    }

    [[nodiscard]] std::optional<Incarnation> get_incarnation() const
    {
        if (MONAD_LIKELY(account_.has_value())) {
            return account_->incarnation;
        }
        return std::nullopt;
    }

    bytes32_t get_transient_storage(bytes32_t const &key) const
    {
        if (auto const *const it = transient_storage_.find(key);
            MONAD_LIKELY(it)) {
            return *it;
        }
        return {};
    }

    StorageStatus set_storage(
        bytes32_t const &key, bytes32_t const &value,
        bytes32_t const &original_value)
    {
        bytes32_t current_value = original_value;
        {
            if (auto const *const it = storage_.find(key); it) {
                current_value = *it;
            }
        }
        if (value == bytes32_t{}) {
            return zero_out_key(key, original_value, current_value);
        }
        return set_current_value(key, value, original_value, current_value);
    }

    void set_transient_storage(bytes32_t const &key, bytes32_t const &value)
    {
        transient_storage_ = transient_storage_.insert({key, value});
    }
};

static_assert(sizeof(AccountState) == 160);

class OriginalAccountState final : public AccountState
{
    // Range of valid balances under relaxed balance validation.
    uint256_t min_balance_{0};
    uint256_t max_balance_{std::numeric_limits<uint256_t>::max()};

public:
    explicit OriginalAccountState(std::optional<Account> &&account)
        : AccountState(std::move(account))
    {
    }

    explicit OriginalAccountState(std::optional<Account> const &account)
        : AccountState{account}
    {
    }

private:
    friend class State;

    [[nodiscard]] uint256_t const &min_balance() const
    {
        return min_balance_;
    }

    [[nodiscard]] uint256_t const &max_balance() const
    {
        return max_balance_;
    }

    void set_validate_exact_balance()
    {
        uint256_t const balance = account_.has_value() ? account_->balance : 0;
        MONAD_ASSERT(min_balance_ <= balance);
        MONAD_ASSERT(balance <= max_balance_);
        min_balance_ = balance;
        max_balance_ = balance;
    }

    uint256_t get_balance_pessimistic()
    {
        set_validate_exact_balance();
        if (account_.has_value()) {
            return account_->balance;
        }
        return 0;
    }

    void set_min_balance(uint256_t const &balance, uint256_t const &limit)
    {
        MONAD_ASSERT(balance >= limit);
        uint256_t const excess = balance - limit;
        uint256_t const original = account_.has_value() ? account_->balance : 0;
        if (excess >= original) {
            return;
        }
        if (original - excess > min_balance_) {
            min_balance_ = original - excess;
        }
    }

    void set_max_balance(uint256_t const &balance, uint256_t const &limit)
    {
        MONAD_ASSERT(balance <= limit);
        uint256_t const room = limit - balance;
        uint256_t const original = account_.has_value() ? account_->balance : 0;
        if (std::numeric_limits<uint256_t>::max() - room < original) {
            return;
        }
        if (original + room < max_balance_) {
            max_balance_ = original + room;
        }
    }
};

MONAD_NAMESPACE_END
