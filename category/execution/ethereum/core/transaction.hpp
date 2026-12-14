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

#include <category/core/config.hpp>

#include <category/core/address.hpp>
#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/int.hpp>
#include <category/execution/ethereum/core/signature.hpp>

#include <algorithm>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <vector>

MONAD_NAMESPACE_BEGIN

enum class TransactionType : char
{
    legacy = 0,
    eip2930,
    eip1559,
    eip4844,
    eip7702,
    LAST_ETHEREUM,
    monad = 0x40,
};

struct AccessEntry
{
    Address a{};
    std::vector<bytes32_t> keys{};

    friend bool operator==(AccessEntry const &, AccessEntry const &) = default;
};

static_assert(sizeof(AccessEntry) == 48);
static_assert(alignof(AccessEntry) == 8);

using AccessList = std::vector<AccessEntry>;

static_assert(sizeof(AccessList) == 24);
static_assert(alignof(AccessList) == 8);

struct AuthorizationEntry
{
    SignatureAndChain sc{};
    Address address{};
    uint64_t nonce{};

    friend bool operator==(
        AuthorizationEntry const &, AuthorizationEntry const &) = default;
};

static_assert(sizeof(AuthorizationEntry) == 144);
static_assert(alignof(AuthorizationEntry) == 8);

std::optional<Address> recover_authority(AuthorizationEntry const &);

using AuthorizationList = std::vector<AuthorizationEntry>;

static_assert(sizeof(AuthorizationList) == 24);
static_assert(alignof(AuthorizationList) == 8);

// The FLEX_AUTH feature (0x0b) of a type 0x40 transaction: an authentication
// scheme, its public parameters (the public key) and its authentication data
// (the signature)
struct FlexAuth
{
    uint8_t scheme_id{};
    byte_string pp{};
    byte_string auth_data{};

    friend bool operator==(FlexAuth const &, FlexAuth const &) = default;
};

// Holds a FLEX_AUTH feature out of line, since most transactions carry none.
// Copies share the immutable value; comparison is by value.
class FlexAuthBox
{
    std::shared_ptr<FlexAuth const> value_{};

public:
    FlexAuthBox() = default;

    explicit FlexAuthBox(FlexAuth &&value)
        : value_{std::make_shared<FlexAuth const>(std::move(value))}
    {
    }

    bool has_value() const noexcept
    {
        return value_ != nullptr;
    }

    FlexAuth const &operator*() const noexcept
    {
        MONAD_ASSERT(value_ != nullptr);
        return *value_;
    }

    FlexAuth const *operator->() const noexcept
    {
        return &**this;
    }

    friend bool operator==(FlexAuthBox const &a, FlexAuthBox const &b) noexcept
    {
        return a.value_ == b.value_ ||
               (a.value_ != nullptr && b.value_ != nullptr &&
                *a.value_ == *b.value_);
    }
};

struct Transaction
{
    SignatureAndChain sc{};
    uint64_t nonce{};
    uint256_t max_fee_per_gas{}; // gas_price
    uint64_t gas_limit{};
    uint256_t value{};
    std::optional<Address> to{};
    TransactionType type{};
    // Decoding sets this bit for every signed access list, including an empty
    // one. For constructed transactions, nonempty entries also imply presence.
    bool monad_access_list_present{};
    // Type 0x40 SENDER feature (0x0c): the account the transaction declares
    // as its sender. It is untrusted: recover_sender authenticates the
    // transaction and fails unless it produces exactly this address.
    std::optional<Address> declared_sender{};
    byte_string data{};
    AccessList access_list{};
    uint256_t max_priority_fee_per_gas{};
    uint256_t max_fee_per_blob_gas{};
    std::vector<bytes32_t> blob_versioned_hashes{};
    AuthorizationList authorization_list{};
    // Type 0x40 FLEX_AUTH feature (0x0b). It replaces the ECDSA signature, so
    // `sc.signature` stays zero when it is present.
    FlexAuthBox flex_auth{};

    constexpr bool has_monad_access_list() const noexcept
    {
        return type == TransactionType::monad &&
               (monad_access_list_present || !access_list.empty());
    }

    constexpr bool has_declared_sender() const noexcept
    {
        return type == TransactionType::monad && declared_sender.has_value();
    }

    bool has_flex_auth() const noexcept
    {
        return type == TransactionType::monad && flex_auth.has_value();
    }

    friend bool operator==(Transaction const &, Transaction const &) = default;
};

static_assert(sizeof(Transaction) == 424);
static_assert(alignof(Transaction) == 8);

// The address an account controlled by `pp` under `scheme_id` has:
// keccak256(scheme_id || pp)[12:]
Address flex_auth_address(uint8_t scheme_id, byte_string_view pp);

// The authenticated sender. For FLEX_AUTH: the scheme is known and the key
// and signature have its lengths, SENDER is the address of the key, and the
// signature verifies, checked in that order. For an ECDSA signature: the
// recovered signer, which a SENDER feature must name.
std::optional<Address> recover_sender(Transaction const &);

MONAD_NAMESPACE_END
