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
#include <category/core/bytes.hpp>
#include <category/core/keccak.hpp>
#include <category/execution/domain/config.hpp>
#include <category/execution/ethereum/state3/state.hpp>

#include <algorithm>
#include <array>
#include <cstdint>

MONAD_DOMAIN_NAMESPACE_BEGIN

// DomainSpoke.sol storage slot indices (category-labs/monad-domains):
//   slot 2: mapping(address target => address policyOwner) policyOwners
//   slot 3: mapping(address target => address policy) accessPolicies
//   slot 8: mapping(address target => CodeAccess access) codeAccess
//   slot 9: mapping(address target => mapping(address reader => bool)) codeReaders
inline constexpr uint8_t DOMAIN_SPOKE_POLICY_OWNERS_SLOT = 2;
inline constexpr uint8_t DOMAIN_SPOKE_ACCESS_POLICIES_SLOT = 3;
inline constexpr uint8_t DOMAIN_SPOKE_CODE_ACCESS_SLOT = 8;
inline constexpr uint8_t DOMAIN_SPOKE_CODE_READERS_SLOT = 9;

enum class CodeAccess : uint8_t
{
    Default = 0,
    Public = 1,
    Private = 2,
};

inline bytes32_t
spoke_mapping_slot(Address const &key, uint8_t const slot_index) noexcept
{
    std::array<uint8_t, 64> encoded{};
    std::copy_n(key.bytes, sizeof(key.bytes), encoded.data() + 12);
    encoded[63] = slot_index;
    return to_bytes(keccak256({encoded.data(), encoded.size()}));
}

inline bytes32_t spoke_nested_mapping_slot(
    Address const &outer_key, Address const &inner_key,
    uint8_t const slot_index) noexcept
{
    bytes32_t const outer = spoke_mapping_slot(outer_key, slot_index);
    std::array<uint8_t, 64> encoded{};
    std::copy_n(inner_key.bytes, sizeof(inner_key.bytes), encoded.data() + 12);
    std::copy_n(outer.bytes, sizeof(outer.bytes), encoded.data() + 32);
    return to_bytes(keccak256({encoded.data(), encoded.size()}));
}

inline Address address_from_slot_word(bytes32_t const &word) noexcept
{
    Address addr{};
    std::copy_n(word.bytes + 12, sizeof(addr.bytes), addr.bytes);
    return addr;
}

// Mirrors DomainSpoke._isCodePrivate(target) using O(1) raw storage reads
// without modifying EIP-2929 warm account or storage sets.
inline bool
is_code_private(State &state, Address const &spoke, Address const &target)
{
    if (!state.account_exists(spoke)) {
        return false;
    }
    bytes32_t const access_word = state.get_storage(
        spoke, spoke_mapping_slot(target, DOMAIN_SPOKE_CODE_ACCESS_SLOT));
    uint8_t const access = access_word.bytes[31];
    if (access == static_cast<uint8_t>(CodeAccess::Public)) {
        return false;
    }
    if (access == static_cast<uint8_t>(CodeAccess::Private)) {
        return true;
    }
    if (access != static_cast<uint8_t>(CodeAccess::Default)) {
        // Unknown enum value: fail closed.
        return true;
    }
    bytes32_t const policy_word = state.get_storage(
        spoke, spoke_mapping_slot(target, DOMAIN_SPOKE_ACCESS_POLICIES_SLOT));
    return address_from_slot_word(policy_word) != Address{};
}

// Mirrors DomainSpoke.canReadCode(actor, target) using O(1) raw storage reads
// without modifying EIP-2929 warm account or storage sets.
inline bool can_read_code(
    State &state, Address const &spoke, Address const &actor,
    Address const &target)
{
    if (actor == target) {
        return true;
    }
    if (!is_code_private(state, spoke, target)) {
        return true;
    }
    bytes32_t const owner_word = state.get_storage(
        spoke, spoke_mapping_slot(target, DOMAIN_SPOKE_POLICY_OWNERS_SLOT));
    Address const policy_owner = address_from_slot_word(owner_word);
    if (policy_owner != Address{} && actor == policy_owner) {
        return true;
    }
    bytes32_t const reader_word = state.get_storage(
        spoke,
        spoke_nested_mapping_slot(
            target, actor, DOMAIN_SPOKE_CODE_READERS_SLOT));
    return reader_word.bytes[31] != 0;
}

MONAD_DOMAIN_NAMESPACE_END
