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
#include <category/core/is_specialization_of.hpp>
#include <category/vm/evm/monad/revision.h>
#include <category/vm/evm/revision.hpp>

#include <cstddef>

#include <concepts>
#include <cstdint>
#include <limits>

namespace monad
{
    namespace constants
    {
        inline constexpr EvmRevision EARLIEST_SUPPORTED_EVM_FORK =
            EvmRevision::Berlin;

        // The latest EVM fork whose execution semantics are implemented. Later
        // forks may exist in the EvmRevision enum (so the dispatch
        // infrastructure — explicit instantiations, switch cases, opcode and
        // storage tables — is in place) but are not yet wired up behaviorally.
        // Such forks are excluded from the typed-revision test matrices and
        // must not be run through the reference VM.
        inline constexpr EvmRevision LATEST_SUPPORTED_EVM_FORK =
            EvmRevision::Amsterdam;

        // The latest fork supported by the reference implementation,
        // used for differential tests.
        inline constexpr EvmRevision LATEST_REFERENCE_REVISION =
            EvmRevision::Osaka;

        inline constexpr size_t MAX_CODE_SIZE_EIP170 = 24 * 1024; // 0x6000
        inline constexpr size_t MAX_INITCODE_SIZE_EIP3860 =
            2 * MAX_CODE_SIZE_EIP170; // 0xC000

        inline constexpr size_t MAX_CODE_SIZE_MONAD_TWO = 128 * 1024;
        inline constexpr size_t MAX_INITCODE_SIZE_MONAD_FOUR =
            2 * MAX_CODE_SIZE_MONAD_TWO;
    }

    namespace detail
    {
        // Mirrors LLVM's AnalysisKey: a Traits specialization carries one
        // static member of this type, and the address of that member is its
        // opaque unique id (see the id() contract on the Traits concept).
        struct alignas(8) TraitsKey
        {
        };
    }

    template <typename T>
    concept Traits = requires() {
        requires sizeof(T) == 1;
        { T::evm_rev() } -> std::same_as<EvmRevision>;

        // Feature flags

        { T::eip_1153_active() } -> std::same_as<bool>;
        { T::eip_1559_header_active() } -> std::same_as<bool>;
        { T::eip_2537_active() } -> std::same_as<bool>;
        { T::eip_2935_active() } -> std::same_as<bool>;
        { T::eip_3198_active() } -> std::same_as<bool>;
        { T::eip_3529_active() } -> std::same_as<bool>;
        { T::eip_3541_active() } -> std::same_as<bool>;
        { T::eip_3651_active() } -> std::same_as<bool>;
        { T::eip_3675_active() } -> std::same_as<bool>;
        { T::eip_3855_active() } -> std::same_as<bool>;
        { T::eip_3860_active() } -> std::same_as<bool>;
        { T::eip_4399_active() } -> std::same_as<bool>;
        { T::eip_4788_active() } -> std::same_as<bool>;
        { T::eip_4844_active() } -> std::same_as<bool>;
        { T::eip_4844_header_active() } -> std::same_as<bool>;
        { T::eip_4844_opcodes_active() } -> std::same_as<bool>;
        { T::eip_4844_precompile_active() } -> std::same_as<bool>;
        { T::eip_4895_active() } -> std::same_as<bool>;
        { T::eip_5656_active() } -> std::same_as<bool>;
        { T::eip_6780_active() } -> std::same_as<bool>;
        { T::eip_7623_active() } -> std::same_as<bool>;
        { T::eip_7685_active() } -> std::same_as<bool>;
        { T::eip_7685_header_active() } -> std::same_as<bool>;
        { T::eip_7691_active() } -> std::same_as<bool>;
        { T::eip_7702_active() } -> std::same_as<bool>;
        { T::eip_7708_active() } -> std::same_as<bool>;
        { T::eip_7823_active() } -> std::same_as<bool>;
        { T::eip_7843_active() } -> std::same_as<bool>;
        { T::eip_7883_active() } -> std::same_as<bool>;
        { T::eip_7918_active() } -> std::same_as<bool>;
        { T::eip_7928_active() } -> std::same_as<bool>;
        { T::eip_7939_active() } -> std::same_as<bool>;
        { T::eip_7951_active() } -> std::same_as<bool>;
        { T::eip_7981_active() } -> std::same_as<bool>;
        { T::eip_8024_active() } -> std::same_as<bool>;
        { T::eip_8246_active() } -> std::same_as<bool>;
        { T::mip_3_active() } -> std::same_as<bool>;
        { T::mip_4_active() } -> std::same_as<bool>;
        { T::mip_8_active() } -> std::same_as<bool>;
        { T::mip_11_active() } -> std::same_as<bool>;
        { T::monad_tx_active() } -> std::same_as<bool>;
        { T::flex_auth_active() } -> std::same_as<bool>;
        { T::flex_auth_schemes() } -> std::same_as<uint32_t>;
        { T::mip_24_active() } -> std::same_as<bool>;
        { T::can_create_inside_delegated() } -> std::same_as<bool>;
        { T::charges_gas_limit() } -> std::same_as<bool>;
        { T::bumps_nonce_on_unfunded_create() } -> std::same_as<bool>;

        // Constants
        { T::max_code_size() } -> std::same_as<size_t>;
        { T::max_initcode_size() } -> std::same_as<size_t>;
        { T::cold_account_cost() } -> std::same_as<int64_t>;
        { T::cold_storage_cost() } -> std::same_as<int64_t>;
        { T::base_sstore_cost() } -> std::same_as<int64_t>;

        // Instead of storing a revision, caches should identify revision
        // changes by storing the opaque value returned by this method. No
        // two chain specializations will return the same value, but no
        // further semantics should be associated with the return value.
        { T::id() } -> std::same_as<uint64_t>;
    };

    template <EvmRevision Rev>
    struct EvmTraits
    {
        static_assert(
            Rev >= EvmRevision::Berlin, "EVM revision is not supported");

        static consteval EvmRevision evm_rev() noexcept
        {
            return Rev;
        }

        static consteval bool eip_1153_active() noexcept
        {
            return Rev >= EvmRevision::Cancun;
        }

        static consteval bool eip_1559_header_active() noexcept
        {
            return Rev >= EvmRevision::London;
        }

        static consteval bool eip_2537_active() noexcept
        {
            return Rev >= EvmRevision::Prague;
        }

        static consteval bool eip_2935_active() noexcept
        {
            return Rev >= EvmRevision::Prague;
        }

        static consteval bool eip_3198_active() noexcept
        {
            return Rev >= EvmRevision::London;
        }

        static consteval bool eip_3529_active() noexcept
        {
            return Rev >= EvmRevision::London;
        }

        static consteval bool eip_3541_active() noexcept
        {
            return Rev >= EvmRevision::London;
        }

        static consteval bool eip_3651_active() noexcept
        {
            return Rev >= EvmRevision::Shanghai;
        }

        static consteval bool eip_3675_active() noexcept
        {
            return Rev >= EvmRevision::Paris;
        }

        static consteval bool eip_3855_active() noexcept
        {
            return Rev >= EvmRevision::Shanghai;
        }

        static consteval bool eip_3860_active() noexcept
        {
            return Rev >= EvmRevision::Shanghai;
        }

        static consteval bool eip_4399_active() noexcept
        {
            return Rev >= EvmRevision::Paris;
        }

        static consteval bool eip_4788_active() noexcept
        {
            return Rev >= EvmRevision::Cancun;
        }

        static consteval bool eip_4844_active() noexcept
        {
            return Rev >= EvmRevision::Cancun;
        }

        static consteval bool eip_4844_header_active() noexcept
        {
            return Rev >= EvmRevision::Cancun;
        }

        static consteval bool eip_4844_opcodes_active() noexcept
        {
            return Rev >= EvmRevision::Cancun;
        }

        static consteval bool eip_4844_precompile_active() noexcept
        {
            return Rev >= EvmRevision::Cancun;
        }

        static consteval bool eip_4895_active() noexcept
        {
            return Rev >= EvmRevision::Shanghai;
        }

        static consteval bool eip_5656_active() noexcept
        {
            return Rev >= EvmRevision::Cancun;
        }

        static consteval bool eip_6780_active() noexcept
        {
            return Rev >= EvmRevision::Cancun;
        }

        static consteval bool eip_7623_active() noexcept
        {
            return Rev >= EvmRevision::Prague;
        }

        static consteval bool eip_7685_active() noexcept
        {
            return Rev >= EvmRevision::Prague;
        }

        static consteval bool eip_7685_header_active() noexcept
        {
            return Rev >= EvmRevision::Prague;
        }

        static consteval bool eip_7691_active() noexcept
        {
            return Rev >= EvmRevision::Prague;
        }

        static consteval bool eip_7702_active() noexcept
        {
            return Rev >= EvmRevision::Prague;
        }

        static consteval bool eip_7708_active() noexcept
        {
            return Rev >= EvmRevision::Amsterdam;
        }

        static consteval bool eip_7823_active() noexcept
        {
            return Rev >= EvmRevision::Osaka;
        }

        static consteval bool eip_7843_active() noexcept
        {
            return Rev >= EvmRevision::Amsterdam;
        }

        static consteval bool eip_7883_active() noexcept
        {
            return Rev >= EvmRevision::Osaka;
        }

        static consteval bool eip_7918_active() noexcept
        {
            return Rev >= EvmRevision::Osaka;
        }

        static consteval bool eip_7928_active() noexcept
        {
            return Rev >= EvmRevision::Amsterdam;
        }

        static consteval bool eip_7939_active() noexcept
        {
            return Rev >= EvmRevision::Osaka;
        }

        static consteval bool eip_7951_active() noexcept
        {
            return Rev >= EvmRevision::Osaka;
        }

        static consteval bool eip_7981_active() noexcept
        {
            return Rev >= EvmRevision::Amsterdam;
        }

        static consteval bool eip_8024_active() noexcept
        {
            return Rev >= EvmRevision::Amsterdam;
        }

        static consteval bool eip_8246_active() noexcept
        {
            return Rev >= EvmRevision::Amsterdam;
        }

        static consteval bool mip_3_active() noexcept
        {
            return false;
        }

        static consteval bool mip_4_active() noexcept
        {
            return false;
        }

        static consteval bool mip_8_active() noexcept
        {
            return false;
        }

        static consteval bool mip_11_active() noexcept
        {
            return false;
        }

        static consteval bool monad_tx_active() noexcept
        {
            return false;
        }

        static consteval bool flex_auth_active() noexcept
        {
            return false;
        }

        static consteval uint32_t flex_auth_schemes() noexcept
        {
            return 0;
        }

        static consteval bool mip_24_active() noexcept
        {
            return false;
        }

        static consteval bool can_create_inside_delegated() noexcept
        {
            return true;
        }

        static consteval bool charges_gas_limit() noexcept
        {
            return false;
        }

        static consteval bool bumps_nonce_on_unfunded_create() noexcept
        {
            return false;
        }

        static consteval size_t max_code_size() noexcept
        {
            return constants::MAX_CODE_SIZE_EIP170;
        }

        static consteval size_t max_initcode_size() noexcept
        {
            if constexpr (Rev >= EvmRevision::Shanghai) {
                return constants::MAX_INITCODE_SIZE_EIP3860;
            }

            return std::numeric_limits<size_t>::max();
        }

        static consteval int64_t cold_account_cost() noexcept
        {
            return 2500;
        }

        static consteval int64_t cold_storage_cost() noexcept
        {
            return 2000;
        }

        static consteval int64_t base_sstore_cost() noexcept
        {
            return 100;
        }

        static uint64_t id() noexcept
        {
            static_assert(sizeof(uintptr_t) <= sizeof(uint64_t));
            return static_cast<uint64_t>(reinterpret_cast<uintptr_t>(&key));
        }

        static detail::TraitsKey key;
    };

    template <EvmRevision Rev>
    detail::TraitsKey EvmTraits<Rev>::key;

    // Runtime sibling to MonadTraits::mip_8_active(), for code holding a
    // monad_revision value rather than a trait type. Single source of the
    // mip-8 (page-encoding) activation cutoff.
    constexpr bool mip_8_active(monad_revision const rev) noexcept
    {
        return rev >= MONAD_TEN;
    }

    template <monad_revision Rev>
    struct MonadTraits
    {
        static consteval EvmRevision evm_rev() noexcept
        {
            if constexpr (Rev == MONAD_NEXT_AMSTERDAM) {
                return EvmRevision::Amsterdam;
            }
            if constexpr (Rev >= MONAD_NINE) {
                return EvmRevision::Osaka;
            }
            if constexpr (Rev >= MONAD_FOUR) {
                return EvmRevision::Prague;
            }

            return EvmRevision::Cancun;
        }

        static consteval monad_revision monad_rev() noexcept
        {
            return Rev;
        }

        static consteval bool eip_1153_active() noexcept
        {
            return evm_rev() >= EvmRevision::Cancun;
        }

        static consteval bool eip_1559_header_active() noexcept
        {
            return evm_rev() >= EvmRevision::London;
        }

        static consteval bool eip_2537_active() noexcept
        {
            return evm_rev() >= EvmRevision::Prague;
        }

        static consteval bool eip_2935_active() noexcept
        {
            return evm_rev() >= EvmRevision::Prague;
        }

        static consteval bool eip_3198_active() noexcept
        {
            return evm_rev() >= EvmRevision::London;
        }

        static consteval bool eip_3529_active() noexcept
        {
            return evm_rev() >= EvmRevision::London;
        }

        static consteval bool eip_3541_active() noexcept
        {
            return evm_rev() >= EvmRevision::London;
        }

        static consteval bool eip_3651_active() noexcept
        {
            return evm_rev() >= EvmRevision::Shanghai;
        }

        static consteval bool eip_3675_active() noexcept
        {
            return evm_rev() >= EvmRevision::Paris;
        }

        static consteval bool eip_3855_active() noexcept
        {
            return evm_rev() >= EvmRevision::Shanghai;
        }

        static consteval bool eip_3860_active() noexcept
        {
            return evm_rev() >= EvmRevision::Shanghai;
        }

        static consteval bool eip_4399_active() noexcept
        {
            return evm_rev() >= EvmRevision::Paris;
        }

        static consteval bool eip_4788_active() noexcept
        {
            return evm_rev() >= EvmRevision::Cancun;
        }

        static consteval bool eip_4844_active() noexcept
        {
            // if this EIP is ever enabled, reserve balance must be modified
            // such that execution (and consensus) is accounting for the blob
            // gas used (irrevocable) in the reserve balance calculation
            return false;
        }

        static consteval bool eip_4844_header_active() noexcept
        {
            return evm_rev() >= EvmRevision::Cancun;
        }

        static consteval bool eip_4844_opcodes_active() noexcept
        {
            return evm_rev() >= EvmRevision::Cancun;
        }

        static consteval bool eip_4844_precompile_active() noexcept
        {
            return evm_rev() >= EvmRevision::Cancun;
        }

        static consteval bool eip_4895_active() noexcept
        {
            return evm_rev() >= EvmRevision::Shanghai;
        }

        static consteval bool eip_5656_active() noexcept
        {
            return evm_rev() >= EvmRevision::Cancun;
        }

        static consteval bool eip_6780_active() noexcept
        {
            return evm_rev() >= EvmRevision::Cancun;
        }

        static consteval bool eip_7623_active() noexcept
        {
            return evm_rev() >= EvmRevision::Prague;
        }

        static consteval bool eip_7685_active() noexcept
        {
            // Monad Prague blocks carry a requests_hash header field, but
            // monad-bft currently proposes and validates it as zero rather
            // than as an Ethereum EIP-7685 request-list hash. Keep those
            // paths paired before enabling real request hash processing.
            return false;
        }

        static consteval bool eip_7685_header_active() noexcept
        {
            return evm_rev() >= EvmRevision::Prague;
        }

        static consteval bool eip_7691_active() noexcept
        {
            return false;
        }

        static consteval bool eip_7702_active() noexcept
        {
            return evm_rev() >= EvmRevision::Prague;
        }

        static consteval bool eip_7708_active() noexcept
        {
            return evm_rev() >= EvmRevision::Amsterdam;
        }

        static consteval bool eip_7823_active() noexcept
        {
            return evm_rev() >= EvmRevision::Osaka;
        }

        static consteval bool eip_7843_active() noexcept
        {
            return evm_rev() >= EvmRevision::Amsterdam;
        }

        static consteval bool eip_7883_active() noexcept
        {
            return evm_rev() >= EvmRevision::Osaka;
        }

        static consteval bool eip_7918_active() noexcept
        {
            return false;
        }

        static consteval bool eip_7928_active() noexcept
        {
            // Monad Amsterdam blocks carry an unused block_access_list_hash
            // field.
            return false;
        }

        static consteval bool eip_7939_active() noexcept
        {
            return evm_rev() >= EvmRevision::Osaka;
        }

        static consteval bool eip_7951_active() noexcept
        {
            return Rev >= MONAD_FOUR;
        }

        static consteval bool eip_7981_active() noexcept
        {
            return evm_rev() >= EvmRevision::Amsterdam;
        }

        static consteval bool eip_8024_active() noexcept
        {
            return evm_rev() >= EvmRevision::Amsterdam;
        }

        static consteval bool eip_8246_active() noexcept
        {
            return evm_rev() >= EvmRevision::Amsterdam;
        }

        static consteval bool mip_3_active() noexcept
        {
            return Rev >= MONAD_NINE;
        }

        static consteval bool mip_4_active() noexcept
        {
            return Rev >= MONAD_NINE;
        }

        static consteval bool mip_11_active() noexcept
        {
            return false;
        }

        static consteval bool monad_tx_active() noexcept
        {
            return Rev == MONAD_NEXT;
        }

        // Type 0x40 flexible authentication: the SENDER and FLEX_AUTH
        // features. Kept apart from monad_tx_active() so that the two can
        // activate in different revisions.
        static consteval bool flex_auth_active() noexcept
        {
            return Rev == MONAD_NEXT;
        }

        // FLEX_AUTH schemes active in this revision: bit i set for scheme_id
        // i. ML-DSA-65 (0x01) and SLH-DSA-SHA2-128s (0x02) activate with
        // flexible authentication.
        static consteval uint32_t flex_auth_schemes() noexcept
        {
            return flex_auth_active()
                       ? (uint32_t{1} << 0x01) | (uint32_t{1} << 0x02)
                       : 0;
        }

        // SLH-DSA-SHA2-128s verification precompile
        static consteval bool mip_24_active() noexcept
        {
            return Rev == MONAD_NEXT;
        }

        static consteval bool can_create_inside_delegated() noexcept
        {
            return false;
        }

        static consteval bool charges_gas_limit() noexcept
        {
            return Rev >= MONAD_ONE;
        }

        static consteval bool bumps_nonce_on_unfunded_create() noexcept
        {
            return Rev >= MONAD_FIVE;
        }

        static consteval bool mip_8_active() noexcept
        {
            return ::monad::mip_8_active(Rev);
        }

        // Pricing version 1 activates the changes in:
        // Monad specification §4: Opcode Gas Costs and Gas Refunds
        static consteval uint8_t monad_pricing_version() noexcept
        {
            if constexpr (Rev >= MONAD_SEVEN) {
                return 1;
            }

            return 0;
        }

        static consteval uint8_t consensus_header_version() noexcept
        {
            if constexpr (Rev >= MONAD_FOUR) {
                return 2;
            }
            if constexpr (Rev >= MONAD_THREE) {
                return 1;
            }

            return 0;
        }

        static consteval bool reserve_balance_uses_recent_code_hash() noexcept
        {
            return Rev >= MONAD_EIGHT;
        }

        static consteval bool reserve_balance_skips_init_selfdestruct() noexcept
        {
            return Rev >= MONAD_NINE;
        }

        static consteval bool staking_active() noexcept
        {
            return Rev >= MONAD_FOUR;
        }

        static consteval bool reserve_balance_active() noexcept
        {
            return Rev >= MONAD_FOUR;
        }

        static consteval int64_t base_sstore_cost() noexcept
        {
            return 100;
        }

        static consteval int64_t page_write_cost() noexcept
        {
            return 2800;
        }

        static consteval int64_t page_growth_cost() noexcept
        {
            return 17000;
        }

        static consteval size_t max_code_size() noexcept
        {
            if constexpr (Rev >= MONAD_TWO) {
                return constants::MAX_CODE_SIZE_MONAD_TWO;
            }

            return constants::MAX_CODE_SIZE_EIP170;
        }

        static consteval size_t max_initcode_size() noexcept
        {
            if constexpr (Rev >= MONAD_FOUR) {
                return constants::MAX_INITCODE_SIZE_MONAD_FOUR;
            }

            return constants::MAX_INITCODE_SIZE_EIP3860;
        }

        static consteval int64_t cold_account_cost() noexcept
        {
            if constexpr (monad_pricing_version() >= 1) {
                return 10000;
            }
            return 2500;
        }

        static consteval int64_t cold_storage_cost() noexcept
        {
            if constexpr (monad_pricing_version() >= 1) {
                return 8000;
            }
            return 2000;
        }

        static uint64_t id() noexcept
        {
            static_assert(sizeof(uintptr_t) <= sizeof(uint64_t));
            return static_cast<uint64_t>(reinterpret_cast<uintptr_t>(&key));
        }

        static detail::TraitsKey key;

        // Temporary workaround that should be considered equivalent to calling
        // evm_rev(); remove when the refactoring to use feature flags is
        // complete.
        using evm_base = EvmTraits<MonadTraits::evm_rev()>;
    };

    template <monad_revision Rev>
    detail::TraitsKey MonadTraits<Rev>::key;

    template <typename T>
    inline constexpr bool is_evm_trait_v = is_specialization_of_v<EvmTraits, T>;

    template <typename T>
    inline constexpr bool is_monad_trait_v =
        is_specialization_of_v<MonadTraits, T>;

    static_assert(is_monad_trait_v<MonadTraits<MONAD_ZERO>> == true);
    static_assert(is_monad_trait_v<EvmTraits<EvmRevision::Berlin>> == false);
    static_assert(is_evm_trait_v<MonadTraits<MONAD_ZERO>> == false);
    static_assert(is_evm_trait_v<EvmTraits<EvmRevision::Berlin>> == true);
}
