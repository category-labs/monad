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

#include <category/core/byte_string.hpp>
#include <category/core/config.hpp>
#include <category/crypto/ml_dsa.hpp>
#include <category/execution/ethereum/precompiles.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/traits.hpp>

#include <cstddef>
#include <cstdint>
#include <optional>

MONAD_NAMESPACE_BEGIN

template <Traits traits>
uint64_t ecrecover_gas_cost(byte_string_view const)
{
    // Monad specification §4.3: Precompiles
    static constexpr auto pricing_factor =
        traits::monad_pricing_version() >= 1 ? 2 : 1;

    return pricing_factor * 3'000;
}

EXPLICIT_MONAD_TRAITS(ecrecover_gas_cost);

template <Traits traits>
uint64_t ecadd_gas_cost(byte_string_view const)
{
    // Monad specification §4.3: Precompiles
    static constexpr auto pricing_factor =
        traits::monad_pricing_version() >= 1 ? 2 : 1;

    static_assert(traits::evm_rev() >= EvmRevision::Istanbul);

    return pricing_factor * 150;
}

EXPLICIT_MONAD_TRAITS(ecadd_gas_cost);

template <Traits traits>
uint64_t ecmul_gas_cost(byte_string_view const)
{
    // Monad specification §4.3: Precompiles
    static constexpr auto pricing_factor =
        traits::monad_pricing_version() >= 1 ? 5 : 1;

    static_assert(traits::evm_rev() >= EvmRevision::Istanbul);

    return pricing_factor * 6'000;
}

EXPLICIT_MONAD_TRAITS(ecmul_gas_cost);

template <Traits traits>
uint64_t snarkv_gas_cost(byte_string_view const input)
{
    // Monad specification §4.3: Precompiles
    static constexpr auto pricing_factor =
        traits::monad_pricing_version() >= 1 ? 5 : 1;

    return pricing_factor * snarkv_gas_cost_ethereum<traits::evm_rev()>(input);
}

EXPLICIT_MONAD_TRAITS(snarkv_gas_cost);

template <Traits traits>
std::optional<uint64_t> blake2bf_gas_cost(byte_string_view const input)
{
    // Monad specification §4.3: Precompiles
    static constexpr auto pricing_factor =
        traits::monad_pricing_version() >= 1 ? 2 : 1;

    if (auto const ethereum_cost = blake2bf_gas_cost_ethereum(input)) {
        return pricing_factor * *ethereum_cost;
    }
    return std::nullopt;
}

EXPLICIT_MONAD_TRAITS(blake2bf_gas_cost);

template <Traits traits>
uint64_t point_evaluation_gas_cost(byte_string_view)
{
    // Monad specification §4.3: Precompiles
    static constexpr auto pricing_factor =
        traits::monad_pricing_version() >= 1 ? 4 : 1;

    return pricing_factor * 50'000;
}

EXPLICIT_MONAD_TRAITS(point_evaluation_gas_cost);

namespace
{
    // MIP-27: GAS_BASE + GAS_PER_WORD * ceil(max(0, L - MIN_INPUT) / 32),
    // charged whether or not the input is long enough to hold a signature
    template <size_t PkSize, size_t SigSize, uint64_t GasBase>
    uint64_t mldsa_verify_gas_cost(byte_string_view const input)
    {
        constexpr uint64_t gas_per_word = 16;
        constexpr size_t min_input = PkSize + SigSize;

        size_t const message_size =
            input.size() > min_input ? input.size() - min_input : 0;
        return GasBase + gas_per_word * ((message_size + 31) / 32);
    }
}

uint64_t mldsa44_verify_gas_cost(byte_string_view const input)
{
    return mldsa_verify_gas_cost<
        ml_dsa::MLDSA44_PUBLIC_KEY_SIZE,
        ml_dsa::MLDSA44_SIGNATURE_SIZE,
        6'000>(input);
}

uint64_t mldsa65_verify_gas_cost(byte_string_view const input)
{
    return mldsa_verify_gas_cost<
        ml_dsa::MLDSA65_PUBLIC_KEY_SIZE,
        ml_dsa::MLDSA65_SIGNATURE_SIZE,
        10'000>(input);
}

uint64_t mldsa87_verify_gas_cost(byte_string_view const input)
{
    return mldsa_verify_gas_cost<
        ml_dsa::MLDSA87_PUBLIC_KEY_SIZE,
        ml_dsa::MLDSA87_SIGNATURE_SIZE,
        15'000>(input);
}

MONAD_NAMESPACE_END
