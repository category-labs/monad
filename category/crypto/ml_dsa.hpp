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

// ML-DSA (FIPS 204) signature verification for the ML-DSA-44, ML-DSA-65 and
// ML-DSA-87 parameter sets, computed by AWS-LC. Verification only: there is
// no key generation or signing.

#include <category/core/config.hpp>

#include <cstddef>
#include <cstdint>
#include <span>

MONAD_NAMESPACE_BEGIN

namespace ml_dsa
{
    // FIPS 204 Table 2
    inline constexpr size_t MLDSA44_PUBLIC_KEY_SIZE = 1312;
    inline constexpr size_t MLDSA44_SIGNATURE_SIZE = 2420;
    inline constexpr size_t MLDSA65_PUBLIC_KEY_SIZE = 1952;
    inline constexpr size_t MLDSA65_SIGNATURE_SIZE = 3309;
    inline constexpr size_t MLDSA87_PUBLIC_KEY_SIZE = 2592;
    inline constexpr size_t MLDSA87_SIGNATURE_SIZE = 4627;

    // FIPS 204 Algorithm 3, ML-DSA.Verify: pure ML-DSA with context string
    // ctx. Returns false for a context longer than 255 bytes.
    bool mldsa44_verify(
        std::span<uint8_t const, MLDSA44_PUBLIC_KEY_SIZE> public_key,
        std::span<uint8_t const, MLDSA44_SIGNATURE_SIZE> signature,
        std::span<uint8_t const> ctx,
        std::span<uint8_t const> message) noexcept;

    bool mldsa65_verify(
        std::span<uint8_t const, MLDSA65_PUBLIC_KEY_SIZE> public_key,
        std::span<uint8_t const, MLDSA65_SIGNATURE_SIZE> signature,
        std::span<uint8_t const> ctx,
        std::span<uint8_t const> message) noexcept;

    bool mldsa87_verify(
        std::span<uint8_t const, MLDSA87_PUBLIC_KEY_SIZE> public_key,
        std::span<uint8_t const, MLDSA87_SIGNATURE_SIZE> signature,
        std::span<uint8_t const> ctx,
        std::span<uint8_t const> message) noexcept;
}

MONAD_NAMESPACE_END
