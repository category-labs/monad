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

// ML-DSA (FIPS 204) signature verification for the ML-DSA-65 parameter set,
// through aws-lc. Verification only: there is no key generation or signing.
// Verification handles public data only, so nothing here is constant-time.

#include <category/core/config.hpp>

#include <cstddef>
#include <cstdint>
#include <span>

MONAD_NAMESPACE_BEGIN

namespace ml_dsa
{
    // FIPS 204 Table 2
    inline constexpr size_t ML_DSA_65_PUBLIC_KEY_SIZE = 1952;
    inline constexpr size_t ML_DSA_65_SIGNATURE_SIZE = 3309;

    // FIPS 204 Algorithm 3, ML-DSA.Verify, for ML-DSA-65: pure ML-DSA with
    // context string ctx. Returns false for a public key or signature of the
    // wrong size or a context longer than 255 bytes.
    bool verify_65(
        std::span<uint8_t const> public_key, std::span<uint8_t const> signature,
        std::span<uint8_t const> ctx,
        std::span<uint8_t const> message) noexcept;
}

MONAD_NAMESPACE_END
