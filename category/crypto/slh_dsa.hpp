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

// SLH-DSA (FIPS 205) signature verification for the SLH-DSA-SHA2-128s
// parameter set. Verification only: there is no key generation or signing.
// Verification handles public data only, so nothing here is constant-time.

#include <category/core/config.hpp>
#include <category/crypto/sha256.hpp>

#include <cstddef>
#include <cstdint>
#include <span>

MONAD_NAMESPACE_BEGIN

namespace slh_dsa
{
    // FIPS 205 Table 2
    inline constexpr size_t SHA2_128S_PUBLIC_KEY_SIZE = 32;
    inline constexpr size_t SHA2_128S_SIGNATURE_SIZE = 7856;

    // FIPS 205 Algorithm 24, slh_verify: pure SLH-DSA with context string
    // ctx. Returns false for a context longer than 255 bytes.
    bool sha2_128s_verify(
        std::span<uint8_t const, SHA2_128S_PUBLIC_KEY_SIZE> public_key,
        std::span<uint8_t const, SHA2_128S_SIGNATURE_SIZE> signature,
        std::span<uint8_t const> ctx, std::span<uint8_t const> message,
        sha256::Backend const &backend = sha256::best_backend()) noexcept;

    // FIPS 205 Algorithm 20, slh_verify_internal: message is M' itself, with
    // no domain-separation prefix. For unit testing only: some of the ACVP
    // vectors are for this interface.
    bool sha2_128s_verify_internal(
        std::span<uint8_t const, SHA2_128S_PUBLIC_KEY_SIZE> public_key,
        std::span<uint8_t const, SHA2_128S_SIGNATURE_SIZE> signature,
        std::span<uint8_t const> message,
        sha256::Backend const &backend = sha256::best_backend()) noexcept;
}

MONAD_NAMESPACE_END
