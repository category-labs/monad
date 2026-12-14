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

// The build prefixes every global symbol of aws-lc's libcrypto with AWS_ (see
// category/execution/ethereum/precompiles_impl.hpp). Bind each function used
// here to its prefixed name. The pragmas must precede every aws-lc header:
// GCC ignores redefine_extname for a function a system header has declared.
#define MONAD_AWS_PRAGMA(x) _Pragma(#x)
#define MONAD_AWS_RENAME(name)                                                 \
    MONAD_AWS_PRAGMA(redefine_extname name AWS_##name)

MONAD_AWS_RENAME(ml_dsa_65_verify)

#include <category/core/config.hpp>
#include <category/crypto/ml_dsa.hpp>

// aws-lc's ML-DSA entry points, declared in its FIPS module rather than its
// public API. The public EVP interface would allocate a key and a context
// object for every verification.
#include <ml_dsa.h>

#include <cstddef>
#include <cstdint>
#include <span>
#include <type_traits>

// The FIPS module promises no stable interface, so an aws-lc upgrade that
// changes this function fails the build here. Its result depends only on the
// verification: the FIPS self-test and service-indicator calls it also makes
// do not change it.
static_assert(std::is_same_v<
              decltype(&ml_dsa_65_verify),
              int (*)(
                  uint8_t const *, uint8_t const *, size_t, uint8_t const *,
                  size_t, uint8_t const *, size_t)>);

static_assert(
    MLDSA65_PUBLIC_KEY_BYTES == monad::ml_dsa::ML_DSA_65_PUBLIC_KEY_SIZE);
static_assert(
    MLDSA65_SIGNATURE_BYTES == monad::ml_dsa::ML_DSA_65_SIGNATURE_SIZE);

MONAD_NAMESPACE_BEGIN

namespace ml_dsa
{
    bool verify_65(
        std::span<uint8_t const> const public_key,
        std::span<uint8_t const> const signature,
        std::span<uint8_t const> const ctx,
        std::span<uint8_t const> const message) noexcept
    {
        // FIPS 204 Algorithm 3, line 1
        constexpr size_t max_context_size = 255;
        if (public_key.size() != ML_DSA_65_PUBLIC_KEY_SIZE ||
            signature.size() != ML_DSA_65_SIGNATURE_SIZE ||
            ctx.size() > max_context_size) {
            return false;
        }
        // An empty span may hold a null pointer, which aws-lc would hand to
        // memcpy along with the zero length
        static constexpr uint8_t empty = 0;
        uint8_t const *const ctx_data = ctx.empty() ? &empty : ctx.data();
        uint8_t const *const message_data =
            message.empty() ? &empty : message.data();
        // aws-lc checks the signature size again, and returns ML_DSA_SUCCESS
        // only for a valid signature
        return ml_dsa_65_verify(
                   public_key.data(),
                   signature.data(),
                   signature.size(),
                   message_data,
                   message.size(),
                   ctx_data,
                   ctx.size()) == ML_DSA_SUCCESS;
    }
}

MONAD_NAMESPACE_END
