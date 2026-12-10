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

#include <category/core/assert.h>
#include <category/core/config.hpp>
#include <category/crypto/flex_auth.h>
#include <category/crypto/ml_dsa.hpp>
#include <category/crypto/slh_dsa.hpp>

#include <cstddef>
#include <cstdint>
#include <span>

MONAD_ANONYMOUS_NAMESPACE_BEGIN

using Bytes = std::span<uint8_t const>;

// The specification signs transaction digests with an empty context string
constexpr Bytes EMPTY_CONTEXT{};

struct Scheme
{
    uint8_t id;
    size_t pp_len;
    size_t auth_data_len;
    bool (*verify)(Bytes public_key, Bytes signature, Bytes digest) noexcept;
};

constexpr Scheme SCHEMES[] = {
    {
        .id = MONAD_FLEX_AUTH_ML_DSA_65,
        .pp_len = ml_dsa::ML_DSA_65_PUBLIC_KEY_SIZE,
        .auth_data_len = ml_dsa::ML_DSA_65_SIGNATURE_SIZE,
        .verify =
            [](Bytes const public_key, Bytes const signature,
               Bytes const digest) noexcept {
                return ml_dsa::verify_65(
                    public_key, signature, EMPTY_CONTEXT, digest);
            },
    },
    {
        .id = MONAD_FLEX_AUTH_SLH_DSA_SHA2_128S,
        .pp_len = slh_dsa::SHA2_128S_PUBLIC_KEY_SIZE,
        .auth_data_len = slh_dsa::SHA2_128S_SIGNATURE_SIZE,
        .verify =
            [](Bytes const public_key, Bytes const signature,
               Bytes const digest) noexcept {
                return slh_dsa::sha2_128s_verify(
                    public_key, signature, EMPTY_CONTEXT, digest);
            },
    },
};

Scheme const *find_scheme(uint8_t const scheme_id) noexcept
{
    for (Scheme const &scheme : SCHEMES) {
        if (scheme.id == scheme_id) {
            return &scheme;
        }
    }
    return nullptr;
}

MONAD_ANONYMOUS_NAMESPACE_END

bool monad_flex_auth_lengths(
    uint8_t const scheme_id, size_t *const pp_len, size_t *const auth_data_len)
{
    monad::Scheme const *const scheme = monad::find_scheme(scheme_id);
    if (scheme == nullptr) {
        return false;
    }
    if (pp_len != nullptr) {
        *pp_len = scheme->pp_len;
    }
    if (auth_data_len != nullptr) {
        *auth_data_len = scheme->auth_data_len;
    }
    return true;
}

enum monad_flex_auth_status monad_flex_auth_verify(
    uint8_t const scheme_id, uint8_t const *const pp, size_t const pp_len,
    uint8_t const *const digest, uint8_t const *const auth_data,
    size_t const auth_data_len)
{
    monad::Scheme const *const scheme = monad::find_scheme(scheme_id);
    if (scheme == nullptr) {
        return MONAD_FLEX_AUTH_UNKNOWN_SCHEME;
    }
    if (pp_len != scheme->pp_len) {
        return MONAD_FLEX_AUTH_BAD_PP_LENGTH;
    }
    if (auth_data_len != scheme->auth_data_len) {
        return MONAD_FLEX_AUTH_BAD_AUTH_DATA_LENGTH;
    }
    // Every scheme's lengths are nonzero, so none of the data may be null
    MONAD_ASSERT(pp != nullptr && digest != nullptr && auth_data != nullptr);
    bool const valid = scheme->verify(
        {pp, pp_len},
        {auth_data, auth_data_len},
        {digest, MONAD_FLEX_AUTH_DIGEST_SIZE});
    return valid ? MONAD_FLEX_AUTH_VALID : MONAD_FLEX_AUTH_INVALID_SIGNATURE;
}
