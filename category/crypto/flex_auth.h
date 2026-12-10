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

/**
 * @file
 *
 * Signature verification for flexible authentication: the signature schemes
 * that the FLEX_AUTH feature of a universal transaction (type 0x40) can name.
 * Execution and consensus both verify through this one implementation, so
 * that they agree on every input.
 *
 * Verification reads no state and knows nothing about transactions or chain
 * revisions: callers decide which schemes are active, derive the sender's
 * address, and compute the signing digest. Every scheme signs that 32-byte
 * digest in its pure variant with an empty context string.
 */

#include <stddef.h>
#include <stdint.h>

#ifndef __cplusplus
    #include <stdbool.h>
#endif

#ifdef __cplusplus
extern "C"
{
#endif

/// Size of the signing digest that every scheme signs
#define MONAD_FLEX_AUTH_DIGEST_SIZE 32

/// The scheme_id values of the FLEX_AUTH feature that can be verified
enum monad_flex_auth_scheme
{
    MONAD_FLEX_AUTH_ML_DSA_65 = 0x01, ///< ML-DSA-65 (FIPS 204)
    MONAD_FLEX_AUTH_SLH_DSA_SHA2_128S = 0x02, ///< SLH-DSA-SHA2-128s (FIPS 205)
};

/// Outcome of monad_flex_auth_verify. The checks run in the order of the
/// failures listed here, and the first that fails is reported.
enum monad_flex_auth_status
{
    MONAD_FLEX_AUTH_VALID = 0,
    MONAD_FLEX_AUTH_UNKNOWN_SCHEME,
    MONAD_FLEX_AUTH_BAD_PP_LENGTH,
    MONAD_FLEX_AUTH_BAD_AUTH_DATA_LENGTH,
    MONAD_FLEX_AUTH_INVALID_SIGNATURE,
};

/// Stores the exact lengths of a scheme's public parameters (its public key)
/// and authentication data (a signature) through whichever of pp_len and
/// auth_data_len is not null. Returns false, storing nothing, if the scheme is
/// unknown.
bool monad_flex_auth_lengths(
    uint8_t scheme_id, size_t *pp_len, size_t *auth_data_len);

/// Verifies that auth_data is a signature of the MONAD_FLEX_AUTH_DIGEST_SIZE
/// bytes at digest under the public key pp, for the scheme scheme_id. A
/// length that differs from the scheme's is an error, not a failed
/// verification. digest must point to MONAD_FLEX_AUTH_DIGEST_SIZE bytes. pp
/// and auth_data may be null only with a length of zero, which no scheme
/// accepts.
enum monad_flex_auth_status monad_flex_auth_verify(
    uint8_t scheme_id, uint8_t const *pp, size_t pp_len, uint8_t const *digest,
    uint8_t const *auth_data, size_t auth_data_len);

#ifdef __cplusplus
}
#endif
