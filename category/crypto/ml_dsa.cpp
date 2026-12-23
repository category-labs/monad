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

// AWS-LC is built with every global symbol prefixed by AWS_ (see the comment
// at the top of category/execution/ethereum/precompiles_impl.hpp), so each
// AWS-LC function called here, directly or through bssl::UniquePtr and
// bssl::ScopedEVP_MD_CTX, has its linkage name redirected. The redirections
// must come before the AWS-LC headers declare the functions.
#define MONAD_AWS_PRAGMA(x) _Pragma(#x)
#define MONAD_AWS_RENAME(name)                                                 \
    MONAD_AWS_PRAGMA(redefine_extname name AWS_##name)

MONAD_AWS_RENAME(ERR_clear_error)
MONAD_AWS_RENAME(EVP_DigestVerify)
MONAD_AWS_RENAME(EVP_DigestVerifyInit)
MONAD_AWS_RENAME(EVP_MD_CTX_cleanup)
MONAD_AWS_RENAME(EVP_MD_CTX_init)
MONAD_AWS_RENAME(EVP_PKEY_CTX_set1_signature_context_string)
MONAD_AWS_RENAME(EVP_PKEY_free)
MONAD_AWS_RENAME(EVP_PKEY_pqdsa_new_raw_public_key)

#undef MONAD_AWS_RENAME
#undef MONAD_AWS_PRAGMA

#include <category/core/config.hpp>
#include <category/crypto/ml_dsa.hpp>

#include <openssl/base.h>
#include <openssl/digest.h>
#include <openssl/err.h>
#include <openssl/evp.h>
#include <openssl/nid.h>

#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <span>

MONAD_ANONYMOUS_NAMESPACE_BEGIN

// FIPS 204 Algorithm 3 line 1
constexpr size_t MAX_CONTEXT_SIZE = 255;

// The AWS-LC calls below check only the sizes of the key and the context,
// which are checked before they are made, so they fail only when AWS-LC
// cannot allocate memory. That does not depend on the input, and reporting
// it as a rejected signature would let nodes disagree.
[[noreturn]] void aws_lc_failed(char const *const call) noexcept
{
    std::fprintf(stderr, "ML-DSA verification: AWS-LC %s failed\n", call);
    std::abort();
}

bool verify(
    int const nid, std::span<uint8_t const> const public_key,
    std::span<uint8_t const> const signature,
    std::span<uint8_t const> const ctx,
    std::span<uint8_t const> const message) noexcept
{
    if (ctx.size() > MAX_CONTEXT_SIZE) {
        return false;
    }

    bssl::UniquePtr<EVP_PKEY> const key{EVP_PKEY_pqdsa_new_raw_public_key(
        nid, public_key.data(), public_key.size())};
    if (!key) {
        aws_lc_failed("EVP_PKEY_pqdsa_new_raw_public_key");
    }

    bssl::ScopedEVP_MD_CTX md_ctx;
    EVP_PKEY_CTX *pkey_ctx = nullptr;
    if (EVP_DigestVerifyInit(
            md_ctx.get(), &pkey_ctx, nullptr, nullptr, key.get()) != 1) {
        aws_lc_failed("EVP_DigestVerifyInit");
    }
    if (EVP_PKEY_CTX_set1_signature_context_string(
            pkey_ctx, ctx.data(), ctx.size()) != 1) {
        aws_lc_failed("EVP_PKEY_CTX_set1_signature_context_string");
    }

    bool const verified = EVP_DigestVerify(
                              md_ctx.get(),
                              signature.data(),
                              signature.size(),
                              message.data(),
                              message.size()) == 1;

    // A signature that does not verify leaves an error on this thread's queue
    ERR_clear_error();
    return verified;
}

MONAD_ANONYMOUS_NAMESPACE_END

MONAD_NAMESPACE_BEGIN

namespace ml_dsa
{
    bool mldsa44_verify(
        std::span<uint8_t const, MLDSA44_PUBLIC_KEY_SIZE> const public_key,
        std::span<uint8_t const, MLDSA44_SIGNATURE_SIZE> const signature,
        std::span<uint8_t const> const ctx,
        std::span<uint8_t const> const message) noexcept
    {
        return verify(NID_MLDSA44, public_key, signature, ctx, message);
    }

    bool mldsa65_verify(
        std::span<uint8_t const, MLDSA65_PUBLIC_KEY_SIZE> const public_key,
        std::span<uint8_t const, MLDSA65_SIGNATURE_SIZE> const signature,
        std::span<uint8_t const> const ctx,
        std::span<uint8_t const> const message) noexcept
    {
        return verify(NID_MLDSA65, public_key, signature, ctx, message);
    }

    bool mldsa87_verify(
        std::span<uint8_t const, MLDSA87_PUBLIC_KEY_SIZE> const public_key,
        std::span<uint8_t const, MLDSA87_SIGNATURE_SIZE> const signature,
        std::span<uint8_t const> const ctx,
        std::span<uint8_t const> const message) noexcept
    {
        return verify(NID_MLDSA87, public_key, signature, ctx, message);
    }
}

MONAD_NAMESPACE_END
