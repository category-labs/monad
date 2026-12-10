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
#include <category/core/byte_string.hpp>
#include <category/core/hex.hpp>
#include <category/crypto/flex_auth.h>
#include <category/crypto/ml_dsa.hpp>
#include <category/crypto/slh_dsa.hpp>

#include <gtest/gtest.h>

#include <nlohmann/json.hpp>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <initializer_list>
#include <string>
#include <string_view>
#include <vector>

#include "test_resource_data.h"

using namespace monad;

namespace
{
    // One signature over a signing digest, in the form FLEX_AUTH carries it
    struct Vector
    {
        uint8_t scheme;
        byte_string pk;
        byte_string digest;
        byte_string signature;
    };

    nlohmann::json load_json(std::filesystem::path const &path)
    {
        MONAD_ASSERT(std::filesystem::is_regular_file(path));
        std::ifstream in{path};
        return nlohmann::json::parse(in);
    }

    byte_string unhex(nlohmann::json const &j)
    {
        std::string const hex = j;
        return from_hex(std::string_view{hex}).value();
    }

    Vector ml_dsa_65_vector()
    {
        auto const doc =
            load_json(test_resource::flex_auth_vectors_dir / "ml_dsa_65.json");
        return Vector{
            .scheme = MONAD_FLEX_AUTH_ML_DSA_65,
            .pk = unhex(doc.at("pk")),
            .digest = unhex(doc.at("digest")),
            .signature = unhex(doc.at("signature")),
        };
    }

    // A MIP-24 precompile vector with a 32-byte message. Its input is the
    // public key, the signature and the message.
    Vector slh_dsa_vector(std::string_view const name)
    {
        auto const doc = load_json(
            test_resource::slh_dsa_vectors_dir / "mip24_vectors.json");
        auto const it =
            std::find_if(doc.begin(), doc.end(), [&](nlohmann::json const &v) {
                return v.at("Name").get<std::string>() == name;
            });
        MONAD_ASSERT(it != doc.end());

        constexpr size_t pk_size = slh_dsa::SHA2_128S_PUBLIC_KEY_SIZE;
        constexpr size_t sig_size = slh_dsa::SHA2_128S_SIGNATURE_SIZE;
        byte_string const input = unhex(it->at("Input"));
        MONAD_ASSERT(
            input.size() == pk_size + sig_size + MONAD_FLEX_AUTH_DIGEST_SIZE);
        return Vector{
            .scheme = MONAD_FLEX_AUTH_SLH_DSA_SHA2_128S,
            .pk = input.substr(0, pk_size),
            .digest = input.substr(pk_size + sig_size),
            .signature = input.substr(pk_size, sig_size),
        };
    }

    std::vector<Vector> valid_vectors()
    {
        return {ml_dsa_65_vector(), slh_dsa_vector("valid_message_32_bytes")};
    }

    monad_flex_auth_status verify(Vector const &v)
    {
        return monad_flex_auth_verify(
            v.scheme,
            v.pk.data(),
            v.pk.size(),
            v.digest.data(),
            v.signature.data(),
            v.signature.size());
    }
}

TEST(FlexAuth, lengths)
{
    size_t pp_len = 0;
    size_t auth_data_len = 0;
    ASSERT_TRUE(monad_flex_auth_lengths(
        MONAD_FLEX_AUTH_ML_DSA_65, &pp_len, &auth_data_len));
    EXPECT_EQ(pp_len, size_t{1952});
    EXPECT_EQ(auth_data_len, size_t{3309});

    ASSERT_TRUE(monad_flex_auth_lengths(
        MONAD_FLEX_AUTH_SLH_DSA_SHA2_128S, &pp_len, &auth_data_len));
    EXPECT_EQ(pp_len, size_t{32});
    EXPECT_EQ(auth_data_len, size_t{7856});

    for (uint8_t const scheme_id :
         std::initializer_list<uint8_t>{0x00, 0x03, 0x0b, 0xff}) {
        size_t untouched_pp_len = 7;
        size_t untouched_auth_data_len = 7;
        EXPECT_FALSE(monad_flex_auth_lengths(
            scheme_id, &untouched_pp_len, &untouched_auth_data_len))
            << int{scheme_id};
        EXPECT_EQ(untouched_pp_len, size_t{7});
        EXPECT_EQ(untouched_auth_data_len, size_t{7});
    }
}

TEST(FlexAuth, verifies_valid_signatures)
{
    for (auto const &v : valid_vectors()) {
        EXPECT_EQ(verify(v), MONAD_FLEX_AUTH_VALID) << int{v.scheme};
    }
}

TEST(FlexAuth, rejects_mip24_invalid_signature)
{
    EXPECT_EQ(
        verify(slh_dsa_vector("invalid_signature_bit_flipped")),
        MONAD_FLEX_AUTH_INVALID_SIGNATURE);
}

TEST(FlexAuth, rejects_a_changed_bit)
{
    for (auto const &valid : valid_vectors()) {
        for (byte_string Vector::*const field :
             {&Vector::pk, &Vector::digest, &Vector::signature}) {
            size_t const size = (valid.*field).size();
            for (size_t const i : {size_t{0}, size / 2, size - 1}) {
                Vector v = valid;
                (v.*field)[i] = static_cast<uint8_t>((v.*field)[i] ^ 0x01);
                EXPECT_EQ(verify(v), MONAD_FLEX_AUTH_INVALID_SIGNATURE)
                    << int{v.scheme} << ", byte " << i << " of " << size;
            }
        }
    }
}

TEST(FlexAuth, signs_with_an_empty_context)
{
    // The same signatures fail under a context other than the empty one,
    // which the scheme implementations accept as a parameter
    byte_string const ctx{0x00};

    auto const ml = ml_dsa_65_vector();
    EXPECT_TRUE(ml_dsa::verify_65(ml.pk, ml.signature, {}, ml.digest));
    EXPECT_FALSE(ml_dsa::verify_65(ml.pk, ml.signature, ctx, ml.digest));

    auto const slh = slh_dsa_vector("valid_message_32_bytes");
    EXPECT_TRUE(
        slh_dsa::sha2_128s_verify(slh.pk, slh.signature, {}, slh.digest));
    EXPECT_FALSE(
        slh_dsa::sha2_128s_verify(slh.pk, slh.signature, ctx, slh.digest));
}

TEST(FlexAuth, checks_the_scheme_then_the_lengths)
{
    auto const v = ml_dsa_65_vector();

    EXPECT_EQ(
        monad_flex_auth_verify(
            0x03, v.pk.data(), 0, v.digest.data(), v.signature.data(), 0),
        MONAD_FLEX_AUTH_UNKNOWN_SCHEME);
    EXPECT_EQ(
        monad_flex_auth_verify(
            MONAD_FLEX_AUTH_ML_DSA_65,
            v.pk.data(),
            v.pk.size() - 1,
            v.digest.data(),
            v.signature.data(),
            0),
        MONAD_FLEX_AUTH_BAD_PP_LENGTH);
    EXPECT_EQ(
        monad_flex_auth_verify(
            MONAD_FLEX_AUTH_ML_DSA_65,
            v.pk.data(),
            v.pk.size(),
            v.digest.data(),
            v.signature.data(),
            v.signature.size() - 1),
        MONAD_FLEX_AUTH_BAD_AUTH_DATA_LENGTH);

    // An ML-DSA-65 key named as SLH-DSA-SHA2-128s
    EXPECT_EQ(
        monad_flex_auth_verify(
            MONAD_FLEX_AUTH_SLH_DSA_SHA2_128S,
            v.pk.data(),
            v.pk.size(),
            v.digest.data(),
            v.signature.data(),
            v.signature.size()),
        MONAD_FLEX_AUTH_BAD_PP_LENGTH);
}

TEST(FlexAuth, no_scheme_takes_a_63_byte_key)
{
    // With its one-byte scheme_id, a 63-byte key would give scheme_id || pp
    // the 64-byte length of the secp256k1 key a legacy address hashes
    byte_string const pp(63, 0);
    byte_string const digest(MONAD_FLEX_AUTH_DIGEST_SIZE, 0);
    for (uint8_t const scheme_id : std::initializer_list<uint8_t>{
             MONAD_FLEX_AUTH_ML_DSA_65, MONAD_FLEX_AUTH_SLH_DSA_SHA2_128S}) {
        size_t pp_len = 0;
        size_t auth_data_len = 0;
        ASSERT_TRUE(
            monad_flex_auth_lengths(scheme_id, &pp_len, &auth_data_len));
        byte_string const auth_data(auth_data_len, 0);
        EXPECT_EQ(
            monad_flex_auth_verify(
                scheme_id,
                pp.data(),
                pp.size(),
                digest.data(),
                auth_data.data(),
                auth_data.size()),
            MONAD_FLEX_AUTH_BAD_PP_LENGTH)
            << int{scheme_id};
    }
}
