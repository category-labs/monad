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
#include <category/crypto/ml_dsa.hpp>

#include <gtest/gtest.h>

#include <nlohmann/json.hpp>

#include <array>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <span>
#include <string>
#include <string_view>
#include <vector>

#include "test_resource_data.h"

using namespace monad;

namespace
{
    using VerifyFn = bool (*)(
        std::span<uint8_t const> public_key, std::span<uint8_t const> signature,
        std::span<uint8_t const> ctx, std::span<uint8_t const> message);

    // Verification at one parameter set, with the key and signature as
    // byte strings of its sizes
    template <size_t PkSize, size_t SigSize, auto Verify>
    bool verify_sized(
        std::span<uint8_t const> const public_key,
        std::span<uint8_t const> const signature,
        std::span<uint8_t const> const ctx,
        std::span<uint8_t const> const message)
    {
        MONAD_ASSERT(public_key.size() == PkSize);
        MONAD_ASSERT(signature.size() == SigSize);
        return Verify(
            public_key.first<PkSize>(),
            signature.first<SigSize>(),
            ctx,
            message);
    }

    struct ParameterSet
    {
        std::string_view name; // as FIPS 204, ACVP and Wycheproof give it
        std::string_view precompile; // MIP-27's name for it
        char const *wycheproof_file;
        size_t public_key_size;
        size_t signature_size;
        VerifyFn verify;
    };

    constexpr std::array<ParameterSet, 3> PARAMETER_SETS{{
        {"ML-DSA-44",
         "VERIFY_MLDSA44",
         "wycheproof_mldsa_44_verify.json",
         ml_dsa::MLDSA44_PUBLIC_KEY_SIZE,
         ml_dsa::MLDSA44_SIGNATURE_SIZE,
         verify_sized<
             ml_dsa::MLDSA44_PUBLIC_KEY_SIZE, ml_dsa::MLDSA44_SIGNATURE_SIZE,
             ml_dsa::mldsa44_verify>},
        {"ML-DSA-65",
         "VERIFY_MLDSA65",
         "wycheproof_mldsa_65_verify.json",
         ml_dsa::MLDSA65_PUBLIC_KEY_SIZE,
         ml_dsa::MLDSA65_SIGNATURE_SIZE,
         verify_sized<
             ml_dsa::MLDSA65_PUBLIC_KEY_SIZE, ml_dsa::MLDSA65_SIGNATURE_SIZE,
             ml_dsa::mldsa65_verify>},
        {"ML-DSA-87",
         "VERIFY_MLDSA87",
         "wycheproof_mldsa_87_verify.json",
         ml_dsa::MLDSA87_PUBLIC_KEY_SIZE,
         ml_dsa::MLDSA87_SIGNATURE_SIZE,
         verify_sized<
             ml_dsa::MLDSA87_PUBLIC_KEY_SIZE, ml_dsa::MLDSA87_SIGNATURE_SIZE,
             ml_dsa::mldsa87_verify>},
    }};

    ParameterSet const &parameter_set(std::string_view const name)
    {
        for (auto const &p : PARAMETER_SETS) {
            if (p.name == name) {
                return p;
            }
        }
        MONAD_ABORT("no such ML-DSA parameter set");
    }

    // Some Wycheproof vectors hold a key or a signature of the wrong size,
    // which the fixed-size interface cannot be given: a caller rejects those
    // before verifying
    bool verify_any_size(
        ParameterSet const &p, byte_string const &public_key,
        byte_string const &signature, byte_string const &ctx,
        byte_string const &message)
    {
        if (public_key.size() != p.public_key_size ||
            signature.size() != p.signature_size) {
            return false;
        }
        return p.verify(public_key, signature, ctx, message);
    }

    nlohmann::json load_vectors(char const *const file)
    {
        auto const path = test_resource::ml_dsa_vectors_dir / file;
        MONAD_ASSERT(std::filesystem::is_regular_file(path));
        std::ifstream in{path};
        return nlohmann::json::parse(in);
    }

    // A hex field, empty where the vector leaves it out, as Wycheproof does
    // the context
    byte_string unhex(nlohmann::json const &j, char const *const key)
    {
        if (!j.contains(key)) {
            return {};
        }
        std::string const hex = j.at(key);
        return from_hex(std::string_view{hex}).value();
    }

    // A MIP-27 vector whose input holds a key and a signature, split into
    // its fields
    struct Mip27Case
    {
        int number;
        std::string description;
        bool expected;
        byte_string public_key;
        byte_string signature;
        byte_string message;
    };

    // The vectors that reach signature verification: those that run out of
    // gas, and those too short to hold a key and a signature, do not
    std::vector<Mip27Case> load_mip27_cases(ParameterSet const &p)
    {
        auto const doc = load_vectors("mip27_vectors.json");

        size_t const min_input = p.public_key_size + p.signature_size;
        std::vector<Mip27Case> cases;
        for (auto const &v : doc) {
            if (v.at("precompile").get<std::string>() != p.precompile ||
                v.at("call_status") != 1) {
                continue;
            }
            std::string const hex = v.at("input");
            auto const input = from_hex(std::string_view{hex}).value();
            if (input.size() < min_input) {
                continue;
            }
            std::string const return_data = v.at("return_data");
            auto const output = from_hex(std::string_view{return_data}).value();
            MONAD_ASSERT(output.size() == 32);
            cases.push_back(Mip27Case{
                .number = v.at("case"),
                .description = v.at("description"),
                .expected = output.back() == 1,
                .public_key = input.substr(0, p.public_key_size),
                .signature = input.substr(p.public_key_size, p.signature_size),
                .message = input.substr(min_input),
            });
        }
        return cases;
    }

    Mip27Case find_case(ParameterSet const &p, int const number)
    {
        for (auto const &c : load_mip27_cases(p)) {
            if (c.number == number) {
                return c;
            }
        }
        MONAD_ABORT("no such MIP-27 case");
    }

    byte_string const MONAD_CONTEXT{
        reinterpret_cast<uint8_t const *>("monad"), 5};
}

// Every MIP-27 vector that reaches verification, at the library interface
// with the empty context the precompile uses
TEST(MlDsa, mip27_vectors)
{
    for (auto const &p : PARAMETER_SETS) {
        auto const cases = load_mip27_cases(p);
        ASSERT_EQ(cases.size(), 23) << p.precompile;

        size_t valid = 0;
        for (auto const &c : cases) {
            valid += c.expected ? 1 : 0;
            EXPECT_EQ(
                p.verify(c.public_key, c.signature, {}, c.message), c.expected)
                << p.precompile << " case " << c.number << " (" << c.description
                << ")";
        }
        EXPECT_EQ(valid, 9) << p.precompile;
    }
}

// MIP-27 case 2 signs the empty message, which a caller may pass as a span
// with a null pointer: AWS-LC hashes no bytes of an empty message, and so
// never reads the pointer
TEST(MlDsa, verifies_the_empty_message_as_a_null_span)
{
    for (auto const &p : PARAMETER_SETS) {
        auto const c = find_case(p, 2);
        ASSERT_TRUE(c.message.empty()) << p.precompile;
        EXPECT_TRUE(p.verify(c.public_key, c.signature, {}, {}))
            << p.precompile;
    }
}

// MIP-27 case 16 is signed under the context "monad", so it verifies under
// that context and no other
TEST(MlDsa, verifies_under_the_signing_context)
{
    for (auto const &p : PARAMETER_SETS) {
        auto const c = find_case(p, 16);
        EXPECT_TRUE(
            p.verify(c.public_key, c.signature, MONAD_CONTEXT, c.message))
            << p.precompile;

        byte_string other_context{MONAD_CONTEXT};
        other_context.back() ^= 0x01;
        EXPECT_FALSE(
            p.verify(c.public_key, c.signature, other_context, c.message))
            << p.precompile;
        EXPECT_FALSE(p.verify(c.public_key, c.signature, {}, c.message))
            << p.precompile;
    }
}

// FIPS 204 Algorithm 3 line 1. AWS-LC refuses a context over 255 bytes,
// which the verifier would otherwise report as an allocation failure and
// abort, so this rejects it first. One of exactly 255 bytes is AWS-LC's to
// check: it fails here only because case 1 is signed under the empty
// context, and accepts_255_byte_context verifies signatures under one.
TEST(MlDsa, rejects_context_over_255_bytes)
{
    for (auto const &p : PARAMETER_SETS) {
        auto const c = find_case(p, 1);
        ASSERT_TRUE(p.verify(c.public_key, c.signature, {}, c.message))
            << p.precompile;

        byte_string const longest_context(255, 0);
        EXPECT_FALSE(
            p.verify(c.public_key, c.signature, longest_context, c.message))
            << p.precompile;
        byte_string const long_context(256, 0);
        EXPECT_FALSE(
            p.verify(c.public_key, c.signature, long_context, c.message))
            << p.precompile;
    }
}

// ML-DSA is strongly unforgeable: a changed bit in any byte of the public
// key, the signature or the message must be rejected. Case 1 is a signature
// over a 32-byte message.
TEST(MlDsa, rejects_every_single_byte_change)
{
    for (auto const &p : PARAMETER_SETS) {
        auto const c = find_case(p, 1);
        byte_string pk{c.public_key};
        byte_string sig{c.signature};
        byte_string message{c.message};

        auto const flip = [](byte_string &bytes, size_t const i) {
            bytes[i] ^= static_cast<uint8_t>(1u << (i % 8));
        };

        for (size_t i = 0; i < pk.size(); ++i) {
            flip(pk, i);
            EXPECT_FALSE(p.verify(pk, sig, {}, message))
                << p.precompile << " public key byte " << i;
            flip(pk, i);
        }
        for (size_t i = 0; i < sig.size(); ++i) {
            flip(sig, i);
            EXPECT_FALSE(p.verify(pk, sig, {}, message))
                << p.precompile << " signature byte " << i;
            flip(sig, i);
        }
        for (size_t i = 0; i < message.size(); ++i) {
            flip(message, i);
            EXPECT_FALSE(p.verify(pk, sig, {}, message))
                << p.precompile << " message byte " << i;
            flip(message, i);
        }

        EXPECT_TRUE(p.verify(pk, sig, {}, message)) << p.precompile;
    }
}

// The NIST ACVP signature verification vectors of the pure external
// interface: valid signatures, and ones with a changed message, commitment,
// response or hint
TEST(MlDsa, acvp_sigver_vectors)
{
    auto const doc = load_vectors("acvp_sigver.json");

    size_t tests = 0;
    size_t valid = 0;
    for (auto const &group : doc.at("testGroups")) {
        auto const &p =
            parameter_set(group.at("parameterSet").get<std::string>());
        for (auto const &t : group.at("tests")) {
            bool const expected = t.at("testPassed");
            ++tests;
            valid += expected ? 1 : 0;
            EXPECT_EQ(
                p.verify(
                    unhex(t, "pk"),
                    unhex(t, "signature"),
                    unhex(t, "context"),
                    unhex(t, "message")),
                expected)
                << p.name << " tcId " << t.at("tcId").get<int>() << " ("
                << t.at("reason").get<std::string>() << ")";
        }
    }
    EXPECT_EQ(tests, 45);
    EXPECT_EQ(valid, 9);
}

// FIPS 204 Algorithm 3 line 1 rejects a context longer than 255 bytes, so a
// signature under one of exactly 255 bytes verifies: ACVP signature
// generation vectors, deterministic and hedged, at each parameter set
TEST(MlDsa, accepts_255_byte_context)
{
    auto const doc = load_vectors("acvp_siggen.json");

    size_t tests = 0;
    for (auto const &group : doc.at("testGroups")) {
        auto const &p =
            parameter_set(group.at("parameterSet").get<std::string>());
        for (auto const &t : group.at("tests")) {
            ++tests;
            auto const ctx = unhex(t, "context");
            ASSERT_EQ(ctx.size(), 255);
            EXPECT_TRUE(p.verify(
                unhex(t, "pk"),
                unhex(t, "signature"),
                ctx,
                unhex(t, "message")))
                << p.name << " tcId " << t.at("tcId").get<int>();
        }
    }
    EXPECT_EQ(tests, 6);
}

// Wycheproof's verification vectors: edge cases of the hint encoding, the
// infinity norm, rounding, the sampling of the matrix and of the challenge,
// and the lengths of the key, the signature and the context
TEST(MlDsa, wycheproof_vectors)
{
    for (auto const &p : PARAMETER_SETS) {
        auto const doc = load_vectors(p.wycheproof_file);
        ASSERT_EQ(doc.at("algorithm").get<std::string>(), p.name);

        size_t tests = 0;
        for (auto const &group : doc.at("testGroups")) {
            auto const public_key = unhex(group, "publicKey");
            for (auto const &t : group.at("tests")) {
                std::string const result = t.at("result");
                ASSERT_TRUE(result == "valid" || result == "invalid")
                    << p.name << " tcId " << t.at("tcId").get<int>();
                ++tests;
                EXPECT_EQ(
                    verify_any_size(
                        p,
                        public_key,
                        unhex(t, "sig"),
                        unhex(t, "ctx"),
                        unhex(t, "msg")),
                    result == "valid")
                    << p.name << " tcId " << t.at("tcId").get<int>() << " ("
                    << t.at("comment").get<std::string>() << ")";
            }
        }
        EXPECT_EQ(tests, doc.at("numberOfTests").get<size_t>()) << p.name;
    }
}
