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
#include <category/crypto/sha256.hpp>
#include <category/crypto/slh_dsa.hpp>

#include <gtest/gtest.h>

#include <nlohmann/json.hpp>

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <numeric>
#include <span>
#include <string>
#include <string_view>
#include <vector>

#include "test_resource_data.h"

using namespace monad;

namespace
{
    struct AcvpCase
    {
        int tc_id;
        bool pure; // external interface; otherwise slh_verify_internal
        bool expected;
        std::string reason;
        byte_string pk;
        byte_string ctx;
        byte_string message;
        byte_string signature;
    };

    byte_string unhex(nlohmann::json const &j, char const *const key)
    {
        if (!j.contains(key)) {
            return {};
        }
        std::string const hex = j.at(key);
        return from_hex(std::string_view{hex}).value();
    }

    nlohmann::json load_vectors(char const *const file)
    {
        auto const path = test_resource::slh_dsa_vectors_dir / file;
        MONAD_ASSERT(std::filesystem::is_regular_file(path));
        std::ifstream in{path};
        return nlohmann::json::parse(in);
    }

    std::vector<AcvpCase> load_acvp_cases()
    {
        auto const doc = load_vectors("acvp_sha2_128s.json");

        std::vector<AcvpCase> cases;
        for (auto const &group : doc.at("testGroups")) {
            bool const pure = group.at("signatureInterface") == "external";
            for (auto const &t : group.at("tests")) {
                cases.push_back(AcvpCase{
                    .tc_id = t.at("tcId"),
                    .pure = pure,
                    .expected = t.at("testPassed"),
                    .reason = t.at("reason"),
                    .pk = unhex(t, "pk"),
                    .ctx = unhex(t, "context"),
                    .message = unhex(t, "message"),
                    .signature = unhex(t, "signature"),
                });
            }
        }
        return cases;
    }

    // The signature generation vectors record no verdict: each test holds a
    // signature the ACVP server made, which is valid
    std::vector<AcvpCase> load_acvp_siggen_cases()
    {
        auto const doc = load_vectors("acvp_sha2_128s_siggen.json");

        std::vector<AcvpCase> cases;
        for (auto const &group : doc.at("testGroups")) {
            bool const pure = group.at("signatureInterface") == "external";
            for (auto const &t : group.at("tests")) {
                cases.push_back(AcvpCase{
                    .tc_id = t.at("tcId"),
                    .pure = pure,
                    .expected = true,
                    .reason = "generated signature",
                    .pk = unhex(t, "pk"),
                    .ctx = unhex(t, "context"),
                    .message = unhex(t, "message"),
                    .signature = unhex(t, "signature"),
                });
            }
        }
        return cases;
    }

    // A key or signature as the fixed-size span the interface takes
    template <size_t Size>
    std::span<uint8_t const, Size> fixed(byte_string const &bytes)
    {
        MONAD_ASSERT(bytes.size() == Size);
        return std::span<uint8_t const, Size>{bytes.data(), Size};
    }

    auto pk_span(byte_string const &pk)
    {
        return fixed<slh_dsa::SHA2_128S_PUBLIC_KEY_SIZE>(pk);
    }

    auto sig_span(byte_string const &sig)
    {
        return fixed<slh_dsa::SHA2_128S_SIGNATURE_SIZE>(sig);
    }

    // Some of the ACVP vectors hold a signature a byte too short or too long,
    // which the fixed-size interface cannot be given: a caller rejects those
    // before verifying
    bool verify(AcvpCase const &c, sha256::Backend const &backend)
    {
        if (c.pk.size() != slh_dsa::SHA2_128S_PUBLIC_KEY_SIZE ||
            c.signature.size() != slh_dsa::SHA2_128S_SIGNATURE_SIZE) {
            return false;
        }
        if (c.pure) {
            return slh_dsa::sha2_128s_verify(
                pk_span(c.pk),
                sig_span(c.signature),
                c.ctx,
                c.message,
                backend);
        }
        return slh_dsa::sha2_128s_verify_internal(
            pk_span(c.pk), sig_span(c.signature), c.message, backend);
    }

    AcvpCase first_valid_pure_case()
    {
        for (auto const &c : load_acvp_cases()) {
            if (c.pure && c.expected) {
                return c;
            }
        }
        MONAD_ABORT("no valid pure ACVP vector");
    }

    // best_backend(), with every block passed to compress_lanes kept
    std::vector<sha256::Block> recorded_blocks;

    void recording_compress_lanes(
        sha256::State const &iv, sha256::Block const *const blocks,
        sha256::State *const out, size_t const lanes) noexcept
    {
        recorded_blocks.insert(recorded_blocks.end(), blocks, blocks + lanes);
        sha256::best_backend().compress_lanes(iv, blocks, out, lanes);
    }

    uint32_t load_be32(uint8_t const *const p)
    {
        return (uint32_t{p[0]} << 24) | (uint32_t{p[1]} << 16) |
               (uint32_t{p[2]} << 8) | uint32_t{p[3]};
    }
}

TEST(SlhDsaSha2_128s, acvp_vectors)
{
    auto const cases = load_acvp_cases();
    ASSERT_EQ(cases.size(), 28);

    size_t valid = 0;
    for (auto const &c : cases) {
        valid += c.expected ? 1 : 0;
        for (auto const *const backend : sha256::supported_backends()) {
            EXPECT_EQ(verify(c, *backend), c.expected)
                << "tcId " << c.tc_id << " (" << c.reason << ") with "
                << backend->name;
        }
    }
    EXPECT_EQ(valid, 4);
}

// FIPS 205 Algorithm 24 line 1. Moving the first 256 bytes of the message to
// the end of the context leaves M' as it was, since its length byte wraps
// back to the same value, so only the length check rejects the result.
TEST(SlhDsaSha2_128s, rejects_context_over_255_bytes)
{
    auto const c = first_valid_pure_case();
    ASSERT_GE(c.message.size(), 256);
    auto const pk = pk_span(c.pk);
    auto const sig = sig_span(c.signature);
    ASSERT_TRUE(slh_dsa::sha2_128s_verify(pk, sig, c.ctx, c.message));

    byte_string const long_ctx = c.ctx + c.message.substr(0, 256);
    byte_string const message = c.message.substr(256);
    byte_string m_prime{0, static_cast<uint8_t>(long_ctx.size())};
    m_prime += long_ctx;
    m_prime += message;
    ASSERT_TRUE(slh_dsa::sha2_128s_verify_internal(pk, sig, m_prime));

    EXPECT_FALSE(slh_dsa::sha2_128s_verify(pk, sig, long_ctx, message));
}

// FIPS 205 Algorithm 24 line 1 rejects a context longer than 255 bytes, so a
// signature over one of exactly 255 bytes verifies
TEST(SlhDsaSha2_128s, accepts_255_byte_context)
{
    auto const cases = load_acvp_siggen_cases();
    ASSERT_EQ(cases.size(), 2);

    for (auto const &c : cases) {
        ASSERT_TRUE(c.pure) << "tcId " << c.tc_id;
        ASSERT_EQ(c.ctx.size(), 255) << "tcId " << c.tc_id;
        for (auto const *const backend : sha256::supported_backends()) {
            EXPECT_TRUE(verify(c, *backend))
                << "tcId " << c.tc_id << " with " << backend->name;
        }
    }
}

// The pure interface is the internal one over 0x00 || len(ctx) || ctx || M
TEST(SlhDsaSha2_128s, pure_is_internal_with_prefix)
{
    auto const c = first_valid_pure_case();
    byte_string m_prime{0, static_cast<uint8_t>(c.ctx.size())};
    m_prime += c.ctx;
    m_prime += c.message;
    auto const pk = pk_span(c.pk);
    auto const sig = sig_span(c.signature);
    EXPECT_TRUE(slh_dsa::sha2_128s_verify_internal(pk, sig, m_prime));
    EXPECT_FALSE(slh_dsa::sha2_128s_verify_internal(pk, sig, c.message));
}

// Every byte of the public key and signature feeds verification: a changed
// byte anywhere, in R, FORS, any WOTS+ chain or any authentication path, must
// be rejected. The best backend has every byte changed; to keep the test
// quick, the others have one byte of each N-byte node changed, at an offset
// that moves from one node to the next.
TEST(SlhDsaSha2_128s, rejects_every_single_byte_change)
{
    constexpr size_t node_size = 16; // N
    auto const c = first_valid_pure_case();

    for (auto const *const backend : sha256::supported_backends()) {
        bool const every_byte = backend == &sha256::best_backend();
        auto const changed = [every_byte](size_t const i) {
            return every_byte || i % node_size == (i / node_size) % node_size;
        };
        auto const verify_with = [&](byte_string const &pk,
                                     byte_string const &sig) {
            return slh_dsa::sha2_128s_verify(
                pk_span(pk), sig_span(sig), c.ctx, c.message, *backend);
        };

        byte_string pk{c.pk};
        for (size_t i = 0; i < pk.size(); ++i) {
            if (!changed(i)) {
                continue;
            }
            pk[i] ^= 0x01;
            EXPECT_FALSE(verify_with(pk, c.signature))
                << backend->name << " public key byte " << i;
            pk[i] ^= 0x01;
        }

        byte_string sig{c.signature};
        for (size_t i = 0; i < sig.size(); ++i) {
            if (!changed(i)) {
                continue;
            }
            uint8_t const flip = static_cast<uint8_t>(1u << (i % 8));
            sig[i] ^= flip;
            EXPECT_FALSE(verify_with(c.pk, sig))
                << backend->name << " signature byte " << i;
            sig[i] ^= flip;
        }

        EXPECT_TRUE(verify_with(pk, sig)) << backend->name;
    }
}

// The public key and signature stay as they are, and the message or the
// context changes by one bit of any byte or by one byte of length
TEST(SlhDsaSha2_128s, rejects_changed_message_or_context)
{
    auto const c = first_valid_pure_case();
    ASSERT_FALSE(c.message.empty());
    ASSERT_FALSE(c.ctx.empty());

    auto const &backend = sha256::best_backend();
    auto const verify_with = [&](byte_string const &ctx,
                                 byte_string const &message) {
        return slh_dsa::sha2_128s_verify(
            pk_span(c.pk), sig_span(c.signature), ctx, message, backend);
    };

    byte_string message{c.message};
    for (size_t i = 0; i < message.size(); ++i) {
        uint8_t const flip = static_cast<uint8_t>(1u << (i % 8));
        message[i] ^= flip;
        EXPECT_FALSE(verify_with(c.ctx, message)) << "message byte " << i;
        message[i] ^= flip;
    }
    message.push_back(0);
    EXPECT_FALSE(verify_with(c.ctx, message)) << "message one byte longer";
    message.resize(c.message.size() - 1);
    EXPECT_FALSE(verify_with(c.ctx, message)) << "message one byte shorter";
    EXPECT_FALSE(verify_with(c.ctx, {})) << "empty message";

    byte_string ctx{c.ctx};
    for (size_t i = 0; i < ctx.size(); ++i) {
        uint8_t const flip = static_cast<uint8_t>(1u << (i % 8));
        ctx[i] ^= flip;
        EXPECT_FALSE(verify_with(ctx, c.message)) << "context byte " << i;
        ctx[i] ^= flip;
    }
    ctx.push_back(0);
    EXPECT_FALSE(verify_with(ctx, c.message)) << "context one byte longer";
    ctx.resize(c.ctx.size() - 1);
    EXPECT_FALSE(verify_with(ctx, c.message)) << "context one byte shorter";
    EXPECT_FALSE(verify_with({}, c.message)) << "empty context";

    // ctx || M is unchanged and only the context length before it differs
    byte_string moved_ctx{c.ctx};
    moved_ctx.push_back(c.message.front());
    EXPECT_FALSE(verify_with(moved_ctx, c.message.substr(1)))
        << "first message byte moved to the context";

    EXPECT_TRUE(verify_with(c.ctx, c.message));
}

// Gas is charged at a flat rate, so the WOTS+ chains must cost no more hash
// calls than FIPS 205 Algorithm 8 makes: chain i is hashed once at each hash
// address from its digit to w - 2, which is w - 1 - digit calls. A scheduler
// that repeated a call would still reach the right public key.
TEST(SlhDsaSha2_128s, wots_chains_hash_each_step_once)
{
    constexpr size_t layers = 7; // d
    constexpr size_t chains = 35; // len
    constexpr size_t message_chains = 32; // len1
    constexpr uint32_t w = 16;

    // Where a hash block holds the fields of the compressed address, §11.2
    constexpr size_t adrs_layer = 0;
    constexpr size_t adrs_type = 9;
    constexpr size_t adrs_chain = 14;
    constexpr size_t adrs_hash = 18;
    constexpr uint8_t wots_hash = 0;

    sha256::Backend const recording{
        .name = "recording",
        .compress = sha256::best_backend().compress,
        .compress_lanes = recording_compress_lanes,
    };

    auto cases = load_acvp_cases();
    std::erase_if(cases, [](AcvpCase const &c) { return !c.expected; });
    std::ranges::move(load_acvp_siggen_cases(), std::back_inserter(cases));
    ASSERT_EQ(cases.size(), 6);

    for (auto const &c : cases) {
        SCOPED_TRACE(testing::Message() << "tcId " << c.tc_id);
        recorded_blocks.clear();
        ASSERT_TRUE(verify(c, recording));

        // Every tweakable hash call has an address of its own
        auto sorted = recorded_blocks;
        std::ranges::sort(sorted);
        EXPECT_EQ(std::ranges::adjacent_find(sorted), sorted.end());

        // The hash addresses of each chain's calls, in the order made
        std::array<std::array<std::vector<uint32_t>, chains>, layers> calls;
        size_t wots_calls = 0;
        for (auto const &block : recorded_blocks) {
            if (block[adrs_type] != wots_hash) {
                continue;
            }
            size_t const layer = block[adrs_layer];
            uint32_t const chain = load_be32(&block[adrs_chain]);
            ASSERT_LT(layer, layers);
            ASSERT_LT(chain, chains);
            calls[layer][chain].push_back(load_be32(&block[adrs_hash]));
            ++wots_calls;
        }

        size_t expected_calls = 0;
        for (size_t layer = 0; layer < layers; ++layer) {
            std::array<uint32_t, chains> digits;
            for (size_t chain = 0; chain < chains; ++chain) {
                auto const &made = calls[layer][chain];
                // A chain that starts at w - 1 is already at its end
                digits[chain] = made.empty() ? w - 1 : made.front();
                ASSERT_LT(digits[chain], w);
                std::vector<uint32_t> expected(w - 1 - digits[chain]);
                std::iota(expected.begin(), expected.end(), digits[chain]);
                EXPECT_EQ(made, expected)
                    << "layer " << layer << " chain " << chain;
                expected_calls += expected.size();
            }

            // The digits read back are a WOTS+ encoding: the last three are
            // the checksum of the others, Algorithm 8 lines 2 to 7
            uint32_t csum = 0;
            for (size_t i = 0; i < message_chains; ++i) {
                csum += w - 1 - digits[i];
            }
            EXPECT_EQ(digits[message_chains], csum >> 8) << "layer " << layer;
            EXPECT_EQ(digits[message_chains + 1], (csum >> 4) & 0xf)
                << "layer " << layer;
            EXPECT_EQ(digits[message_chains + 2], csum & 0xf)
                << "layer " << layer;
        }
        EXPECT_EQ(wots_calls, expected_calls);
    }
}
