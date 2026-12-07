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

#include <category/core/byte_string.hpp>
#include <category/core/hex.hpp>
#include <category/crypto/sha256.hpp>
#include <category/crypto/silkpre_vendor/sha256.h>

#include <gtest/gtest.h>

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <random>
#include <span>
#include <string>
#include <string_view>
#include <vector>

using namespace monad;

namespace
{
    std::string backend_name(sha256::Backend const &backend)
    {
        return std::string{backend.name};
    }

    std::vector<uint8_t> random_bytes(std::mt19937_64 &rng, size_t const n)
    {
        std::vector<uint8_t> out(n);
        for (auto &b : out) {
            b = static_cast<uint8_t>(rng());
        }
        return out;
    }

    std::array<uint8_t, 32> reference_sha256(std::span<uint8_t const> const m)
    {
        std::array<uint8_t, 32> out;
        monad_sha256(out.data(), m.data(), m.size(), false);
        return out;
    }
}

TEST(Sha256, portable_backend_is_always_supported)
{
    auto const backends = sha256::supported_backends();
    ASSERT_FALSE(backends.empty());
    EXPECT_EQ(backends.front()->name, "portable");
    EXPECT_NE(
        std::ranges::find(backends, &sha256::best_backend()), backends.end());
}

#if defined(__x86_64__)
// The tests below run every backend in supported_backends(), so it has to
// hold each one this CPU can run and not only the one chosen for it
TEST(Sha256, every_runnable_backend_is_supported)
{
    __builtin_cpu_init();
    bool const avx2 = __builtin_cpu_supports("avx2");
    bool const sha_ni = __builtin_cpu_supports("sha") && avx2;
    bool const avx512 = __builtin_cpu_supports("avx512f") &&
                        __builtin_cpu_supports("avx512vl") &&
                        __builtin_cpu_supports("avx512bw");

    std::vector<std::string_view> expected{"portable"};
    if (avx2) {
        expected.emplace_back("avx2-x8");
    }
    if (sha_ni) {
        expected.emplace_back("sha-ni");
    }
    if (sha_ni && avx512) {
        expected.emplace_back("sha-ni-avx512");
    }
    if (avx512) {
        expected.emplace_back("avx512-x16");
    }
    if (sha_ni && avx512) {
        expected.emplace_back("avx512-x16+sha-ni");
    }

    std::vector<std::string_view> names;
    for (auto const *const backend : sha256::supported_backends()) {
        names.push_back(backend->name);
    }
    EXPECT_EQ(names, expected);

    // With SHA-NI the choice never falls on a backend that hashes a single
    // stream in portable code
    std::string_view const best = sha256::best_backend().name;
    if (sha_ni && avx512) {
        EXPECT_TRUE(best == "sha-ni-avx512" || best == "avx512-x16+sha-ni")
            << best;
    }
    else if (sha_ni) {
        EXPECT_EQ(best, "sha-ni");
    }
    else if (avx512) {
        EXPECT_EQ(best, "avx512-x16");
    }
    else if (avx2) {
        EXPECT_EQ(best, "avx2-x8");
    }
    else {
        EXPECT_EQ(best, "portable");
    }
}
#endif

// The empty message and the three examples of FIPS 180-2 Appendix B
TEST(Sha256, known_answers)
{
    struct Kat
    {
        std::string message;
        std::string_view digest;
    };

    std::array<Kat, 4> const kats{
        Kat{"",
            "e3b0c44298fc1c149afbf4c8996fb924"
            "27ae41e4649b934ca495991b7852b855"},
        Kat{"abc",
            "ba7816bf8f01cfea414140de5dae2223"
            "b00361a396177a9cb410ff61f20015ad"},
        Kat{"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
            "248d6a61d20638b8e5c026930c3e6039"
            "a33ce45964ff2167f6ecedd419db06c1"},
        Kat{std::string(1'000'000, 'a'),
            "cdc76e5c9914fb9281a1c7e284d73e67"
            "f1809a48a497200e046d39ccc7112cd0"},
    };

    for (auto const *const backend : sha256::supported_backends()) {
        for (auto const &kat : kats) {
            sha256::Hasher hasher{*backend};
            hasher.update(
                {reinterpret_cast<uint8_t const *>(kat.message.data()),
                 kat.message.size()});
            auto const digest = hasher.finalize();
            byte_string const actual{digest.begin(), digest.end()};
            EXPECT_EQ(actual, from_hex(kat.digest).value())
                << backend_name(*backend) << " message length "
                << kat.message.size();
        }
    }
}

TEST(Sha256, matches_monad_sha256_across_lengths_and_splits)
{
    std::mt19937_64 rng{1};
    for (auto const *const backend : sha256::supported_backends()) {
        for (size_t len = 0; len <= 4 * sha256::BLOCK_SIZE + 1; ++len) {
            auto const m = random_bytes(rng, len);
            auto const expected = reference_sha256(m);

            // One update, then three at random split points
            sha256::Hasher whole{*backend};
            whole.update(m);
            EXPECT_EQ(whole.finalize(), expected)
                << backend_name(*backend) << " length " << len;

            size_t const a = len == 0 ? 0 : rng() % (len + 1);
            size_t const b = a + (len == a ? 0 : rng() % (len - a + 1));
            sha256::Hasher split{*backend};
            split.update(std::span{m}.subspan(0, a));
            split.update(std::span{m}.subspan(a, b - a));
            split.update(std::span{m}.subspan(b));
            EXPECT_EQ(split.finalize(), expected)
                << backend_name(*backend) << " length " << len << " split " << a
                << "," << b;
        }
    }
}

TEST(Sha256, hasher_resumes_from_a_midstate)
{
    std::mt19937_64 rng{2};
    auto const m = random_bytes(rng, 3 * sha256::BLOCK_SIZE + 17);
    auto const expected = reference_sha256(m);

    for (auto const *const backend : sha256::supported_backends()) {
        for (uint32_t blocks = 0; blocks <= 3; ++blocks) {
            sha256::State state = sha256::INITIAL_STATE;
            backend->compress(state, m.data(), blocks);
            sha256::Hasher hasher{*backend, state, blocks};
            hasher.update(std::span{m}.subspan(blocks * sha256::BLOCK_SIZE));
            EXPECT_EQ(hasher.finalize(), expected)
                << backend_name(*backend) << " after " << blocks << " blocks";
        }
    }
}

TEST(Sha256, backends_agree_on_compression)
{
    std::mt19937_64 rng{3};
    auto const backends = sha256::supported_backends();
    for (int trial = 0; trial < 200; ++trial) {
        sha256::State iv;
        for (auto &w : iv) {
            w = static_cast<uint32_t>(rng());
        }
        size_t const nblocks = rng() % 5;
        auto const blocks = random_bytes(rng, nblocks * sha256::BLOCK_SIZE);

        sha256::State expected = iv;
        backends.front()->compress(expected, blocks.data(), nblocks);
        for (auto const *const backend : backends) {
            sha256::State state = iv;
            backend->compress(state, blocks.data(), nblocks);
            EXPECT_EQ(state, expected) << backend_name(*backend);
        }
    }
}

TEST(Sha256, compress_lanes_matches_compress)
{
    std::mt19937_64 rng{4};
    constexpr size_t max_lanes = 33;

    sha256::State iv;
    for (auto &w : iv) {
        w = static_cast<uint32_t>(rng());
    }
    std::vector<sha256::Block> blocks(max_lanes);
    for (auto &block : blocks) {
        for (auto &b : block) {
            b = static_cast<uint8_t>(rng());
        }
    }

    for (auto const *const backend : sha256::supported_backends()) {
        for (size_t lanes = 0; lanes <= max_lanes; ++lanes) {
            std::vector<sha256::State> out(max_lanes, sha256::State{});
            backend->compress_lanes(iv, blocks.data(), out.data(), lanes);
            for (size_t i = 0; i < max_lanes; ++i) {
                sha256::State expected{};
                if (i < lanes) {
                    expected = iv;
                    backend->compress(expected, blocks[i].data(), 1);
                }
                EXPECT_EQ(out[i], expected)
                    << backend_name(*backend) << " lanes " << lanes << " lane "
                    << i;
            }
        }
    }
}

TEST(Sha256, supported_backends_pass_the_self_test)
{
    for (auto const *const backend : sha256::supported_backends()) {
        sha256::self_test(*backend);
    }
}

namespace
{
    sha256::Backend const &portable()
    {
        return *sha256::supported_backends().front();
    }

    // The portable backend's functions, each with one fault

    void compress_dropping_the_last_block(
        sha256::State &state, uint8_t const *const blocks,
        size_t const nblocks) noexcept
    {
        portable().compress(state, blocks, nblocks > 1 ? nblocks - 1 : nblocks);
    }

    void compress_lanes_dropping_lane_16(
        sha256::State const &iv, sha256::Block const *const blocks,
        sha256::State *const out, size_t const lanes) noexcept
    {
        portable().compress_lanes(iv, blocks, out, lanes > 16 ? 16 : lanes);
    }

    void compress_lanes_writing_past_5(
        sha256::State const &iv, sha256::Block const *const blocks,
        sha256::State *const out, size_t const lanes) noexcept
    {
        portable().compress_lanes(iv, blocks, out, lanes == 5 ? 6 : lanes);
    }
}

TEST(Sha256DeathTest, self_test_aborts_on_a_wrong_known_answer)
{
    sha256::Backend const broken{
        .name = "broken",
        .compress = compress_dropping_the_last_block,
        .compress_lanes = portable().compress_lanes,
    };
    EXPECT_DEATH(
        sha256::self_test(broken),
        "SHA-256 backend broken failed its self-test: compress gave a wrong "
        "known answer");
}

TEST(Sha256DeathTest, self_test_aborts_on_a_wrong_lane)
{
    sha256::Backend const broken{
        .name = "broken",
        .compress = portable().compress,
        .compress_lanes = compress_lanes_dropping_lane_16,
    };
    EXPECT_DEATH(
        sha256::self_test(broken),
        "SHA-256 backend broken failed its self-test: compress_lanes with 17 "
        "lanes gave a wrong lane 16");
}

TEST(Sha256DeathTest, self_test_aborts_on_a_lane_written_past_the_count)
{
    sha256::Backend const broken{
        .name = "broken",
        .compress = portable().compress,
        .compress_lanes = compress_lanes_writing_past_5,
    };
    EXPECT_DEATH(
        sha256::self_test(broken),
        "SHA-256 backend broken failed its self-test: compress_lanes with 5 "
        "lanes gave a wrong lane 5");
}
