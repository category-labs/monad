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

// Times flexible authentication signature verification next to the secp256k1
// recovery that authenticates senders today, on one thread and on several, and
// keccak256 over inputs the size of a scheme's public key and signature. The
// results feed the authentication gas schedule.

#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/hex.hpp>
#include <category/core/keccak.hpp>
#include <category/crypto/flex_auth.h>
#include <category/crypto/sha256.hpp>
#include <category/execution/ethereum/core/ecrecover/impl.hpp>

#include <nlohmann/json.hpp>
#include <secp256k1.h>
#include <secp256k1_recovery.h>

#include <algorithm>
#include <array>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <functional>
#include <latch>
#include <limits>
#include <ratio>
#include <string>
#include <string_view>
#include <thread>
#include <utility>
#include <vector>

using namespace monad;

namespace
{
    constexpr unsigned repetitions = 5;

    std::filesystem::path const test_data_dir{TEST_DATA_DIR};

    // How long one repetition runs on each thread
    constexpr std::chrono::milliseconds target_duration{250};

    template <class T>
    void do_not_optimize(T const &value)
    {
        asm volatile("" : : "g"(&value) : "memory");
    }

    struct Case
    {
        std::string name;
        std::function<bool()> run;
    };

    nlohmann::json load(std::filesystem::path const &path)
    {
        std::ifstream in{path};
        MONAD_ASSERT(in.is_open());
        return nlohmann::json::parse(in);
    }

    byte_string unhex(nlohmann::json const &j)
    {
        std::string const hex = j;
        return from_hex(std::string_view{hex}).value();
    }

    Case flex_auth_case(
        std::string name, uint8_t const scheme_id, byte_string pp,
        byte_string digest, byte_string auth_data)
    {
        MONAD_ASSERT(digest.size() == MONAD_FLEX_AUTH_DIGEST_SIZE);
        return {std::move(name), [=] {
                    return monad_flex_auth_verify(
                               scheme_id,
                               pp.data(),
                               pp.size(),
                               digest.data(),
                               auth_data.data(),
                               auth_data.size()) == MONAD_FLEX_AUTH_VALID;
                }};
    }

    Case ml_dsa_65_case()
    {
        auto const doc = load(test_data_dir / "flex_auth" / "ml_dsa_65.json");
        return flex_auth_case(
            "ML-DSA-65 verify",
            MONAD_FLEX_AUTH_ML_DSA_65,
            unhex(doc.at("pk")),
            unhex(doc.at("digest")),
            unhex(doc.at("signature")));
    }

    // The MIP-24 vector with a 32-byte message: public key, signature, message
    Case slh_dsa_sha2_128s_case()
    {
        auto const doc = load(test_data_dir / "slh_dsa" / "mip24_vectors.json");
        auto const it = std::ranges::find_if(doc, [](nlohmann::json const &v) {
            return v.at("Name").get<std::string>() == "valid_message_32_bytes";
        });
        MONAD_ASSERT(it != doc.end());
        byte_string const input = unhex(it->at("Input"));
        MONAD_ASSERT(input.size() == 32 + 7856 + 32);
        return flex_auth_case(
            "SLH-DSA-SHA2-128s verify",
            MONAD_FLEX_AUTH_SLH_DSA_SHA2_128S,
            input.substr(0, 32),
            input.substr(32 + 7856),
            input.substr(32, 7856));
    }

    // A recoverable signature over a fixed digest by a fixed key
    Case secp256k1_case()
    {
        std::array<uint8_t, 32> secret_key;
        secret_key.fill(0x11);
        std::array<uint8_t, 32> digest;
        digest.fill(0x22);

        secp256k1_context *const ctx =
            secp256k1_context_create(SECP256K1_CONTEXT_SIGN);
        secp256k1_ecdsa_recoverable_signature signature;
        MONAD_ASSERT(
            secp256k1_ecdsa_sign_recoverable(
                ctx,
                &signature,
                digest.data(),
                secret_key.data(),
                nullptr,
                nullptr) == 1);
        std::array<uint8_t, 64> compact;
        int recid = 0;
        MONAD_ASSERT(
            secp256k1_ecdsa_recoverable_signature_serialize_compact(
                ctx, compact.data(), &recid, &signature) == 1);
        secp256k1_context_destroy(ctx);

        return {"secp256k1 recovery (sender check today)", [=] {
                    std::array<uint8_t, 20> address;
                    return recover_address(
                        address, digest, compact, static_cast<uint8_t>(recid));
                }};
    }

    Case keccak256_case(size_t const size, std::string_view const what)
    {
        byte_string const data(size, 0x5a);
        return {
            "keccak256, " + std::to_string(size) + " bytes (" +
                std::string{what} + ")",
            [=] {
                auto const hash = keccak256(data);
                do_not_optimize(hash);
                return true;
            }};
    }

    // Microseconds per operation on each of `threads` threads running `c` at
    // once: the minimum over the repetitions
    double
    measure(Case const &c, unsigned const threads, size_t const iterations)
    {
        double best = std::numeric_limits<double>::max();
        for (unsigned r = 0; r < repetitions; ++r) {
            std::latch start{static_cast<std::ptrdiff_t>(threads) + 1};
            std::vector<std::jthread> workers;
            workers.reserve(threads);
            for (unsigned t = 0; t < threads; ++t) {
                workers.emplace_back([&] {
                    start.arrive_and_wait();
                    for (size_t i = 0; i < iterations; ++i) {
                        bool const ok = c.run();
                        do_not_optimize(ok);
                    }
                });
            }
            start.arrive_and_wait();
            auto const begin = std::chrono::steady_clock::now();
            workers.clear();
            std::chrono::duration<double, std::micro> const elapsed =
                std::chrono::steady_clock::now() - begin;
            best = std::min(best, elapsed.count() / double(iterations));
        }
        return best;
    }

    // Enough iterations for one repetition to take about target_duration
    size_t calibrate(Case const &c)
    {
        constexpr size_t probe = 16;
        std::chrono::duration<double, std::micro> const target =
            target_duration;
        double const per_op = measure(c, 1, probe);
        return std::max(probe, static_cast<size_t>(target.count() / per_op));
    }

    void print_row(Case const &c, unsigned const threads, double const us)
    {
        std::printf(
            "%-48s %7u %12.2f %14.0f\n",
            c.name.c_str(),
            threads,
            us,
            double(threads) * 1e6 / us);
    }
}

int main()
{
    std::vector<Case> const verifications{
        secp256k1_case(), ml_dsa_65_case(), slh_dsa_sha2_128s_case()};
    std::vector<Case> const hashes{
        keccak256_case(1952 + 3309, "ML-DSA-65 key and signature"),
        keccak256_case(32 + 7856, "SLH-DSA-SHA2-128s key and signature")};

    unsigned const hardware_threads =
        std::max(1u, std::thread::hardware_concurrency());
    std::vector<unsigned> thread_counts;
    for (unsigned t = 1; t < hardware_threads; t *= 2) {
        thread_counts.push_back(t);
    }
    thread_counts.push_back(hardware_threads);

    std::printf(
        "SHA-256 backend: %.*s, hardware threads: %u\n\n",
        static_cast<int>(sha256::best_backend().name.size()),
        sha256::best_backend().name.data(),
        hardware_threads);
    std::printf(
        "%-48s %7s %12s %14s\n", "case", "threads", "us/op", "ops/s total");

    for (Case const &c : verifications) {
        MONAD_ASSERT(c.run());
        size_t const iterations = calibrate(c);
        for (unsigned const threads : thread_counts) {
            print_row(c, threads, measure(c, threads, iterations));
        }
    }
    for (Case const &c : hashes) {
        print_row(c, 1, measure(c, 1, calibrate(c)));
    }
}
