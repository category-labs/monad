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
// recovery that authenticates senders today, and the keccak256 hashing each
// kind of transaction needs. Each case cycles through every valid signature in
// the test data and times each operation: rows give the median and the 95th
// percentile of those times, and the throughput of all threads together.
// SLH-DSA runs on every SHA-256 backend the CPU supports, since a CPU without
// SHA extensions verifies it several times more slowly. The results feed the
// authentication gas schedule.
//
// The schemes run through ml_dsa::verify_65 and slh_dsa::sha2_128s_verify,
// which take each vector's own context and message; monad_flex_auth_verify
// adds only a scheme lookup and two length checks.

#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/hex.hpp>
#include <category/core/keccak.hpp>
#include <category/crypto/ml_dsa.hpp>
#include <category/crypto/sha256.hpp>
#include <category/crypto/slh_dsa.hpp>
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
#include <initializer_list>
#include <latch>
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

    using Clock = std::chrono::steady_clock;
    using Micros = std::chrono::duration<double, std::micro>;

    template <class T>
    void do_not_optimize(T const &value)
    {
        asm volatile("" : : "g"(&value) : "memory");
    }

    // An operation on any one of `inputs` distinct inputs, chosen by index
    struct Case
    {
        std::string name;
        size_t inputs;
        std::function<bool(size_t)> run;
    };

    struct Signature
    {
        byte_string pk;
        byte_string ctx;
        byte_string message;
        byte_string signature;
    };

    struct Result
    {
        double median_us;
        double p95_us;
        double ops_per_second;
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

    // The valid pure-mode signatures of an ACVP file. Signature generation
    // files record no verdict, since every signature in them is valid.
    void
    add_acvp(std::vector<Signature> &out, std::filesystem::path const &path)
    {
        for (auto const &group : load(path).at("testGroups")) {
            if (group.at("signatureInterface") != "external") {
                continue;
            }
            for (auto const &t : group.at("tests")) {
                if (!t.value("testPassed", true)) {
                    continue;
                }
                out.push_back({
                    .pk = unhex(t.at("pk")),
                    .ctx = t.contains("context") ? unhex(t.at("context"))
                                                 : byte_string{},
                    .message = unhex(t.at("message")),
                    .signature = unhex(t.at("signature")),
                });
            }
        }
    }

    std::vector<Signature> ml_dsa_65_signatures()
    {
        auto const doc = load(test_data_dir / "flex_auth" / "ml_dsa_65.json");
        std::vector<Signature> out{{
            .pk = unhex(doc.at("pk")),
            .ctx = {},
            .message = unhex(doc.at("digest")),
            .signature = unhex(doc.at("signature")),
        }};
        add_acvp(out, test_data_dir / "ml_dsa" / "acvp_ml_dsa_65.json");
        return out;
    }

    std::vector<Signature> slh_dsa_sha2_128s_signatures()
    {
        // MIP-24 inputs are a public key, a signature and a message, signed
        // with an empty context
        std::vector<Signature> out;
        for (auto const &v :
             load(test_data_dir / "slh_dsa" / "mip24_vectors.json")) {
            if (!v.at("Name").get<std::string>().starts_with("valid")) {
                continue;
            }
            byte_string const input = unhex(v.at("Input"));
            MONAD_ASSERT(input.size() >= 32 + 7856);
            out.push_back({
                .pk = input.substr(0, 32),
                .ctx = {},
                .message = input.substr(32 + 7856),
                .signature = input.substr(32, 7856),
            });
        }
        add_acvp(out, test_data_dir / "slh_dsa" / "acvp_sha2_128s.json");
        add_acvp(out, test_data_dir / "slh_dsa" / "acvp_sha2_128s_siggen.json");
        return out;
    }

    Case ml_dsa_65_case()
    {
        auto const signatures = ml_dsa_65_signatures();
        return {"ML-DSA-65 verify", signatures.size(), [=](size_t const i) {
                    Signature const &s = signatures[i];
                    return ml_dsa::verify_65(
                        s.pk, s.signature, s.ctx, s.message);
                }};
    }

    Case slh_dsa_sha2_128s_case(sha256::Backend const &backend)
    {
        auto const signatures = slh_dsa_sha2_128s_signatures();
        sha256::Backend const *const b = &backend;
        return {
            "SLH-DSA-SHA2-128s verify, " + std::string{backend.name},
            signatures.size(),
            [=](size_t const i) {
                Signature const &s = signatures[i];
                return slh_dsa::sha2_128s_verify(
                    s.pk, s.signature, s.ctx, s.message, *b);
            }};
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

        return {"secp256k1 recovery (sender check today)", 1, [=](size_t) {
                    std::array<uint8_t, 20> address;
                    return recover_address(
                        address, digest, compact, static_cast<uint8_t>(recid));
                }};
    }

    // keccak256 over inputs of these sizes, as one transaction needs: its
    // hash, its signing digest and, for flexible authentication, the address
    // of scheme_id || pp. The sizes are those of a plain transfer.
    Case
    keccak256_case(std::string name, std::initializer_list<size_t> const sizes)
    {
        std::vector<byte_string> inputs;
        for (size_t const size : sizes) {
            inputs.emplace_back(size, uint8_t{0x5a});
        }
        return {std::move(name), 1, [=](size_t) {
                    for (byte_string const &input : inputs) {
                        auto const hash = keccak256(input);
                        do_not_optimize(hash);
                    }
                    return true;
                }};
    }

    // Each of `threads` threads runs `c` `iterations` times per repetition,
    // starting at a different input. Workers signal completion through a
    // latch, so the wall time excludes thread teardown.
    Result
    measure(Case const &c, unsigned const threads, size_t const iterations)
    {
        std::vector<double> samples;
        samples.reserve(size_t{repetitions} * threads * iterations);
        std::vector<double> rates;
        for (unsigned r = 0; r < repetitions; ++r) {
            std::latch start{static_cast<std::ptrdiff_t>(threads) + 1};
            std::latch done{static_cast<std::ptrdiff_t>(threads)};
            std::vector<std::vector<double>> times(threads);
            std::vector<std::jthread> workers;
            workers.reserve(threads);
            for (unsigned t = 0; t < threads; ++t) {
                times[t].reserve(iterations);
                workers.emplace_back([&, t] {
                    std::vector<double> &out = times[t];
                    start.arrive_and_wait();
                    for (size_t i = 0; i < iterations; ++i) {
                        auto const begin = Clock::now();
                        bool const ok = c.run((t + i) % c.inputs);
                        auto const end = Clock::now();
                        do_not_optimize(ok);
                        out.push_back(Micros{end - begin}.count());
                    }
                    done.count_down();
                });
            }
            start.arrive_and_wait();
            auto const begin = Clock::now();
            done.wait();
            Micros const elapsed = Clock::now() - begin;
            workers.clear();
            rates.push_back(
                double(threads) * double(iterations) * 1e6 / elapsed.count());
            for (std::vector<double> const &out : times) {
                samples.insert(samples.end(), out.begin(), out.end());
            }
        }
        std::ranges::sort(samples);
        std::ranges::sort(rates);
        return {
            .median_us = samples[samples.size() / 2],
            .p95_us = samples[samples.size() * 95 / 100],
            .ops_per_second = rates[rates.size() / 2]};
    }

    // Enough iterations for one repetition to take about target_duration
    size_t calibrate(Case const &c)
    {
        constexpr size_t probe = 16;
        Micros const target = target_duration;
        double const per_op = measure(c, 1, probe).median_us;
        return std::max(probe, static_cast<size_t>(target.count() / per_op));
    }

    void run_rows(Case const &c, std::vector<unsigned> const &threads)
    {
        for (size_t i = 0; i < c.inputs; ++i) {
            MONAD_ASSERT(c.run(i));
        }
        size_t const iterations = calibrate(c);
        for (unsigned const t : threads) {
            Result const r = measure(c, t, iterations);
            std::printf(
                "%-52s %7u %10.2f %10.2f %14.0f\n",
                c.name.c_str(),
                t,
                r.median_us,
                r.p95_us,
                r.ops_per_second);
        }
    }

    std::string cpu_model()
    {
        std::ifstream in{"/proc/cpuinfo"};
        std::string line;
        while (std::getline(in, line)) {
            if (line.starts_with("model name")) {
                size_t const colon = line.find(':');
                if (colon != std::string::npos && colon + 2 <= line.size()) {
                    return line.substr(colon + 2);
                }
            }
        }
        return "unknown";
    }
}

// NOLINTNEXTLINE(bugprone-exception-escape): an exception ends the benchmark
int main()
{
    unsigned const hardware_threads =
        std::max(1u, std::thread::hardware_concurrency());
    std::vector<unsigned> thread_counts;
    for (unsigned t = 1; t < hardware_threads; t *= 2) {
        thread_counts.push_back(t);
    }
    thread_counts.push_back(hardware_threads);

    sha256::Backend const &best = sha256::best_backend();
    Case const ml_dsa = ml_dsa_65_case();
    Case const slh_dsa = slh_dsa_sha2_128s_case(best);

    std::printf(
        "CPU: %s, hardware threads: %u\n"
        "Best SHA-256 backend: %.*s\n"
        "Signatures: %zu ML-DSA-65, %zu SLH-DSA-SHA2-128s\n\n",
        cpu_model().c_str(),
        hardware_threads,
        static_cast<int>(best.name.size()),
        best.name.data(),
        ml_dsa.inputs,
        slh_dsa.inputs);
    std::printf(
        "%-52s %7s %10s %10s %14s\n",
        "case",
        "threads",
        "median us",
        "p95 us",
        "ops/s total");

    run_rows(secp256k1_case(), thread_counts);
    run_rows(ml_dsa, thread_counts);
    run_rows(slh_dsa, thread_counts);

    // One thread on each slower SHA-256 backend, as on a CPU without the
    // extensions the best one needs
    for (sha256::Backend const *const backend : sha256::supported_backends()) {
        if (backend != &best) {
            run_rows(slh_dsa_sha2_128s_case(*backend), {1});
        }
    }

    run_rows(
        keccak256_case("keccak256, ECDSA transfer (142 + 73 B)", {142, 73}),
        {1});
    run_rows(
        keccak256_case(
            "keccak256, ML-DSA-65 transfer (5370 + 2059 + 1953 B)",
            {5370, 2059, 1953}),
        {1});
    run_rows(
        keccak256_case(
            "keccak256, SLH-DSA transfer (7995 + 131 + 33 B)", {7995, 131, 33}),
        {1});
}
