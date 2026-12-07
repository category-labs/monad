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

// SHA-256 at the level of the compression function, for hash-based signature
// verification. Unlike monad_sha256() this exposes chaining values, so a
// caller can resume from a cached midstate, and a multi-lane entry point that
// compresses many independent blocks in one call so that a backend can
// interleave or vectorize across lanes.

#include <category/core/config.hpp>

#include <array>
#include <cstddef>
#include <cstdint>
#include <span>
#include <string_view>

MONAD_NAMESPACE_BEGIN

namespace sha256
{
    inline constexpr size_t BLOCK_SIZE = 64;
    inline constexpr size_t DIGEST_SIZE = 32;

    using State = std::array<uint32_t, 8>;
    using Block = std::array<uint8_t, BLOCK_SIZE>;

    inline constexpr State INITIAL_STATE = {
        0x6a09e667,
        0xbb67ae85,
        0x3c6ef372,
        0xa54ff53a,
        0x510e527f,
        0x9b05688c,
        0x1f83d9ab,
        0x5be0cd19};

    // An implementation of the compression function. Every backend computes
    // the same function; they differ only in speed.
    struct Backend
    {
        std::string_view name;

        // Compresses nblocks consecutive 64-byte blocks into state.
        void (*compress)(
            State &state, uint8_t const *blocks, size_t nblocks) noexcept;

        // For each i < lanes: out[i] = compress(iv, blocks[i]). The lanes are
        // independent, so a backend may process them in parallel; callers
        // should pass as many lanes as they have available. None of iv,
        // blocks and out may overlap: backends differ in whether they read
        // iv and a later block before or after writing an earlier out[i].
        void (*compress_lanes)(
            State const &iv, Block const *blocks, State *out,
            size_t lanes) noexcept;
    };

    // The fastest backend this CPU supports.
    Backend const &best_backend() noexcept;

    // Every backend this CPU can run, portable first. That includes the
    // ones best_backend() passes over here, which tests exercise all the
    // same.
    std::span<Backend const *const> supported_backends() noexcept;

    // Checks backend's compress against known answers, and its
    // compress_lanes against the portable backend at every lane count up to
    // 33, including that it leaves the lanes past the count alone. On a
    // mismatch it prints a message to stderr and aborts. The registry runs it
    // on each backend as the program starts, before listing the backend.
    void self_test(Backend const &backend) noexcept;

    // Incremental SHA-256 over a backend's compression function.
    class Hasher
    {
        Backend const *backend_;
        State state_;
        uint64_t length_;
        size_t buffered_;
        alignas(16) Block buffer_;

    public:
        explicit Hasher(Backend const &backend = best_backend()) noexcept;

        // Resumes from the chaining value `state`, reached after compressing
        // `blocks` whole blocks. `blocks` is 32 bits so that neither the byte
        // count nor the bit count the padding encodes can wrap; SHA-256 is
        // defined only for messages under 2^64 bits (2^55 blocks) anyway.
        Hasher(
            Backend const &backend, State const &state,
            uint32_t blocks) noexcept;

        void update(std::span<uint8_t const> data) noexcept;

        // Pads and returns the final chaining value; the digest is its words
        // in big-endian order. The hasher must not be used afterwards.
        State finalize_state() noexcept;

        std::array<uint8_t, DIGEST_SIZE> finalize() noexcept;
    };
}

MONAD_NAMESPACE_END
