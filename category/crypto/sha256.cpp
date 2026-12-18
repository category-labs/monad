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

#include <category/core/config.hpp>
#include <category/crypto/sha256.hpp>

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <span>
#include <string_view>
#include <utility>

#if defined(__x86_64__)
    #include <cpuid.h>
    #include <immintrin.h>
#endif

MONAD_ANONYMOUS_NAMESPACE_BEGIN

using sha256::Backend;
using sha256::Block;
using sha256::BLOCK_SIZE;
using sha256::State;

static_assert(std::endian::native == std::endian::little);

[[gnu::always_inline]] inline uint32_t load_be32(uint8_t const *const src)
{
    uint32_t x;
    std::memcpy(&x, src, sizeof(x));
    return std::byteswap(x);
}

[[gnu::always_inline]] inline void
store_be32(uint8_t *const dst, uint32_t const x)
{
    uint32_t const be = std::byteswap(x);
    std::memcpy(dst, &be, sizeof(be));
}

[[gnu::always_inline]] inline void
store_be64(uint8_t *const dst, uint64_t const x)
{
    uint64_t const be = std::byteswap(x);
    std::memcpy(dst, &be, sizeof(be));
}

// FIPS 180-4 §4.2.2
alignas(16) constexpr std::array<uint32_t, 64> K = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1,
    0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
    0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
    0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147,
    0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
    0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
    0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
    0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
    0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};

// FIPS 180-4 §4.1.2
[[gnu::always_inline]] inline uint32_t big_sigma0(uint32_t const x)
{
    return std::rotr(x, 2) ^ std::rotr(x, 13) ^ std::rotr(x, 22);
}

[[gnu::always_inline]] inline uint32_t big_sigma1(uint32_t const x)
{
    return std::rotr(x, 6) ^ std::rotr(x, 11) ^ std::rotr(x, 25);
}

[[gnu::always_inline]] inline uint32_t small_sigma0(uint32_t const x)
{
    return std::rotr(x, 7) ^ std::rotr(x, 18) ^ (x >> 3);
}

[[gnu::always_inline]] inline uint32_t small_sigma1(uint32_t const x)
{
    return std::rotr(x, 17) ^ std::rotr(x, 19) ^ (x >> 10);
}

// One round, renaming the working variables instead of shifting them: only
// d and h are written, h becoming the round's new a and d its new e. The
// caller rotates the argument order by one position per round.
//
// Maj(a, b, c) = b ^ ((a ^ b) & (b ^ c)), and this round's b ^ c is the
// previous round's a ^ b, so bc carries it from round to round.
[[gnu::always_inline]] inline void sha_round(
    uint32_t const a, uint32_t const b, [[maybe_unused]] uint32_t const c,
    uint32_t &d, uint32_t const e, uint32_t const f, uint32_t const g,
    uint32_t &h, uint32_t &bc, uint32_t const k_plus_w)
{
    uint32_t const ab = a ^ b;
    h += big_sigma1(e) + (g ^ (e & (f ^ g))) + k_plus_w; // Ch(e, f, g)
    d += h;
    h += big_sigma0(a) + (b ^ (ab & bc)); // Maj(a, b, c)
    bc = ab;
}

// Eight rounds, after which every variable is back in its original role
[[gnu::always_inline]] inline void eight_rounds(
    uint32_t &a, uint32_t &b, uint32_t &c, uint32_t &d, uint32_t &e,
    uint32_t &f, uint32_t &g, uint32_t &h, uint32_t &bc,
    uint32_t const *const k, uint32_t const *const w)
{
    sha_round(a, b, c, d, e, f, g, h, bc, k[0] + w[0]);
    sha_round(h, a, b, c, d, e, f, g, bc, k[1] + w[1]);
    sha_round(g, h, a, b, c, d, e, f, bc, k[2] + w[2]);
    sha_round(f, g, h, a, b, c, d, e, bc, k[3] + w[3]);
    sha_round(e, f, g, h, a, b, c, d, bc, k[4] + w[4]);
    sha_round(d, e, f, g, h, a, b, c, bc, k[5] + w[5]);
    sha_round(c, d, e, f, g, h, a, b, bc, k[6] + w[6]);
    sha_round(b, c, d, e, f, g, h, a, bc, k[7] + w[7]);
}

void compress_portable(
    State &state, uint8_t const *const blocks, size_t const nblocks) noexcept
{
    for (size_t blk = 0; blk < nblocks; ++blk) {
        uint8_t const *const p = blocks + blk * BLOCK_SIZE;

        // The schedule does not depend on the working variables, so it is
        // computed up front, off the rounds' dependency chain
        std::array<uint32_t, 64> w;
        for (size_t t = 0; t < 16; ++t) {
            w[t] = load_be32(p + 4 * t);
        }
        for (size_t t = 16; t < 64; ++t) {
            w[t] = w[t - 16] + small_sigma0(w[t - 15]) + w[t - 7] +
                   small_sigma1(w[t - 2]);
        }

        uint32_t a = state[0];
        uint32_t b = state[1];
        uint32_t c = state[2];
        uint32_t d = state[3];
        uint32_t e = state[4];
        uint32_t f = state[5];
        uint32_t g = state[6];
        uint32_t h = state[7];
        uint32_t bc = b ^ c;

        for (size_t t = 0; t < 64; t += 8) {
            eight_rounds(a, b, c, d, e, f, g, h, bc, &K[t], &w[t]);
        }

        state[0] += a;
        state[1] += b;
        state[2] += c;
        state[3] += d;
        state[4] += e;
        state[5] += f;
        state[6] += g;
        state[7] += h;
    }
}

// Lanes for a backend that has no multi-buffer kernel: one at a time.
template <auto Compress>
void compress_lanes_serial(
    State const &iv, Block const *const blocks, State *const out,
    size_t const lanes) noexcept
{
    for (size_t i = 0; i < lanes; ++i) {
        out[i] = iv;
        Compress(out[i], blocks[i].data(), 1);
    }
}

#if defined(__x86_64__)

// SHA-NI has only a legacy SSE encoding, with no VEX or EVEX form, so its
// operands are confined to xmm0-15. The kernels require AVX2 as well as SHA-NI,
// so the vector arithmetic around the SHA instructions is VEX encoded and
// non-destructive; every CPU with both (Zen 1 and later, Ice Lake and later,
// Gracemont) qualifies. Mixing the two encodings costs nothing while the upper
// halves of the ymm registers are clean, as they are here.

// Four rounds: the low two words of msg_k feed the first SHA256RNDS2, the
// high two the second. state0 holds ABEF and state1 CDGH, in the lane order
// SHA256RNDS2 expects.
[[gnu::target("sha,avx2"), gnu::always_inline]] inline void
shani_rounds4(__m128i &state0, __m128i &state1, __m128i const msg_k)
{
    state1 = _mm_sha256rnds2_epu32(state1, state0, msg_k);
    state0 =
        _mm_sha256rnds2_epu32(state0, state1, _mm_shuffle_epi32(msg_k, 0x0e));
}

// Message schedule words 4i..4i+3 from the previous sixteen, held as
// w0 = W[4i-16..4i-13], w1 = W[4i-12..], w2 = W[4i-8..], w3 = W[4i-4..].
[[gnu::target("sha,avx2"), gnu::always_inline]] inline __m128i shani_schedule(
    __m128i const w0, __m128i const w1, __m128i const w2, __m128i const w3)
{
    __m128i const t =
        _mm_add_epi32(_mm_sha256msg1_epu32(w0, w1), _mm_alignr_epi8(w3, w2, 4));
    return _mm_sha256msg2_epu32(t, w3);
}

[[gnu::target("sha,avx2"), gnu::always_inline]] inline __m128i
shani_k(size_t const i)
{
    return _mm_load_si128(reinterpret_cast<__m128i const *>(&K[4 * i]));
}

// The working state as SHA256RNDS2 wants it: ABEF and CDGH
[[gnu::target("sha,avx2"), gnu::always_inline]] inline void
shani_load_state(State const &state, __m128i &state0, __m128i &state1)
{
    __m128i const abcd =
        _mm_loadu_si128(reinterpret_cast<__m128i const *>(&state[0]));
    __m128i const efgh =
        _mm_loadu_si128(reinterpret_cast<__m128i const *>(&state[4]));
    __m128i const badc = _mm_shuffle_epi32(abcd, 0xb1);
    __m128i const hgfe = _mm_shuffle_epi32(efgh, 0x1b);
    state0 = _mm_alignr_epi8(badc, hgfe, 8); // ABEF
    state1 = _mm_blend_epi16(hgfe, badc, 0xf0); // CDGH
}

[[gnu::target("sha,avx2"), gnu::always_inline]] inline void
shani_store_state(__m128i const state0, __m128i const state1, State &state)
{
    __m128i const feba = _mm_shuffle_epi32(state0, 0x1b);
    __m128i const dchg = _mm_shuffle_epi32(state1, 0xb1);
    _mm_storeu_si128(
        reinterpret_cast<__m128i *>(&state[0]),
        _mm_blend_epi16(feba, dchg, 0xf0)); // ABCD
    _mm_storeu_si128(
        reinterpret_cast<__m128i *>(&state[4]),
        _mm_alignr_epi8(dchg, feba, 8)); // EFGH
}

// Message words 4i..4i+3 of a block, as big-endian integers
[[gnu::target("sha,avx2"), gnu::always_inline]] inline __m128i
shani_load_words(uint8_t const *const block, size_t const i)
{
    __m128i const bswap =
        _mm_set_epi64x(0x0c0d0e0f08090a0bULL, 0x0405060700010203ULL);
    return _mm_shuffle_epi8(
        _mm_loadu_si128(reinterpret_cast<__m128i const *>(block + 16 * i)),
        bswap);
}

[[gnu::target("sha,avx2")]] void compress_shani(
    State &state, uint8_t const *const blocks, size_t const nblocks) noexcept
{
    __m128i state0;
    __m128i state1;
    shani_load_state(state, state0, state1);

    for (size_t blk = 0; blk < nblocks; ++blk) {
        uint8_t const *const p = blocks + blk * BLOCK_SIZE;
        __m128i const save0 = state0;
        __m128i const save1 = state1;

        __m128i w0 = shani_load_words(p, 0);
        __m128i w1 = shani_load_words(p, 1);
        __m128i w2 = shani_load_words(p, 2);
        __m128i w3 = shani_load_words(p, 3);

        shani_rounds4(state0, state1, _mm_add_epi32(w0, shani_k(0)));
        shani_rounds4(state0, state1, _mm_add_epi32(w1, shani_k(1)));
        shani_rounds4(state0, state1, _mm_add_epi32(w2, shani_k(2)));
        shani_rounds4(state0, state1, _mm_add_epi32(w3, shani_k(3)));

        for (size_t i = 4; i < 16; i += 4) {
            w0 = shani_schedule(w0, w1, w2, w3);
            shani_rounds4(state0, state1, _mm_add_epi32(w0, shani_k(i)));
            w1 = shani_schedule(w1, w2, w3, w0);
            shani_rounds4(state0, state1, _mm_add_epi32(w1, shani_k(i + 1)));
            w2 = shani_schedule(w2, w3, w0, w1);
            shani_rounds4(state0, state1, _mm_add_epi32(w2, shani_k(i + 2)));
            w3 = shani_schedule(w3, w0, w1, w2);
            shani_rounds4(state0, state1, _mm_add_epi32(w3, shani_k(i + 3)));
        }

        state0 = _mm_add_epi32(state0, save0);
        state1 = _mm_add_epi32(state1, save1);
    }

    shani_store_state(state0, state1, state);
}

// One block in each of sizeof...(J) independent lanes, all starting from the
// chaining value iv0/iv1. A single stream is bound by SHA256RNDS2 latency;
// independent lanes give the core rounds to overlap. Each step is written
// out once per lane with a fold expression over J, so the lanes are
// interleaved and their state stays in registers without relying on the
// compiler to unroll a loop.
template <size_t... J>
[[gnu::target("sha,avx2"), gnu::always_inline]] inline void shani_lanes(
    __m128i const iv0, __m128i const iv1, Block const *const blocks,
    State *const out, std::index_sequence<J...>)
{
    constexpr size_t N = sizeof...(J);
    __m128i s0[N]{((void)J, iv0)...};
    __m128i s1[N]{((void)J, iv1)...};
    __m128i w0[N]{shani_load_words(blocks[J].data(), 0)...};
    __m128i w1[N]{shani_load_words(blocks[J].data(), 1)...};
    __m128i w2[N]{shani_load_words(blocks[J].data(), 2)...};
    __m128i w3[N]{shani_load_words(blocks[J].data(), 3)...};

    // Rounds 4i to 4i+3 take the words of group i, and group i + 1's words
    // are computed ahead of those rounds rather than after them. The
    // dependencies are the same either way; with GCC 15 on Zen 4 this order
    // is three or four cycles a block faster. The groups are written out:
    // left as a loop they are 3 cycles a block slower in the AVX-512VL build
    // with GCC 15, and 13 with Clang 19.
    (shani_rounds4(s0[J], s1[J], _mm_add_epi32(w0[J], shani_k(0))), ...);
    (shani_rounds4(s0[J], s1[J], _mm_add_epi32(w1[J], shani_k(1))), ...);
    (shani_rounds4(s0[J], s1[J], _mm_add_epi32(w2[J], shani_k(2))), ...);
    ((w0[J] = shani_schedule(w0[J], w1[J], w2[J], w3[J])), ...);
    (shani_rounds4(s0[J], s1[J], _mm_add_epi32(w3[J], shani_k(3))), ...);
    ((w1[J] = shani_schedule(w1[J], w2[J], w3[J], w0[J])), ...);
    (shani_rounds4(s0[J], s1[J], _mm_add_epi32(w0[J], shani_k(4))), ...);
    ((w2[J] = shani_schedule(w2[J], w3[J], w0[J], w1[J])), ...);
    (shani_rounds4(s0[J], s1[J], _mm_add_epi32(w1[J], shani_k(5))), ...);
    ((w3[J] = shani_schedule(w3[J], w0[J], w1[J], w2[J])), ...);
    (shani_rounds4(s0[J], s1[J], _mm_add_epi32(w2[J], shani_k(6))), ...);
    ((w0[J] = shani_schedule(w0[J], w1[J], w2[J], w3[J])), ...);
    (shani_rounds4(s0[J], s1[J], _mm_add_epi32(w3[J], shani_k(7))), ...);
    ((w1[J] = shani_schedule(w1[J], w2[J], w3[J], w0[J])), ...);
    (shani_rounds4(s0[J], s1[J], _mm_add_epi32(w0[J], shani_k(8))), ...);
    ((w2[J] = shani_schedule(w2[J], w3[J], w0[J], w1[J])), ...);
    (shani_rounds4(s0[J], s1[J], _mm_add_epi32(w1[J], shani_k(9))), ...);
    ((w3[J] = shani_schedule(w3[J], w0[J], w1[J], w2[J])), ...);
    (shani_rounds4(s0[J], s1[J], _mm_add_epi32(w2[J], shani_k(10))), ...);
    ((w0[J] = shani_schedule(w0[J], w1[J], w2[J], w3[J])), ...);
    (shani_rounds4(s0[J], s1[J], _mm_add_epi32(w3[J], shani_k(11))), ...);
    ((w1[J] = shani_schedule(w1[J], w2[J], w3[J], w0[J])), ...);
    (shani_rounds4(s0[J], s1[J], _mm_add_epi32(w0[J], shani_k(12))), ...);
    ((w2[J] = shani_schedule(w2[J], w3[J], w0[J], w1[J])), ...);
    (shani_rounds4(s0[J], s1[J], _mm_add_epi32(w1[J], shani_k(13))), ...);
    ((w3[J] = shani_schedule(w3[J], w0[J], w1[J], w2[J])), ...);
    (shani_rounds4(s0[J], s1[J], _mm_add_epi32(w2[J], shani_k(14))), ...);
    (shani_rounds4(s0[J], s1[J], _mm_add_epi32(w3[J], shani_k(15))), ...);

    (shani_store_state(
         _mm_add_epi32(s0[J], iv0), _mm_add_epi32(s1[J], iv1), out[J]),
     ...);
}

// Width lanes at a time, then the remainder at half the width, and so on
template <size_t Width>
[[gnu::target("sha,avx2"), gnu::always_inline]] inline void shani_lanes_by(
    __m128i const iv0, __m128i const iv1, Block const *const blocks,
    State *const out, size_t const lanes)
{
    size_t i = 0;
    for (; i + Width <= lanes; i += Width) {
        shani_lanes(
            iv0, iv1, blocks + i, out + i, std::make_index_sequence<Width>{});
    }
    if constexpr (Width > 1) {
        shani_lanes_by<Width / 2>(iv0, iv1, blocks + i, out + i, lanes - i);
    }
}

// Four lanes at a time. On Zen 4 SHA256RNDS2 has a latency of 4 cycles and a
// throughput of one a cycle, so one stream takes about 130 cycles a block and
// four lanes are enough to cover the latency. Four lanes take about 60 cycles
// a block, against 65 for two. What bounds them is the total op count rather
// than the rounds: SHA256MSG1 is about two ops and SHA256MSG2 about four, so
// the message schedule issues more ops than the 32 SHA256RNDS2 do.
template <size_t Width>
[[gnu::target("sha,avx2")]] void compress_lanes_shani(
    State const &iv, Block const *const blocks, State *const out,
    size_t const lanes) noexcept
{
    __m128i iv0;
    __m128i iv1;
    shani_load_state(iv, iv0, iv1);
    shani_lanes_by<Width>(iv0, iv1, blocks, out, lanes);
}

// The same kernel built for AVX-512VL. The SHA instructions still need their
// operands in xmm0-15, and the four lanes' state and message words do not all
// fit there; with xmm16-31 available the compiler keeps them in registers
// rather than spilling to the stack. On Zen 4 this takes four lanes from
// about 60 cycles a block to about 53.
template <size_t Width>
[[gnu::target("sha,avx2,avx512vl,avx512bw")]] void compress_lanes_shani_avx512(
    State const &iv, Block const *const blocks, State *const out,
    size_t const lanes) noexcept
{
    __m128i iv0;
    __m128i iv1;
    shani_load_state(iv, iv0, iv1);
    shani_lanes_by<Width>(iv0, iv1, blocks, out, lanes);
}

// Eight lanes, one in each 32-bit element of a ymm register: the portable
// rounds carried out on eight blocks at once, for a CPU that has AVX2 but
// neither SHA-NI nor AVX-512. AVX2 has no rotate and no three-input logic
// instruction, so a rotate is two shifts and an OR, and Ch and Maj are three
// instructions each. On Zen 4 a pass takes about 1060 cycles, which is 133 a
// block with all eight lanes in use, against about 690 a block for
// compress_portable.
template <unsigned R>
[[gnu::target("avx2"), gnu::always_inline]] inline __m256i
x8_rotr(__m256i const x)
{
    return _mm256_or_si256(
        _mm256_srli_epi32(x, R), _mm256_slli_epi32(x, 32 - R));
}

[[gnu::target("avx2"), gnu::always_inline]] inline __m256i
x8_xor3(__m256i const x, __m256i const y, __m256i const z)
{
    return _mm256_xor_si256(_mm256_xor_si256(x, y), z);
}

[[gnu::target("avx2"), gnu::always_inline]] inline __m256i
x8_add(__m256i const x, __m256i const y)
{
    return _mm256_add_epi32(x, y);
}

[[gnu::target("avx2"), gnu::always_inline]] inline __m256i
x8_small_sigma0(__m256i const x)
{
    return x8_xor3(x8_rotr<7>(x), x8_rotr<18>(x), _mm256_srli_epi32(x, 3));
}

[[gnu::target("avx2"), gnu::always_inline]] inline __m256i
x8_small_sigma1(__m256i const x)
{
    return x8_xor3(x8_rotr<17>(x), x8_rotr<19>(x), _mm256_srli_epi32(x, 10));
}

// One round, renaming the working variables and carrying a ^ b as sha_round
// does
[[gnu::target("avx2"), gnu::always_inline]] inline void x8_round(
    __m256i const a, __m256i const b, [[maybe_unused]] __m256i const c,
    __m256i &d, __m256i const e, __m256i const f, __m256i const g, __m256i &h,
    __m256i &bc, __m256i const k_plus_w)
{
    __m256i const ab = _mm256_xor_si256(a, b);
    __m256i const sigma1 =
        x8_xor3(x8_rotr<6>(e), x8_rotr<11>(e), x8_rotr<25>(e));
    __m256i const ch =
        _mm256_xor_si256(g, _mm256_and_si256(e, _mm256_xor_si256(f, g)));
    h = x8_add(x8_add(h, k_plus_w), x8_add(sigma1, ch));
    d = x8_add(d, h);
    __m256i const sigma0 =
        x8_xor3(x8_rotr<2>(a), x8_rotr<13>(a), x8_rotr<22>(a));
    __m256i const maj = _mm256_xor_si256(b, _mm256_and_si256(ab, bc));
    h = x8_add(h, x8_add(sigma0, maj));
    bc = ab;
}

// A round on w[j], which holds W[t], and with Expand its replacement by
// W[t+16], as x16_step does
template <bool Expand>
[[gnu::target("avx2"), gnu::always_inline]] inline void x8_step(
    __m256i const a, __m256i const b, __m256i const c, __m256i &d,
    __m256i const e, __m256i const f, __m256i const g, __m256i &h, __m256i &bc,
    uint32_t const k, __m256i *const w, size_t const j)
{
    x8_round(
        a,
        b,
        c,
        d,
        e,
        f,
        g,
        h,
        bc,
        x8_add(w[j], _mm256_set1_epi32(static_cast<int>(k))));
    if constexpr (Expand) {
        w[j] = x8_add(
            x8_add(w[j], x8_small_sigma0(w[(j + 1) % 16])),
            x8_add(w[(j + 9) % 16], x8_small_sigma1(w[(j + 14) % 16])));
    }
}

template <bool Expand>
[[gnu::target("avx2"), gnu::always_inline]] inline void x8_eight_rounds(
    __m256i &a, __m256i &b, __m256i &c, __m256i &d, __m256i &e, __m256i &f,
    __m256i &g, __m256i &h, __m256i &bc, uint32_t const *const k,
    __m256i *const w, size_t const j)
{
    x8_step<Expand>(a, b, c, d, e, f, g, h, bc, k[0], w, j);
    x8_step<Expand>(h, a, b, c, d, e, f, g, bc, k[1], w, j + 1);
    x8_step<Expand>(g, h, a, b, c, d, e, f, bc, k[2], w, j + 2);
    x8_step<Expand>(f, g, h, a, b, c, d, e, bc, k[3], w, j + 3);
    x8_step<Expand>(e, f, g, h, a, b, c, d, bc, k[4], w, j + 4);
    x8_step<Expand>(d, e, f, g, h, a, b, c, bc, k[5], w, j + 5);
    x8_step<Expand>(c, d, e, f, g, h, a, b, bc, k[6], w, j + 6);
    x8_step<Expand>(b, c, d, e, f, g, h, a, bc, k[7], w, j + 7);
}

// The transpose of the 8x8 matrix of words whose rows are in[0..7]: out[j]
// gets element j of each in[i]
[[gnu::target("avx2"), gnu::always_inline]] inline void
x8_transpose(__m256i const *const in, __m256i *const out)
{
    // After the two unpack stages, the 128-bit half c of u[4 * g + m] holds
    // word 4 * c + m of rows 4 * g to 4 * g + 3.
    __m256i t[8];
    #pragma GCC unroll 4
    for (size_t i = 0; i < 8; i += 2) {
        t[i] = _mm256_unpacklo_epi32(in[i], in[i + 1]);
        t[i + 1] = _mm256_unpackhi_epi32(in[i], in[i + 1]);
    }
    __m256i u[8];
    #pragma GCC unroll 2
    for (size_t i = 0; i < 8; i += 4) {
        u[i] = _mm256_unpacklo_epi64(t[i], t[i + 2]);
        u[i + 1] = _mm256_unpackhi_epi64(t[i], t[i + 2]);
        u[i + 2] = _mm256_unpacklo_epi64(t[i + 1], t[i + 3]);
        u[i + 3] = _mm256_unpackhi_epi64(t[i + 1], t[i + 3]);
    }
    #pragma GCC unroll 4
    for (size_t m = 0; m < 4; ++m) {
        out[m] = _mm256_permute2x128_si256(u[m], u[4 + m], 0x20);
        out[4 + m] = _mm256_permute2x128_si256(u[m], u[4 + m], 0x31);
    }
}

// w[j] gets word j of each lane's block. Lanes past `lanes` repeat lane 0;
// their results are discarded.
[[gnu::target("avx2"), gnu::always_inline]] inline void
x8_load_words(Block const *const blocks, size_t const lanes, __m256i *const w)
{
    __m256i const bswap = _mm256_set_epi32(
        0x0c0d0e0f,
        0x08090a0b,
        0x04050607,
        0x00010203,
        0x0c0d0e0f,
        0x08090a0b,
        0x04050607,
        0x00010203);
    __m256i low[8];
    __m256i high[8];
    #pragma GCC unroll 8
    for (size_t i = 0; i < 8; ++i) {
        uint8_t const *const p = blocks[i < lanes ? i : 0].data();
        low[i] = _mm256_shuffle_epi8(
            _mm256_loadu_si256(reinterpret_cast<__m256i const *>(p)), bswap);
        high[i] = _mm256_shuffle_epi8(
            _mm256_loadu_si256(reinterpret_cast<__m256i const *>(p + 32)),
            bswap);
    }
    x8_transpose(low, w);
    x8_transpose(high, w + 8);
}

// One pass: lanes, at most eight, of them
[[gnu::target("avx2"), gnu::always_inline]] inline void x8_compress(
    State const &iv, Block const *const blocks, State *const out,
    size_t const lanes)
{
    __m256i w[16];
    x8_load_words(blocks, lanes, w);

    __m256i s[8];
    #pragma GCC unroll 8
    for (size_t i = 0; i < 8; ++i) {
        s[i] = _mm256_set1_epi32(static_cast<int>(iv[i]));
    }
    __m256i a = s[0];
    __m256i b = s[1];
    __m256i c = s[2];
    __m256i d = s[3];
    __m256i e = s[4];
    __m256i f = s[5];
    __m256i g = s[6];
    __m256i h = s[7];
    __m256i bc = _mm256_xor_si256(b, c);

    for (size_t t = 0; t < 48; t += 16) {
        x8_eight_rounds<true>(a, b, c, d, e, f, g, h, bc, &K[t], w, 0);
        x8_eight_rounds<true>(a, b, c, d, e, f, g, h, bc, &K[t + 8], w, 8);
    }
    x8_eight_rounds<false>(a, b, c, d, e, f, g, h, bc, &K[48], w, 0);
    x8_eight_rounds<false>(a, b, c, d, e, f, g, h, bc, &K[56], w, 8);

    s[0] = x8_add(s[0], a);
    s[1] = x8_add(s[1], b);
    s[2] = x8_add(s[2], c);
    s[3] = x8_add(s[3], d);
    s[4] = x8_add(s[4], e);
    s[5] = x8_add(s[5], f);
    s[6] = x8_add(s[6], g);
    s[7] = x8_add(s[7], h);

    // Row i of the transpose is lane i's eight state words
    __m256i states[8];
    x8_transpose(s, states);
    #pragma GCC unroll 8
    for (size_t i = 0; i < 8; ++i) {
        if (i < lanes) {
            _mm256_storeu_si256(
                reinterpret_cast<__m256i *>(out[i].data()), states[i]);
        }
    }
}

// A pass of the eight-lane kernel costs the same for one lane as for eight.
// On Zen 4 that is about a block and a half of compress_portable, so two
// lanes would already gain there; the threshold of three leaves a margin for
// the older CPUs this backend is chosen on, where it has not been measured.
// Fewer lanes than that go to compress_portable.
[[gnu::target("avx2")]] void compress_lanes_x8(
    State const &iv, Block const *const blocks, State *const out,
    size_t const lanes) noexcept
{
    constexpr size_t min_x8_lanes = 3;
    size_t base = 0;
    while (lanes - base >= min_x8_lanes) {
        size_t const n = std::min<size_t>(lanes - base, 8);
        x8_compress(iv, blocks + base, out + base, n);
        base += n;
    }
    compress_lanes_serial<compress_portable>(
        iv, blocks + base, out + base, lanes - base);
}

// Sixteen lanes, one in each 32-bit element of a zmm register. Each working
// variable and message word is a register, so these are the portable rounds
// carried out on sixteen blocks at once, with VPRORD for the rotates and
// VPTERNLOGD computing each of Ch, Maj and the three-way XORs of the sigmas
// in one instruction.
//
// A block takes about 130 zmm instructions, 42 of them rotates or shifts.
// Zen 4 executes each 512-bit instruction as two 256-bit halves, so it
// retires about two zmm adds or ternary logic ops a cycle and one rotate,
// and this kernel takes about 70 cycles a block there, against 53 for four
// lanes of SHA-NI. Processors that execute 512-bit instructions whole, such
// as Zen 5 and Intel's AVX-512 parts, should need about half the cycles.

template <unsigned R>
[[gnu::target("avx2,avx512f,avx512bw"), gnu::always_inline]] inline __m512i
x16_rotr(__m512i const x)
{
    return _mm512_ror_epi32(x, R);
}

[[gnu::target("avx2,avx512f,avx512bw"), gnu::always_inline]] inline __m512i
x16_xor3(__m512i const x, __m512i const y, __m512i const z)
{
    return _mm512_ternarylogic_epi32(x, y, z, 0x96);
}

[[gnu::target("avx2,avx512f,avx512bw"), gnu::always_inline]] inline __m512i
x16_add(__m512i const x, __m512i const y)
{
    return _mm512_add_epi32(x, y);
}

// The target attribute does not extend to lambdas, so these are functions
[[gnu::target("avx2,avx512f,avx512bw"), gnu::always_inline]] inline __m512i
x16_small_sigma0(__m512i const x)
{
    return x16_xor3(x16_rotr<7>(x), x16_rotr<18>(x), _mm512_srli_epi32(x, 3));
}

[[gnu::target("avx2,avx512f,avx512bw"), gnu::always_inline]] inline __m512i
x16_small_sigma1(__m512i const x)
{
    return x16_xor3(x16_rotr<17>(x), x16_rotr<19>(x), _mm512_srli_epi32(x, 10));
}

[[gnu::target("avx2,avx512f,avx512bw"), gnu::always_inline]] inline __m512i
x16_k_plus_w(uint32_t const k, __m512i const w)
{
    return x16_add(w, _mm512_set1_epi32(static_cast<int>(k)));
}

// One round, renaming the working variables as sha_round does
[[gnu::target("avx2,avx512f,avx512bw"), gnu::always_inline]] inline void
x16_round(
    __m512i const a, __m512i const b, __m512i const c, __m512i &d,
    __m512i const e, __m512i const f, __m512i const g, __m512i &h,
    __m512i const k_plus_w)
{
    __m512i const sigma1 =
        x16_xor3(x16_rotr<6>(e), x16_rotr<11>(e), x16_rotr<25>(e));
    __m512i const ch = _mm512_ternarylogic_epi32(e, f, g, 0xca);
    h = x16_add(x16_add(h, k_plus_w), x16_add(sigma1, ch));
    d = x16_add(d, h);
    __m512i const sigma0 =
        x16_xor3(x16_rotr<2>(a), x16_rotr<13>(a), x16_rotr<22>(a));
    __m512i const maj = _mm512_ternarylogic_epi32(a, b, c, 0xe8);
    h = x16_add(h, x16_add(sigma0, maj));
}

// A round on w[j], which holds W[t]. With Expand it then replaces w[j] by
// W[t+16], sixteen rounds before that word is used: the words the
// recurrence reads, at j + 1, j + 9 and j + 14 modulo 16, are W[t+1], W[t+9]
// and W[t+14], none of them replaced yet. The dependencies are the same as
// when sixteen words are computed and then used in sixteen rounds, but on
// Zen 4 spreading the schedule among the rounds is about 9% faster.
template <bool Expand>
[[gnu::target("avx2,avx512f,avx512bw"), gnu::always_inline]] inline void
x16_step(
    __m512i const a, __m512i const b, __m512i const c, __m512i &d,
    __m512i const e, __m512i const f, __m512i const g, __m512i &h,
    uint32_t const k, __m512i *const w, size_t const j)
{
    x16_round(a, b, c, d, e, f, g, h, x16_k_plus_w(k, w[j]));
    if constexpr (Expand) {
        w[j] = x16_add(
            x16_add(w[j], x16_small_sigma0(w[(j + 1) % 16])),
            x16_add(w[(j + 9) % 16], x16_small_sigma1(w[(j + 14) % 16])));
    }
}

// Eight rounds on w[j..j+7], after which every variable is back in its
// original role
template <bool Expand>
[[gnu::target("avx2,avx512f,avx512bw"), gnu::always_inline]] inline void
x16_eight_rounds(
    __m512i &a, __m512i &b, __m512i &c, __m512i &d, __m512i &e, __m512i &f,
    __m512i &g, __m512i &h, uint32_t const *const k, __m512i *const w,
    size_t const j)
{
    x16_step<Expand>(a, b, c, d, e, f, g, h, k[0], w, j);
    x16_step<Expand>(h, a, b, c, d, e, f, g, k[1], w, j + 1);
    x16_step<Expand>(g, h, a, b, c, d, e, f, k[2], w, j + 2);
    x16_step<Expand>(f, g, h, a, b, c, d, e, k[3], w, j + 3);
    x16_step<Expand>(e, f, g, h, a, b, c, d, k[4], w, j + 4);
    x16_step<Expand>(d, e, f, g, h, a, b, c, k[5], w, j + 5);
    x16_step<Expand>(c, d, e, f, g, h, a, b, k[6], w, j + 6);
    x16_step<Expand>(b, c, d, e, f, g, h, a, k[7], w, j + 7);
}

// w[j] gets word j of each lane's block. Lanes past `lanes` repeat lane 0;
// their results are discarded.
[[gnu::target("avx2,avx512f,avx512bw"), gnu::always_inline]] inline void
x16_load_words(Block const *const blocks, size_t const lanes, __m512i *const w)
{
    __m512i const bswap =
        _mm512_set4_epi32(0x0c0d0e0f, 0x08090a0b, 0x04050607, 0x00010203);
    __m512i r[16];
    #pragma GCC unroll 16
    for (size_t i = 0; i < 16; ++i) {
        r[i] = _mm512_shuffle_epi8(
            _mm512_loadu_si512(blocks[i < lanes ? i : 0].data()), bswap);
    }

    // Transpose the 16x16 matrix of words, r[i][j] -> w[j][i]. After the
    // two unpack stages, the 128-bit chunk c of u[4 * g + m] holds word
    // 4 * c + m of lanes 4 * g to 4 * g + 3.
    __m512i t[16];
    #pragma GCC unroll 8
    for (size_t i = 0; i < 16; i += 2) {
        t[i] = _mm512_unpacklo_epi32(r[i], r[i + 1]);
        t[i + 1] = _mm512_unpackhi_epi32(r[i], r[i + 1]);
    }
    __m512i u[16];
    #pragma GCC unroll 4
    for (size_t i = 0; i < 16; i += 4) {
        u[i] = _mm512_unpacklo_epi64(t[i], t[i + 2]);
        u[i + 1] = _mm512_unpackhi_epi64(t[i], t[i + 2]);
        u[i + 2] = _mm512_unpacklo_epi64(t[i + 1], t[i + 3]);
        u[i + 3] = _mm512_unpackhi_epi64(t[i + 1], t[i + 3]);
    }
    #pragma GCC unroll 4
    for (size_t m = 0; m < 4; ++m) {
        __m512i const v0 = _mm512_shuffle_i32x4(u[m], u[4 + m], 0x44);
        __m512i const v1 = _mm512_shuffle_i32x4(u[m], u[4 + m], 0xee);
        __m512i const v2 = _mm512_shuffle_i32x4(u[8 + m], u[12 + m], 0x44);
        __m512i const v3 = _mm512_shuffle_i32x4(u[8 + m], u[12 + m], 0xee);
        w[m] = _mm512_shuffle_i32x4(v0, v2, 0x88);
        w[4 + m] = _mm512_shuffle_i32x4(v0, v2, 0xdd);
        w[8 + m] = _mm512_shuffle_i32x4(v1, v3, 0x88);
        w[12 + m] = _mm512_shuffle_i32x4(v1, v3, 0xdd);
    }
}

[[gnu::target("avx2,avx512f,avx512bw"), gnu::always_inline]] inline void
x16_store_state(
    State *const out, size_t const lane, size_t const lanes, __m256i const v)
{
    if (lane < lanes) {
        _mm256_storeu_si256(reinterpret_cast<__m256i *>(out[lane].data()), v);
    }
}

// out[i] gets element i of s[0..7], for i < lanes
[[gnu::target("avx2,avx512f,avx512bw"), gnu::always_inline]] inline void
x16_store_states(__m512i const *const s, State *const out, size_t const lanes)
{
    // After the two unpack stages, the 128-bit chunk c of u[m] holds words
    // 0..3 of lane 4 * c + m and that of u[4 + m] its words 4..7.
    __m512i t[8];
    #pragma GCC unroll 4
    for (size_t i = 0; i < 8; i += 2) {
        t[i] = _mm512_unpacklo_epi32(s[i], s[i + 1]);
        t[i + 1] = _mm512_unpackhi_epi32(s[i], s[i + 1]);
    }
    __m512i u[8];
    #pragma GCC unroll 2
    for (size_t i = 0; i < 8; i += 4) {
        u[i] = _mm512_unpacklo_epi64(t[i], t[i + 2]);
        u[i + 1] = _mm512_unpackhi_epi64(t[i], t[i + 2]);
        u[i + 2] = _mm512_unpacklo_epi64(t[i + 1], t[i + 3]);
        u[i + 3] = _mm512_unpackhi_epi64(t[i + 1], t[i + 3]);
    }
    // Pair chunk c of u[m] with chunk c of u[4 + m]: lanes m and 4 + m from
    // chunks 0 and 1, lanes 8 + m and 12 + m from chunks 2 and 3
    __m512i const low = _mm512_set_epi64(11, 10, 3, 2, 9, 8, 1, 0);
    __m512i const high = _mm512_set_epi64(15, 14, 7, 6, 13, 12, 5, 4);
    #pragma GCC unroll 4
    for (size_t m = 0; m < 4; ++m) {
        __m512i const x = _mm512_permutex2var_epi64(u[m], low, u[4 + m]);
        __m512i const y = _mm512_permutex2var_epi64(u[m], high, u[4 + m]);
        x16_store_state(out, m, lanes, _mm512_castsi512_si256(x));
        x16_store_state(out, 4 + m, lanes, _mm512_extracti64x4_epi64(x, 1));
        x16_store_state(out, 8 + m, lanes, _mm512_castsi512_si256(y));
        x16_store_state(out, 12 + m, lanes, _mm512_extracti64x4_epi64(y, 1));
    }
}

[[gnu::target("avx2,avx512f,avx512bw")]] void compress_lanes_x16(
    State const &iv, Block const *const blocks, State *const out,
    size_t const lanes) noexcept
{
    for (size_t base = 0; base < lanes; base += 16) {
        size_t const n = std::min<size_t>(lanes - base, 16);
        __m512i w[16];
        x16_load_words(blocks + base, n, w);

        __m512i s[8];
    #pragma GCC unroll 8
        for (size_t i = 0; i < 8; ++i) {
            s[i] = _mm512_set1_epi32(static_cast<int>(iv[i]));
        }
        __m512i a = s[0];
        __m512i b = s[1];
        __m512i c = s[2];
        __m512i d = s[3];
        __m512i e = s[4];
        __m512i f = s[5];
        __m512i g = s[6];
        __m512i h = s[7];

        for (size_t t = 0; t < 48; t += 16) {
            x16_eight_rounds<true>(a, b, c, d, e, f, g, h, &K[t], w, 0);
            x16_eight_rounds<true>(a, b, c, d, e, f, g, h, &K[t + 8], w, 8);
        }
        x16_eight_rounds<false>(a, b, c, d, e, f, g, h, &K[48], w, 0);
        x16_eight_rounds<false>(a, b, c, d, e, f, g, h, &K[56], w, 8);

        s[0] = x16_add(s[0], a);
        s[1] = x16_add(s[1], b);
        s[2] = x16_add(s[2], c);
        s[3] = x16_add(s[3], d);
        s[4] = x16_add(s[4], e);
        s[5] = x16_add(s[5], f);
        s[6] = x16_add(s[6], g);
        s[7] = x16_add(s[7], h);
        x16_store_states(s, out + base, n);
    }
}

// A pass of the sixteen-lane kernel costs the same for one lane as for
// sixteen, so batches, and remainders of batches, of up to eight lanes go to
// SHA-NI four lanes at a time. Where the sixteen-lane kernel is used at all
// it should take about 35 cycles a block, 560 a pass, against about 53 a
// block for SHA-NI in groups of four: two groups cost less than a pass, and
// three cost more.
void compress_lanes_x16_shani(
    State const &iv, Block const *const blocks, State *const out,
    size_t const lanes) noexcept
{
    constexpr size_t min_x16_lanes = 9;
    size_t base = 0;
    while (lanes - base >= min_x16_lanes) {
        size_t const n = std::min<size_t>(lanes - base, 16);
        compress_lanes_x16(iv, blocks + base, out + base, n);
        base += n;
    }
    if (base < lanes) {
        compress_lanes_shani_avx512<4>(
            iv, blocks + base, out + base, lanes - base);
    }
}

bool cpu_has_avx2() noexcept
{
    __builtin_cpu_init();
    return __builtin_cpu_supports("avx2");
}

bool cpu_has_sha_ni() noexcept
{
    __builtin_cpu_init();
    return __builtin_cpu_supports("sha") && __builtin_cpu_supports("avx2");
}

bool cpu_has_avx512() noexcept
{
    __builtin_cpu_init();
    return __builtin_cpu_supports("avx2") &&
           __builtin_cpu_supports("avx512f") &&
           __builtin_cpu_supports("avx512vl") &&
           __builtin_cpu_supports("avx512bw");
}

// AMD family 19h: Zen 3, which has no AVX-512, and Zen 4, which executes
// 512-bit instructions as two 256-bit halves
bool cpu_splits_avx512() noexcept
{
    __builtin_cpu_init();
    if (!__builtin_cpu_is("amd")) {
        return false;
    }
    unsigned eax = 0;
    unsigned ebx = 0;
    unsigned ecx = 0;
    unsigned edx = 0;
    if (__get_cpuid(1, &eax, &ebx, &ecx, &edx) == 0) {
        return false;
    }
    unsigned const base = (eax >> 8) & 0xf;
    unsigned const family = base == 0xf ? base + ((eax >> 20) & 0xff) : base;
    return family == 0x19;
}

#endif

constexpr Backend portable_backend{
    .name = "portable",
    .compress = compress_portable,
    .compress_lanes = compress_lanes_serial<compress_portable>,
};

#if defined(__x86_64__)
constexpr Backend x8_backend{
    .name = "avx2-x8",
    .compress = compress_portable,
    .compress_lanes = compress_lanes_x8,
};
constexpr Backend shani_backend{
    .name = "sha-ni",
    .compress = compress_shani,
    .compress_lanes = compress_lanes_shani<4>,
};
constexpr Backend shani_avx512_backend{
    .name = "sha-ni-avx512",
    .compress = compress_shani,
    .compress_lanes = compress_lanes_shani_avx512<4>,
};
// The sixteen-lane kernel, with SHA-NI where there is SHA-NI for single
// streams and small batches
constexpr Backend x16_backend{
    .name = "avx512-x16",
    .compress = compress_portable,
    .compress_lanes = compress_lanes_x16,
};
constexpr Backend x16_shani_backend{
    .name = "avx512-x16+sha-ni",
    .compress = compress_shani,
    .compress_lanes = compress_lanes_x16_shani,
};
#endif

// Vectors for self_test(). A backend that computed a wrong hash would put the
// node at odds with the network over SLH-DSA signatures, so the registry
// checks each backend before listing it, and the process stops if one fails.

// A message of at most NBlocks * BLOCK_SIZE - 9 bytes, padded
template <size_t NBlocks>
consteval std::array<uint8_t, NBlocks * BLOCK_SIZE>
pad_message(std::string_view const message)
{
    std::array<uint8_t, NBlocks * BLOCK_SIZE> padded{};
    for (size_t i = 0; i < message.size(); ++i) {
        padded[i] = static_cast<uint8_t>(message[i]);
    }
    padded[message.size()] = 0x80;
    uint64_t const bits = message.size() * 8;
    for (size_t i = 0; i < 8; ++i) {
        padded[padded.size() - 1 - i] = static_cast<uint8_t>(bits >> (8 * i));
    }
    return padded;
}

// FIPS 180-2 Appendix B.1 and B.2: one block, and two blocks in one call
constexpr auto KAT_ONE_BLOCK = pad_message<1>("abc");
constexpr State KAT_ONE_BLOCK_DIGEST{
    0xba7816bf,
    0x8f01cfea,
    0x414140de,
    0x5dae2223,
    0xb00361a3,
    0x96177a9c,
    0xb410ff61,
    0xf20015ad};
constexpr auto KAT_TWO_BLOCKS =
    pad_message<2>("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq");
constexpr State KAT_TWO_BLOCKS_DIGEST{
    0x248d6a61,
    0xd20638b8,
    0xe5c02693,
    0x0c3e6039,
    0xa33ce459,
    0x64ff2167,
    0xf6ecedd4,
    0x19db06c1};

// Two passes of the sixteen-lane kernel and one lane over: every lane count
// up to this reaches each way a backend splits lanes, in groups of four,
// eight or sixteen and below the thresholds where a kernel hands the rest to
// a narrower one
constexpr size_t SELF_TEST_LANES = 2 * 16 + 1;

struct Registry
{
    std::array<Backend const *, 6> backends{};
    size_t count{0};
    Backend const *best{&portable_backend};
};

Registry make_registry() noexcept
{
    Registry r;
    auto const add = [&r](Backend const &backend) {
        sha256::self_test(backend);
        r.backends[r.count++] = &backend;
    };
    add(portable_backend);
#if defined(__x86_64__)
    // Every backend the CPU can run is listed, whichever of them is chosen,
    // so that the tests reach each one on any machine able to run it
    bool const avx2 = cpu_has_avx2();
    bool const sha_ni = cpu_has_sha_ni();
    bool const avx512 = cpu_has_avx512();
    if (avx2) {
        add(x8_backend);
    }
    if (sha_ni) {
        add(shani_backend);
    }
    if (sha_ni && avx512) {
        add(shani_avx512_backend);
    }
    if (avx512) {
        add(x16_backend);
    }
    if (sha_ni && avx512) {
        add(x16_shani_backend);
    }

    // Where 512-bit instructions run as two halves, the sixteen-lane kernel
    // is slower than SHA-NI with AVX-512VL
    if (sha_ni && avx512) {
        r.best =
            cpu_splits_avx512() ? &shani_avx512_backend : &x16_shani_backend;
    }
    else if (sha_ni) {
        r.best = &shani_backend;
    }
    else if (avx512) {
        r.best = &x16_backend;
    }
    else if (avx2) {
        r.best = &x8_backend;
    }
#endif
    return r;
}

Registry const &registry() noexcept
{
    static Registry const r = make_registry();
    return r;
}

// Builds the registry, and so runs the self-tests, as the program starts
// rather than at the first signature verification, so that a backend that
// fails stops the node before it executes a block
[[maybe_unused]] Registry const &startup_registry = registry();

MONAD_ANONYMOUS_NAMESPACE_END

MONAD_NAMESPACE_BEGIN

namespace sha256
{
    Backend const &best_backend() noexcept
    {
        return *registry().best;
    }

    std::span<Backend const *const> supported_backends() noexcept
    {
        auto const &r = registry();
        return {r.backends.data(), r.count};
    }

    void self_test(Backend const &backend) noexcept
    {
        State one_block = INITIAL_STATE;
        backend.compress(one_block, KAT_ONE_BLOCK.data(), 1);
        State two_blocks = INITIAL_STATE;
        backend.compress(two_blocks, KAT_TWO_BLOCKS.data(), 2);
        if (one_block != KAT_ONE_BLOCK_DIGEST ||
            two_blocks != KAT_TWO_BLOCKS_DIGEST) {
            std::fprintf(
                stderr,
                "SHA-256 backend %.*s failed its self-test: compress gave "
                "a wrong known answer\n",
                static_cast<int>(backend.name.size()),
                backend.name.data());
            std::abort();
        }

        // Distinct blocks from a midstate, as SLH-DSA compresses from the
        // PK.seed midstate, checked against the portable function
        State const &iv = KAT_ONE_BLOCK_DIGEST;
        std::array<Block, SELF_TEST_LANES> blocks;
        std::array<State, SELF_TEST_LANES> expected;
        for (size_t i = 0; i < SELF_TEST_LANES; ++i) {
            for (size_t j = 0; j < BLOCK_SIZE; ++j) {
                blocks[i][j] = static_cast<uint8_t>(13 * i + j);
            }
            expected[i] = iv;
            compress_portable(expected[i], blocks[i].data(), 1);
        }

        // Lanes past the count must be left alone
        for (size_t lanes = 0; lanes <= SELF_TEST_LANES; ++lanes) {
            std::array<State, SELF_TEST_LANES> out{};
            backend.compress_lanes(iv, blocks.data(), out.data(), lanes);
            for (size_t i = 0; i < SELF_TEST_LANES; ++i) {
                if (out[i] != (i < lanes ? expected[i] : State{})) {
                    std::fprintf(
                        stderr,
                        "SHA-256 backend %.*s failed its self-test: "
                        "compress_lanes with %zu lanes gave a wrong lane "
                        "%zu\n",
                        static_cast<int>(backend.name.size()),
                        backend.name.data(),
                        lanes,
                        i);
                    std::abort();
                }
            }
        }
    }

    Hasher::Hasher(Backend const &backend) noexcept
        : Hasher{backend, INITIAL_STATE, 0}
    {
    }

    Hasher::Hasher(
        Backend const &backend, State const &state,
        uint32_t const blocks) noexcept
        : backend_{&backend}
        , state_{state}
        , length_{uint64_t{blocks} * BLOCK_SIZE}
        , buffered_{0}
        , buffer_{}
    {
    }

    void Hasher::update(std::span<uint8_t const> data) noexcept
    {
        if (data.empty()) {
            return;
        }
        // Cannot overflow in practice. The bit count finalize_state() derives
        // from length_ wraps first, at 2^61 bytes (also SHA-256's input
        // limit). One hasher takes about 33 years to consume that much at the
        // 2.2 GB/s SHA-NI reaches on a Zen 4 core, and more cores cannot help:
        // each block depends on the chaining value of the block before it.
        length_ += data.size();

        if (buffered_ != 0) {
            size_t const take = std::min(BLOCK_SIZE - buffered_, data.size());
            std::memcpy(buffer_.data() + buffered_, data.data(), take);
            buffered_ += take;
            data = data.subspan(take);
            if (buffered_ < BLOCK_SIZE) {
                return;
            }
            backend_->compress(state_, buffer_.data(), 1);
            buffered_ = 0;
        }

        size_t const nblocks = data.size() / BLOCK_SIZE;
        if (nblocks != 0) {
            backend_->compress(state_, data.data(), nblocks);
            data = data.subspan(nblocks * BLOCK_SIZE);
        }

        if (!data.empty()) {
            std::memcpy(buffer_.data(), data.data(), data.size());
            buffered_ = data.size();
        }
    }

    State Hasher::finalize_state() noexcept
    {
        uint64_t const bit_length = length_ * 8;

        buffer_[buffered_++] = 0x80;
        if (buffered_ > BLOCK_SIZE - 8) {
            std::fill(
                buffer_.begin() + static_cast<ptrdiff_t>(buffered_),
                buffer_.end(),
                uint8_t{0});
            backend_->compress(state_, buffer_.data(), 1);
            buffered_ = 0;
        }
        std::fill(
            buffer_.begin() + static_cast<ptrdiff_t>(buffered_),
            buffer_.end() - 8,
            uint8_t{0});
        store_be64(buffer_.data() + BLOCK_SIZE - 8, bit_length);
        backend_->compress(state_, buffer_.data(), 1);
        return state_;
    }

    std::array<uint8_t, DIGEST_SIZE> Hasher::finalize() noexcept
    {
        State const s = finalize_state();
        std::array<uint8_t, DIGEST_SIZE> out;
        for (size_t i = 0; i < s.size(); ++i) {
            store_be32(out.data() + 4 * i, s[i]);
        }
        return out;
    }
}

MONAD_NAMESPACE_END
