// Copyright (C) 2026 Category Labs, Inc.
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

// u (m x k) times the transpose of v (n x k), both int32 or both uint32, into
// 32-bit outputs (shifts up to 32) or 64-bit outputs (any shift): each output
// is its exact sum of products shifted right by post_shift (floor) and
// wrapped to the output width. Three kernels, chosen by the shape alone (no
// measured cutoffs):
// - k == 1: the outer-product kernel. out[i][j] is the product u[i] * v[j]
//   (exact in 64 bits), shifted and wrapped. Each row of out is u[i]
//   broadcast times v, 16 elements of v at a time (the last 1 to 16 with
//   masked loads and stores). With n == 1 the roles swap: out is m x 1,
//   laid out like a 1 x m row, so it is v[0] broadcast times u.
// - otherwise, with m = 4 * m4 + r and n = 4 * n4 + c (r, c < 4):
//   - the block kernel computes the first 4 * m4 rows by the first 4 * n4
//     columns of out, in 4 x 4 blocks only;
//   - the thin kernel computes the rest: the last c columns of out (all m
//     rows), then the last r rows of the first 4 * n4 columns. For each row
//     of the long side (one row vector: a row of u for the columns, a row of
//     v for the rows) it computes the sums with the 1 to 3 rows of the short
//     side, the thin slice, and stores those 1 to 3 results (adjacent in
//     out, or a row of out apart). With m < 4 or n < 4 (vectors included)
//     the thin kernel computes all of out. A side of 4 or more always gives
//     the block kernel its 4 x 4 blocks, so the thin slice is never 4 wide.
// Arithmetic of the block and thin kernels (the kernels Low, Sums and Exact
// give dot_block its operands and multiply-adds and the results):
// - Low: 32-bit outputs at shift 0. 32-bit wrapping sums of the products'
//   low 32 bits (vpmulld), the same for int32 and uint32. The block kernel
//   takes K in chunks of up to KC elements, adding each later chunk's sums
//   into out.
// - Sums: 32-bit outputs at shifts 1 to 32 and 64-bit outputs at shift 0:
//   64-bit wrapping sums of exact products (vpmuldq for int32, vpmuludq for
//   uint32, on the even elements and on the odd ones shifted into the low
//   halves). The sums take up to 80 bits (uint32: 65535 * (2^32 - 1)^2), but
//   the results are bits shift to shift + 31 (or 0 to 63) of them, all within
//   their low 64 bits, which 64-bit wrapping sums give exactly; shifted
//   logically, which keeps the same bits as an arithmetic shift for these
//   shifts.
// - Exact: 64-bit outputs at shifts 1 and up (sums up to 80 bits): two
//   64-bit sums per output, s = sum of the products mod 2^64 and
//   h = sum of the products' high halves (each shifted right by 32,
//   arithmetically for int32), combined at the end (shift_exact). Two
//   accumulators per output: a 4 x 4 block's 32 would take every register,
//   so the block kernel runs each 4 x 4 block as two 4 x 2 halves.
// Block kernel tiling: panels of rows of v of at most PANEL_BYTES (in L2),
// each read from memory once; within a panel and chunk, the rows of u 4 at a
// time and, for each 4, the panel's rows 4 at a time, so the stores run along
// the rows of out. Inner loop (block and thin kernels): the masked step on
// the first 1 to 16 elements, then the full steps in order with plain loads.
//
// A measured alternative, not adopted (simpler code for now): the thin
// kernel could take the long rows 4 at a time instead of one. Each step would
// load the 4 long rows and the 1 to 3 short rows once and make a 4 x c block
// of sums (with Exact, a 4 x 3 block as 4 x 2 then 4 x 1, for registers);
// each short row's 4 sums would then reduce in one values() call, using all
// four lanes (one long row at a time leaves 1 to 3 of them unused), and go
// to out in one vector store where adjacent. The 1 to 3 long rows left over
// would still go one at a time. Measured on a Ryzen 9 7950X over shapes with
// M and N in {1, 3, 8, 64, 255, 1024, 4096, 65535} and K in {7, 64, 257,
// 1025, 4096, 65535}, its time over this file's, median per configuration:
// - one side 1, the other 4 or more (vectors): 0.70-0.73; 0.83 for 64-bit
//   outputs at shifts 1 and up. Over all output widths and shifts, a tenth
//   of these shapes at 0.56 or less, the lowest 0.43.
// - one side 2 or 3, the other 4 or more: 0.67 for 32-bit outputs at shift
//   0, 0.81-0.82 for 32-bit outputs at shifts 1 and up and for 64-bit
//   outputs at shift 0, 0.93 for 64-bit outputs at shifts 1 and up.
// - both sides 4 or more, or both below 4: unchanged (0.97-1.06; at the
//   measured sizes the 1 to 3 leftover rows or columns are a small share of
//   out; M or N of 5 to 7 was not measured).
// With every tensor under 4 MiB, the safe 8-term gas formula (base, m, n,
// k, mn, mk, nk and mnk terms, never below a measured time) fitted to the
// k >= 2 shapes would charge 16% less for 32-bit outputs at shifts 1 and up,
// 30% less at shift 0, 3% less for 64-bit outputs at shifts 1 and up and
// 22% less at shift 0: one long row at a time costs more per multiply-add
// than the 4 x 4 blocks, and one formula has to cover both. Costs: about 2.2
// times the machine code (61 KB of .text against 27); and rows of up to a
// few hundred elements, read 4 at a time in turn, are too short for the L2
// stream prefetcher to follow, so reading u from memory instead of cache
// takes about twice as long (calls on a cold u; and every call when u is
// larger than the L3: M 65535, K 200, N 1 took 2.1-3.2 ms against this
// file's 1.0-1.2 ms).

#include <category/core/assert.h>
#include <category/execution/monad/graph_eval/config.hpp>
#include <category/execution/monad/graph_eval/matmul/matmul_32.hpp>
#include <category/execution/monad/graph_eval/tensor.hpp>
#include <category/execution/monad/graph_eval/types.hpp>

#include <immintrin.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <type_traits>
#include <utility>

MONAD_GRAPH_EVAL_ANONYMOUS_NAMESPACE_BEGIN

// Elements of K per chunk for Low's block kernel (a multiple of 16)
constexpr size_t KC = 1024;
static_assert(KC >= 16 && KC % 16 == 0);

// The most bytes of v a panel takes (its rows' slices of one chunk)
constexpr size_t PANEL_BYTES = 512 * 1024;

// The rows of v per panel for chunks of kc elements: as many as fit in
// PANEL_BYTES, a multiple of 4, at least 4
[[gnu::always_inline]] inline size_t panel_rows(size_t const kc)
{
    return std::max(size_t{4}, PANEL_BYTES / (4 * kc) & ~size_t{3});
}

// The elements of a row of length len (1 or more) that the masked step
// takes, its first ones: 1 to 16, so that the rest is whole 16-element steps
[[gnu::always_inline]] inline size_t masked_count(size_t const len)
{
    return len - ((len - 1) & ~size_t{15});
}

// The low count (0 to 16) bits set
[[gnu::always_inline]] inline __mmask16 low_mask(size_t const count)
{
    return static_cast<__mmask16>(
        _bzhi_u32(~uint32_t{0}, static_cast<unsigned>(count)));
}

// The 16 elements at p; with Masked, only those selected by mask (the rest
// are 0)
template <bool Masked>
[[gnu::always_inline]] inline __m512i
load(__mmask16 const mask, uint8_t const *const p)
{
    if constexpr (Masked) {
        return _mm512_maskz_loadu_epi32(mask, p);
    }
    else {
        return _mm512_loadu_si512(p);
    }
}

// Lane r of the result is the sum (mod 2^32) of the 16 lanes of a_r
[[gnu::always_inline]] inline __m128i reduce4_epi32(
    __m512i const a0, __m512i const a1, __m512i const a2, __m512i const a3)
{
    // In each 128-bit block: partial sums of a0, a1, a0, a1
    __m512i const t01 = _mm512_add_epi32(
        _mm512_unpacklo_epi32(a0, a1), _mm512_unpackhi_epi32(a0, a1));
    // In each 128-bit block: partial sums of a2, a3, a2, a3
    __m512i const t23 = _mm512_add_epi32(
        _mm512_unpacklo_epi32(a2, a3), _mm512_unpackhi_epi32(a2, a3));
    // In each 128-bit block: that block's sums of a0, a1, a2, a3
    __m512i const t = _mm512_add_epi32(
        _mm512_unpacklo_epi64(t01, t23), _mm512_unpackhi_epi64(t01, t23));
    // Add the four 128-bit blocks
    __m256i const h = _mm256_add_epi32(
        _mm512_castsi512_si256(t), _mm512_extracti64x4_epi64(t, 1));
    return _mm_add_epi32(
        _mm256_castsi256_si128(h), _mm256_extracti128_si256(h, 1));
}

// Lane r of the result is the sum (mod 2^64) of the 8 lanes of a_r
[[gnu::always_inline]] inline __m256i reduce4_epi64(
    __m512i const a0, __m512i const a1, __m512i const a2, __m512i const a3)
{
    // In each 128-bit block: partial sums of a0, a1 (and of a2, a3)
    __m512i const t01 = _mm512_add_epi64(
        _mm512_unpacklo_epi64(a0, a1), _mm512_unpackhi_epi64(a0, a1));
    __m512i const t23 = _mm512_add_epi64(
        _mm512_unpacklo_epi64(a2, a3), _mm512_unpackhi_epi64(a2, a3));
    // Add the two 256-bit halves: (a0, a1) and (a2, a3) in two 128-bit blocks
    __m256i const s01 = _mm256_add_epi64(
        _mm512_castsi512_si256(t01), _mm512_extracti64x4_epi64(t01, 1));
    __m256i const s23 = _mm256_add_epi64(
        _mm512_castsi512_si256(t23), _mm512_extracti64x4_epi64(t23, 1));
    // Add the 128-bit blocks: a0, a1, a2, a3
    return _mm256_add_epi64(
        _mm256_permute2x128_si256(s01, s23, 0x20),
        _mm256_permute2x128_si256(s01, s23, 0x31));
}

enum class Signedness
{
    Signed,
    Unsigned
};

// The 8 exact 64-bit products of the low 32 bits of the 64-bit lanes of a
// and b
template <Signedness S>
[[gnu::always_inline]] inline __m512i mul(__m512i const a, __m512i const b)
{
    if constexpr (S == Signedness::Signed) {
        return _mm512_mul_epi32(a, b);
    }
    else {
        return _mm512_mul_epu32(a, b);
    }
}

// Each 64-bit lane of x shifted right by 32 (arithmetically for int32,
// logically for uint32): the high halves of the products
template <Signedness S>
[[gnu::always_inline]] inline __m512i high(__m512i const x)
{
    if constexpr (S == Signedness::Signed) {
        return _mm512_srai_epi64(x, 32);
    }
    else {
        return _mm512_srli_epi64(x, 32);
    }
}

// The results of the exact sums given as s and h (see Exact at the top),
// shifted right by shift (floor) and wrapped to 64 bits. The sum is
// hi * 2^64 + s, with hi = (h >> 32) plus the carry out of
// (h mod 2^32) * 2^32 + l (l, the sum of the products' low halves, is
// s - (h << 32) mod 2^64 and below 2^64), which is s < (h << 32) as unsigned
// values. Shift counts above 63 give all sign bits or 0, the right result
// for any shift up to 255.
template <Signedness S>
[[gnu::always_inline]] inline __m256i
shift_exact(__m256i const s, __m256i const h, uint8_t const shift)
{
    __m256i const h_low = _mm256_slli_epi64(h, 32);
    __m256i hi = S == Signedness::Signed ? _mm256_srai_epi64(h, 32)
                                         : _mm256_srli_epi64(h, 32);
    // Add the carry: hi - (-1) in the lanes where s < h << 32
    hi = _mm256_mask_sub_epi64(
        hi, _mm256_cmplt_epu64_mask(s, h_low), hi, _mm256_set1_epi64x(-1));
    if (shift < 64) {
        // shift >= 1 here (shift 0 uses Sums), so 64 - shift is below 64
        return _mm256_or_si256(
            _mm256_srl_epi64(s, _mm_cvtsi32_si128(shift)),
            _mm256_sll_epi64(hi, _mm_cvtsi32_si128(64 - shift)));
    }
    __m128i const count = _mm_cvtsi32_si128(shift - 64);
    return S == Signedness::Signed ? _mm256_sra_epi64(hi, count)
                                   : _mm256_srl_epi64(hi, count);
}

// The kernels (arithmetic): operand turns 16 loaded elements into an
// Operand, mac adds the products of two operands' elements into an Acc,
// values turns four Accs into four results (lane r: a_r's), and out_width
// is the bytes per output. chunked: the block kernel may take K in chunks
// (adding later chunks' results into out). exact: Exact's two-accumulator
// arithmetic (4 x 2 halves in the block kernel).

// 32-bit outputs at shift 0: 32-bit wrapping sums of the products' low 32
// bits
struct Low
{
    static constexpr bool chunked = true;
    static constexpr bool exact = false;

    using Operand = __m512i;

    struct Acc
    {
        __m512i s;
    };

    [[gnu::always_inline]] static Operand operand(__m512i const x)
    {
        return x;
    }

    [[gnu::always_inline]] static Acc zero()
    {
        return {_mm512_setzero_si512()};
    }

    [[gnu::always_inline]] static void
    mac(Acc &a, Operand const x, Operand const y)
    {
        a.s = _mm512_add_epi32(a.s, _mm512_mullo_epi32(x, y));
    }

    [[gnu::always_inline]] static __m128i
    values(Acc const a0, Acc const a1, Acc const a2, Acc const a3)
    {
        return reduce4_epi32(a0.s, a1.s, a2.s, a3.s);
    }

    [[gnu::always_inline]] static size_t out_width()
    {
        return 4;
    }
};

// The even elements in the low halves of the 64-bit lanes (as loaded), and
// the odd ones (shifted there)
struct EvenOdd
{
    __m512i even;
    __m512i odd;
};

[[gnu::always_inline]] inline EvenOdd even_odd(__m512i const x)
{
    return {x, _mm512_srli_epi64(x, 32)};
}

// 32-bit outputs at shifts 1 to 32 (wide false) and 64-bit outputs at shift
// 0 (wide true): 64-bit wrapping sums of exact products
template <Signedness S>
struct Sums
{
    static constexpr bool chunked = false;
    static constexpr bool exact = false;

    using Operand = EvenOdd;

    struct Acc
    {
        __m512i s;
    };

    uint8_t shift;
    bool wide;

    [[gnu::always_inline]] static Operand operand(__m512i const x)
    {
        return even_odd(x);
    }

    [[gnu::always_inline]] static Acc zero()
    {
        return {_mm512_setzero_si512()};
    }

    [[gnu::always_inline]] static void
    mac(Acc &a, Operand const x, Operand const y)
    {
        a.s = _mm512_add_epi64(
            a.s,
            _mm512_add_epi64(mul<S>(x.even, y.even), mul<S>(x.odd, y.odd)));
    }

    // 64-bit lanes: the sums shifted right (the low 32 bits are the 32-bit
    // results)
    [[gnu::always_inline]] __m256i
    values(Acc const a0, Acc const a1, Acc const a2, Acc const a3) const
    {
        return _mm256_srl_epi64(
            reduce4_epi64(a0.s, a1.s, a2.s, a3.s), _mm_cvtsi32_si128(shift));
    }

    [[gnu::always_inline]] size_t out_width() const
    {
        return wide ? 8 : 4;
    }
};

// 64-bit outputs at shifts 1 to 255: exact sums as s and h
template <Signedness S>
struct Exact
{
    static constexpr bool chunked = false;
    static constexpr bool exact = true;

    using Operand = EvenOdd;

    struct Acc
    {
        __m512i s;
        __m512i h;
    };

    uint8_t shift;

    [[gnu::always_inline]] static Operand operand(__m512i const x)
    {
        return even_odd(x);
    }

    [[gnu::always_inline]] static Acc zero()
    {
        return {_mm512_setzero_si512(), _mm512_setzero_si512()};
    }

    [[gnu::always_inline]] static void
    mac(Acc &a, Operand const x, Operand const y)
    {
        __m512i const pe = mul<S>(x.even, y.even);
        __m512i const po = mul<S>(x.odd, y.odd);
        a.s = _mm512_add_epi64(a.s, _mm512_add_epi64(pe, po));
        a.h = _mm512_add_epi64(a.h, _mm512_add_epi64(high<S>(pe), high<S>(po)));
    }

    [[gnu::always_inline]] __m256i
    values(Acc const a0, Acc const a1, Acc const a2, Acc const a3) const
    {
        return shift_exact<S>(
            reduce4_epi64(a0.s, a1.s, a2.s, a3.s),
            reduce4_epi64(a0.h, a1.h, a2.h, a3.h),
            shift);
    }

    [[gnu::always_inline]] static size_t out_width()
    {
        return 8;
    }
};

// Stores the 4 32-bit results x at p, adding them to the values there if
// accumulate
[[gnu::always_inline]] inline void
store4(__m128i x, size_t, uint8_t *const p, bool const accumulate)
{
    auto *const q = reinterpret_cast<__m128i_u *>(p);
    if (accumulate) {
        x = _mm_add_epi32(x, _mm_loadu_si128(q));
    }
    _mm_storeu_si128(q, x);
}

// Stores the 4 results x (64-bit lanes) at p: all 64 bits (width 8) or the
// low 32 (width 4). Only Low accumulates.
[[gnu::always_inline]] inline void
store4(__m256i const x, size_t const width, uint8_t *const p, bool)
{
    if (width == 8) {
        _mm256_storeu_si256(reinterpret_cast<__m256i_u *>(p), x);
    }
    else {
        _mm_storeu_si128(
            reinterpret_cast<__m128i_u *>(p), _mm256_cvtepi64_epi32(x));
    }
}

// Stores the first C of the 4 32-bit results x, stride bytes apart from p
template <size_t C>
[[gnu::always_inline]] inline void
store_strided(__m128i const x, size_t, uint8_t *const p, size_t const stride)
{
    uint32_t values[4];
    _mm_storeu_si128(reinterpret_cast<__m128i_u *>(values), x);
#pragma GCC unroll 4
    for (size_t c = 0; c < C; c++) {
        std::memcpy(p + c * stride, &values[c], 4);
    }
}

// Stores the first C of the 4 results x (64-bit lanes; the low width bytes
// of each), stride bytes apart from p
template <size_t C>
[[gnu::always_inline]] inline void store_strided(
    __m256i const x, size_t const width, uint8_t *const p, size_t const stride)
{
    uint64_t values[4];
    _mm256_storeu_si256(reinterpret_cast<__m256i_u *>(values), x);
#pragma GCC unroll 4
    for (size_t c = 0; c < C; c++) {
        std::memcpy(p + c * stride, &values[c], width);
    }
}

// The R x C block of sums of the R rows at xs with the C rows at ys over len
// elements (rows row bytes apart), with Kernel's arithmetic: acc[r][c]
// holds the sum of row r of xs with row c of ys
template <class Kernel, size_t R, size_t C>
[[gnu::always_inline]] inline void dot_block(
    uint8_t const *const xs, uint8_t const *const ys, size_t const row,
    size_t const len, typename Kernel::Acc (&acc)[R][C])
{
    // Every loop over the accumulators is unrolled: GCC keeps a loop's
    // accumulators in memory
#pragma GCC unroll 4
    for (size_t r = 0; r < R; r++) {
#pragma GCC unroll 4
        for (size_t c = 0; c < C; c++) {
            acc[r][c] = Kernel::zero();
        }
    }
    size_t const first = masked_count(len);
    __mmask16 const mask = low_mask(first);
    // A full step (masked is std::false_type) loads 16 elements of each row
    // with plain loads; the masked step (std::true_type) loads the first
    // `first` elements with masked loads
    auto const step =
        [&] [[gnu::always_inline]] (size_t const i, auto const masked) {
            constexpr bool tail = decltype(masked)::value;
            // Each row of xs is loaded once and used with each row of ys
            typename Kernel::Operand xb[R];
#pragma GCC unroll 4
            for (size_t r = 0; r < R; r++) {
                xb[r] = Kernel::operand(load<tail>(mask, xs + r * row + 4 * i));
            }
#pragma GCC unroll 4
            for (size_t c = 0; c < C; c++) {
                typename Kernel::Operand const yb =
                    Kernel::operand(load<tail>(mask, ys + c * row + 4 * i));
#pragma GCC unroll 4
                for (size_t r = 0; r < R; r++) {
                    Kernel::mac(acc[r][c], xb[r], yb);
                }
            }
        };
    // The masked step on the first elements, then the full steps in order
    step(size_t{0}, std::true_type{});
    for (size_t i = first; i < len; i += 16) {
        step(i, std::false_type{});
    }
}

// One 4 x 4 block of out at p (rows n elements apart): the 4 rows of u at xs
// with the 4 rows of v at ys, len elements each (rows row bytes apart);
// added to out if accumulate (Low's later chunks)
template <class Kernel>
[[gnu::always_inline]] inline void block4x4(
    Kernel const &kernel, uint8_t const *const xs, uint8_t const *const ys,
    size_t const row, size_t const len, uint8_t *const p, size_t const n,
    bool const accumulate)
{
    size_t const width = kernel.out_width();
    if constexpr (Kernel::exact) {
        // Two 4 x 2 halves; each reduce4 gives rows r and r + 1 of a half
#pragma GCC unroll 2
        for (size_t half = 0; half < 2; half++) {
            typename Kernel::Acc acc[4][2];
            dot_block<Kernel, 4, 2>(xs, ys + 2 * half * row, row, len, acc);
#pragma GCC unroll 2
            for (size_t r = 0; r < 4; r += 2) {
                __m256i const x = kernel.values(
                    acc[r][0], acc[r][1], acc[r + 1][0], acc[r + 1][1]);
                uint8_t *const q = p + width * (r * n + 2 * half);
                _mm_storeu_si128(
                    reinterpret_cast<__m128i_u *>(q),
                    _mm256_castsi256_si128(x));
                _mm_storeu_si128(
                    reinterpret_cast<__m128i_u *>(q + width * n),
                    _mm256_extracti128_si256(x, 1));
            }
        }
    }
    else {
        typename Kernel::Acc acc[4][4];
        dot_block<Kernel, 4, 4>(xs, ys, row, len, acc);
#pragma GCC unroll 4
        for (size_t r = 0; r < 4; r++) {
            store4(
                kernel.values(acc[r][0], acc[r][1], acc[r][2], acc[r][3]),
                width,
                p + width * r * n,
                accumulate);
        }
    }
}

// The block kernel: rows 0 to mb - 1 by columns 0 to nb - 1 of out (both
// multiples of 4) in 4 x 4 blocks. For each panel of rows of v, for each
// chunk of K (one chunk of all of K unless Kernel::chunked), the rows of u
// 4 at a time against the panel's rows 4 at a time.
template <class Kernel>
void blocks(
    Kernel const kernel, uint8_t const *const x, uint8_t const *const y,
    uint8_t *const o, size_t const mb, size_t const nb, size_t const k,
    size_t const n)
{
    size_t const row = 4 * k;
    size_t const width = kernel.out_width();
    size_t const kc = Kernel::chunked ? std::min(k, KC) : k;
    size_t const nc = panel_rows(kc);
    for (size_t j0 = 0; j0 < nb; j0 += nc) {
        size_t const j1 = std::min(nb, j0 + nc);
        for (size_t k0 = 0; k0 < k; k0 += kc) {
            size_t const len = std::min(kc, k - k0);
            bool const accumulate = k0 != 0;
            for (size_t i = 0; i < mb; i += 4) {
                for (size_t j = j0; j < j1; j += 4) {
                    block4x4(
                        kernel,
                        x + i * row + 4 * k0,
                        y + j * row + 4 * k0,
                        row,
                        len,
                        o + width * (i * n + j),
                        n,
                        accumulate);
                }
            }
        }
    }
}

// The thin kernel: for each of the count long rows at xs (rows row bytes
// apart), its sums with the C (1 to 3) short rows at ys over all k
// elements; the result of long row l and short row c goes to
// out + l * lstride + c * cstride
template <size_t C, class Kernel>
void thin(
    Kernel const kernel, uint8_t const *const xs, size_t const count,
    uint8_t const *const ys, size_t const row, size_t const k,
    uint8_t *const out, size_t const lstride, size_t const cstride)
{
    static_assert(C >= 1 && C <= 3);
    size_t const width = kernel.out_width();
    for (size_t l = 0; l < count; l++) {
        typename Kernel::Acc acc[1][C];
        dot_block<Kernel, 1, C>(xs + l * row, ys, row, k, acc);
        typename Kernel::Acc const zero = Kernel::zero();
        store_strided<C>(
            kernel.values(
                acc[0][0],
                C > 1 ? acc[0][C > 1 ? 1 : 0] : zero,
                C > 2 ? acc[0][C > 2 ? 2 : 0] : zero,
                zero),
            width,
            out + l * lstride,
            cstride);
    }
}

// thin for a short side of c (1 to 3) rows
template <class Kernel>
void thin_slice(
    Kernel const kernel, size_t const c, uint8_t const *const xs,
    size_t const count, uint8_t const *const ys, size_t const row,
    size_t const k, uint8_t *const out, size_t const lstride,
    size_t const cstride)
{
    switch (c) {
    case 1:
        thin<1>(kernel, xs, count, ys, row, k, out, lstride, cstride);
        break;
    case 2:
        thin<2>(kernel, xs, count, ys, row, k, out, lstride, cstride);
        break;
    case 3:
        thin<3>(kernel, xs, count, ys, row, k, out, lstride, cstride);
        break;
    default:
        MONAD_ASSERT(false);
    }
}

// k > 1: the block kernel on the 4 x 4 blocks, the thin kernel on the rest
// (see the top)
template <class Kernel>
void matmul_split(
    Tensor const &u, Tensor const &v, Tensor &out, Kernel const kernel)
{
    size_t const m = u.type().shape().dimensions()[0];
    size_t const k = u.type().shape().dimensions()[1];
    size_t const n = v.type().shape().dimensions()[0];
    uint8_t const *const x = u.data();
    uint8_t const *const y = v.data();
    uint8_t *const o = out.data();
    size_t const row = 4 * k;
    size_t const width = kernel.out_width();
    size_t const mb = m & ~size_t{3};
    size_t const nb = n & ~size_t{3};
    if (mb != 0 && nb != 0) {
        blocks(kernel, x, y, o, mb, nb, k, n);
    }
    if (nb != n) {
        // The last n - nb columns of out, every row: each row of u against
        // the last n - nb rows of v; results adjacent, rows of out apart
        thin_slice(
            kernel,
            n - nb,
            x,
            m,
            y + nb * row,
            row,
            k,
            o + width * nb,
            width * n,
            width);
    }
    if (mb != m && nb != 0) {
        // The last m - mb rows of out, columns 0 to nb - 1: each of the first
        // nb rows of v against the last m - mb rows of u; results a row of
        // out apart, adjacent from one row of v to the next
        thin_slice(
            kernel,
            m - mb,
            y,
            nb,
            x + mb * row,
            row,
            k,
            o + width * mb * n,
            width,
            width * n);
    }
}

// The outer-product kernel's arithmetic: Low (32-bit outputs at shift 0:
// vpmulld), Narrow (32-bit outputs at shifts 1 to 32) and Wide (64-bit
// outputs, every shift): exact 64-bit products, shifted (logically for
// Narrow, whose shifts keep bits within the low 64; arithmetically for
// signed Wide)
enum class OuterKind
{
    Low,
    Narrow,
    Wide
};

// k == 1: out[i][j] = a[i] * b[j] for the m elements at a and the n at b,
// shifted and wrapped; each row of out is a[i] broadcast times b, 16
// elements at a time
template <OuterKind O, Signedness S>
void outer(
    uint8_t const *a, size_t m, uint8_t const *b, size_t n, uint8_t *const o,
    uint8_t const shift)
{
    constexpr size_t width = O == OuterKind::Wide ? 8 : 4;
    if (n == 1) {
        // out is m x 1, laid out like a 1 x m row: b[0] times a
        std::swap(a, b);
        std::swap(m, n);
    }
    __m128i const count = _mm_cvtsi32_si128(shift);
    for (size_t i = 0; i < m; i++) {
        uint32_t ai;
        std::memcpy(&ai, a + 4 * i, 4);
        // a[i] in every 32-bit lane: vpmulld takes all 32 bits, vpmuldq and
        // vpmuludq the low halves of the 64-bit lanes
        __m512i const xi = _mm512_set1_epi32(static_cast<int>(ai));
        uint8_t *const orow = o + width * i * n;
        for (size_t j = 0; j < n; j += 16) {
            __mmask16 const mask = low_mask(std::min(n - j, size_t{16}));
            __m512i const yj = _mm512_maskz_loadu_epi32(mask, b + 4 * j);
            if constexpr (O == OuterKind::Low) {
                _mm512_mask_storeu_epi32(
                    orow + 4 * j, mask, _mm512_mullo_epi32(xi, yj));
            }
            else {
                // The 16 elements in 64-bit lanes, 8 at a time (the multiply
                // reads only the low halves, so zero extension serves both
                // signednesses)
                __m512i plo = mul<S>(
                    xi, _mm512_cvtepu32_epi64(_mm512_castsi512_si256(yj)));
                __m512i phi = mul<S>(
                    xi,
                    _mm512_cvtepu32_epi64(_mm512_extracti64x4_epi64(yj, 1)));
                if constexpr (O == OuterKind::Narrow) {
                    plo = _mm512_srl_epi64(plo, count);
                    phi = _mm512_srl_epi64(phi, count);
                    __m512i const r = _mm512_inserti64x4(
                        _mm512_castsi256_si512(_mm512_cvtepi64_epi32(plo)),
                        _mm512_cvtepi64_epi32(phi),
                        1);
                    _mm512_mask_storeu_epi32(orow + 4 * j, mask, r);
                }
                else {
                    // Counts above 63 give all sign bits (sra) or 0 (srl)
                    if constexpr (S == Signedness::Signed) {
                        plo = _mm512_sra_epi64(plo, count);
                        phi = _mm512_sra_epi64(phi, count);
                    }
                    else {
                        plo = _mm512_srl_epi64(plo, count);
                        phi = _mm512_srl_epi64(phi, count);
                    }
                    _mm512_mask_storeu_epi64(
                        orow + 8 * j, static_cast<__mmask8>(mask), plo);
                    _mm512_mask_storeu_epi64(
                        orow + 8 * (j + 8),
                        static_cast<__mmask8>(mask >> 8),
                        phi);
                }
            }
        }
    }
}

template <Signedness S>
void outer_for(
    Tensor const &u, Tensor const &v, Tensor &out, bool const wide,
    uint8_t const shift)
{
    size_t const m = u.type().shape().dimensions()[0];
    size_t const n = v.type().shape().dimensions()[0];
    if (wide) {
        outer<OuterKind::Wide, S>(u.data(), m, v.data(), n, out.data(), shift);
    }
    else if (shift == 0) {
        outer<OuterKind::Low, S>(u.data(), m, v.data(), n, out.data(), shift);
    }
    else {
        outer<OuterKind::Narrow, S>(
            u.data(), m, v.data(), n, out.data(), shift);
    }
}

template <Signedness S>
void matmul_for(
    Tensor const &u, Tensor const &v, Tensor &out, bool const wide,
    uint8_t const shift)
{
    if (wide && shift != 0) {
        matmul_split(u, v, out, Exact<S>{shift});
    }
    else {
        matmul_split(u, v, out, Sums<S>{shift, wide});
    }
}

MONAD_GRAPH_EVAL_ANONYMOUS_NAMESPACE_END

MONAD_GRAPH_EVAL_NAMESPACE_BEGIN

void matmul_32(
    Tensor const &u, Tensor const &v, Tensor &out, uint8_t const post_shift)
{
    Dtype const in_dtype = u.type().dtype();
    MONAD_DEBUG_ASSERT(
        dtype_size(in_dtype) == 4 && v.type().dtype() == in_dtype);
    Dtype const out_dtype = out.type().dtype();
    auto const out_width = dtype_size(out_dtype);
    MONAD_DEBUG_ASSERT(dtype_signed(out_dtype) == dtype_signed(in_dtype));
    MONAD_DEBUG_ASSERT(out_width == 4 || out_width == 8);

    MONAD_DEBUG_ASSERT(
        u.type().shape().rank() == 2 && v.type().shape().rank() == 2 &&
        out.type().shape().rank() == 2);
    MONAD_DEBUG_ASSERT(
        v.type().shape().dimensions()[1] == u.type().shape().dimensions()[1]);
    MONAD_DEBUG_ASSERT(
        out.type().shape().dimensions()[0] ==
            u.type().shape().dimensions()[0] &&
        out.type().shape().dimensions()[1] == v.type().shape().dimensions()[0]);

    MONAD_DEBUG_ASSERT(out_width == 8 || post_shift <= 32);
    bool const wide = out_width == 8;
    bool const is_signed = dtype_signed(in_dtype);
    if (u.type().shape().dimensions()[1] == 1) {
        if (is_signed) {
            outer_for<Signedness::Signed>(u, v, out, wide, post_shift);
        }
        else {
            outer_for<Signedness::Unsigned>(u, v, out, wide, post_shift);
        }
    }
    else if (!wide && post_shift == 0) {
        // The low 32 bits of the sums, the same for int32 and uint32
        matmul_split(u, v, out, Low{});
    }
    else if (is_signed) {
        matmul_for<Signedness::Signed>(u, v, out, wide, post_shift);
    }
    else {
        matmul_for<Signedness::Unsigned>(u, v, out, wide, post_shift);
    }
}

MONAD_GRAPH_EVAL_NAMESPACE_END
