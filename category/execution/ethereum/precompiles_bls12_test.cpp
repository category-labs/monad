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
#include <category/execution/ethereum/precompiles_bls12.hpp>

#include <blst.h>

#include <gtest/gtest.h>

#include <array>
#include <cstdint>
#include <cstring>
#include <optional>
#include <vector>

using namespace monad;

namespace
{
    // Build a 64-byte input buffer from 16 zero-padding bytes + 48 field bytes.
    std::array<uint8_t, 64> make_fp_input(uint8_t const (&fp)[48])
    {
        std::array<uint8_t, 64> buf{};
        std::memcpy(buf.data() + 16, fp, 48);
        return buf;
    }

    constexpr auto pairing_pair_size =
        bls12::G1::encoded_size + bls12::G2::encoded_size;

    // k * G1, optionally negated
    blst_p1_affine g1_mul(uint64_t const k, bool const negate = false)
    {
        uint64_t const limbs[4] = {k, 0, 0, 0};
        blst_scalar scalar;
        blst_scalar_from_uint64(&scalar, limbs);

        blst_p1 point;
        blst_p1_mult(&point, blst_p1_generator(), scalar.b, 64);
        blst_p1_cneg(&point, negate);

        blst_p1_affine result;
        blst_p1_to_affine(&result, &point);
        return result;
    }

    // k * G2
    blst_p2_affine g2_mul(uint64_t const k)
    {
        uint64_t const limbs[4] = {k, 0, 0, 0};
        blst_scalar scalar;
        blst_scalar_from_uint64(&scalar, limbs);

        blst_p2 point;
        blst_p2_mult(&point, blst_p2_generator(), scalar.b, 64);

        blst_p2_affine result;
        blst_p2_to_affine(&result, &point);
        return result;
    }

    void append_pair(
        std::vector<uint8_t> &input, blst_p1_affine const &p,
        blst_p2_affine const &q)
    {
        auto const offset = input.size();
        input.resize(offset + pairing_pair_size);
        bls12::write_g1(p, input.data() + offset);
        bls12::write_g2(q, input.data() + offset + bls12::G1::encoded_size);
    }

    // nullopt if the precompile fails, otherwise the pairing check result
    std::optional<bool> run_pairing_check(std::vector<uint8_t> const &input)
    {
        std::array<uint8_t, 32> out{};
        auto const result = bls12::pairing_check(
            byte_string_view{input.data(), input.size()}, out);
        if (result.data == nullptr) {
            return std::nullopt;
        }
        EXPECT_EQ(result.size, 32);
        for (size_t i = 0; i < 31; ++i) {
            EXPECT_EQ(out[i], 0);
        }
        EXPECT_LE(out[31], 1);
        return out[31] == 1;
    }

    // Pairs (i * G1, (i + 1) * G2) for i = 1..n_pairs - 1, closed by
    // (-(sum + delta) * G1, G2) where sum = sum of i * (i + 1). The product
    // of pairings is one iff delta == 0.
    std::vector<uint8_t>
    make_cancelling_pairs(uint64_t const n_pairs, uint64_t const delta)
    {
        std::vector<uint8_t> input;
        uint64_t sum = 0;
        for (uint64_t i = 1; i < n_pairs; ++i) {
            append_pair(input, g1_mul(i), g2_mul(i + 1));
            sum += i * (i + 1);
        }
        append_pair(input, g1_mul(sum + delta, true), g2_mul(1));
        return input;
    }
} // namespace

TEST(BLS12ReadFp, AcceptsZero)
{
    // Zero is a valid field element (< p).
    std::array<uint8_t, 64> const input{};
    EXPECT_TRUE(bls12::read_fp(input.data()).has_value());
}

TEST(BLS12ReadFp, AcceptsModulusMinusOne)
{
    // p - 1 is the largest valid field element.
    // p ends in ...aaab, so p-1 ends in ...aaaa.
    auto fp = bls12::BASE_FIELD_MODULUS;
    // Decrement the last byte (no borrow since last byte is 0xab > 0).
    fp.bytes[47] -= 1;
    auto const input = make_fp_input(fp.bytes);
    EXPECT_TRUE(bls12::read_fp(input.data()).has_value());
}

TEST(BLS12ReadFp, RejectsModulus)
{
    // p itself is not a valid field element.
    auto const input = make_fp_input(bls12::BASE_FIELD_MODULUS.bytes);
    EXPECT_FALSE(bls12::read_fp(input.data()).has_value());
}

TEST(BLS12ReadFp, RejectsModulusPlusOne)
{
    // p + 1 is also invalid.
    auto fp = bls12::BASE_FIELD_MODULUS;
    fp.bytes[47] += 1; // no carry; last byte is 0xab, +1 = 0xac
    auto const input = make_fp_input(fp.bytes);
    EXPECT_FALSE(bls12::read_fp(input.data()).has_value());
}

TEST(BLS12ReadFp, RejectsNonZeroPaddingBytes)
{
    // The 16 leading bytes must be zero; a non-zero byte there means the value
    // is >= 2^384, which is > p, so it must be rejected.
    std::array<uint8_t, 64> input{};
    input[0] = 0x01; // set first padding byte non-zero
    EXPECT_FALSE(bls12::read_fp(input.data()).has_value());
}

TEST(BLS12PairingCheck, ManyPairsSpanningMillerLoopBatches)
{
    // blst_miller_loop_n works through its inputs in batches of 16 pairs; with
    // 33 distinct pairs the product only cancels across batch boundaries, so
    // a dropped, repeated or mispaired entry makes the check fail.
    EXPECT_EQ(run_pairing_check(make_cancelling_pairs(33, 0)), true);
    EXPECT_EQ(run_pairing_check(make_cancelling_pairs(33, 1)), false);
}

TEST(BLS12PairingCheck, FewPairs)
{
    EXPECT_EQ(run_pairing_check(make_cancelling_pairs(2, 0)), true);
    EXPECT_EQ(run_pairing_check(make_cancelling_pairs(2, 1)), false);
    EXPECT_EQ(run_pairing_check(make_cancelling_pairs(16, 0)), true);
    EXPECT_EQ(run_pairing_check(make_cancelling_pairs(17, 0)), true);
    EXPECT_EQ(run_pairing_check(make_cancelling_pairs(17, 1)), false);
}

TEST(BLS12PairingCheck, SinglePair)
{
    std::vector<uint8_t> input;
    append_pair(input, g1_mul(1), g2_mul(1));
    EXPECT_EQ(run_pairing_check(input), false);
}

TEST(BLS12PairingCheck, AllPairsAtInfinity)
{
    // The all-zero encoding is the point at infinity; every pair is skipped
    // and the empty product is one.
    std::vector<uint8_t> const input(3 * pairing_pair_size, 0);
    EXPECT_EQ(run_pairing_check(input), true);
}

TEST(BLS12PairingCheck, InfinityPairsAreSkipped)
{
    // blst's all-zero affine point is infinity, which write_g1/write_g2
    // encode as all zeros. Surround the cancelling pairs with (0, Q) and
    // (P, 0) pairs; neither may affect the result.
    blst_p1_affine const g1_infinity{};
    blst_p2_affine const g2_infinity{};

    std::vector<uint8_t> input;
    append_pair(input, g1_infinity, g2_mul(7));
    auto const pairs = make_cancelling_pairs(5, 0);
    input.insert(input.end(), pairs.begin(), pairs.end());
    append_pair(input, g1_mul(9), g2_infinity);

    EXPECT_EQ(run_pairing_check(input), true);
}

TEST(BLS12PairingCheck, RejectsMalformedLength)
{
    EXPECT_EQ(run_pairing_check({}), std::nullopt);
    std::vector<uint8_t> const input(pairing_pair_size + 1, 0);
    EXPECT_EQ(run_pairing_check(input), std::nullopt);
}
