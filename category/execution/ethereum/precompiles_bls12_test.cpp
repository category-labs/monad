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
#include <category/core/bytes.hpp>
#include <category/execution/ethereum/precompiles_bls12.hpp>

#include <blst.h>

#include <gtest/gtest.h>

#include <array>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <cstring>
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

namespace
{
    // n, the order of the BLS12-381 prime-order subgroups (EIP-2537 calls it
    // q, and blst calls it r).
    constexpr auto group_order =
        0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001_bytes32;

    // 2n, which is at least 2^255.
    constexpr auto twice_group_order =
        0xe7db4ea6533afa906673b0101343b00aa77b4805fffcb7fdfffffffe00000002_bytes32;

    // 2^256 - 1 and its reduction mod n.
    constexpr auto max_scalar =
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff_bytes32;
    constexpr auto max_scalar_mod_order =
        0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000001fffffffd_bytes32;

    // Returns a + b as a big-endian integer; the sum must be below 2^256.
    bytes32_t add_small(bytes32_t a, uint64_t const b)
    {
        uint64_t carry = b;
        for (size_t i = 32; i > 0 && carry != 0; --i) {
            carry += a.bytes[i - 1];
            a.bytes[i - 1] = static_cast<uint8_t>(carry);
            carry >>= 8;
        }
        return a;
    }

    bytes32_t read_scalar_be(bytes32_t const &in)
    {
        auto const scalar = bls12::read_scalar(in.bytes);
        bytes32_t out;
        blst_bendian_from_scalar(out.bytes, &scalar);
        return out;
    }

    template <typename Group>
    typename Group::AffinePoint const *generator()
    {
        if constexpr (std::same_as<Group, bls12::G1>) {
            return blst_p1_affine_generator();
        }
        else {
            return blst_p2_affine_generator();
        }
    }

    template <typename Group>
    std::array<uint8_t, Group::encoded_size> encoded_generator()
    {
        std::array<uint8_t, Group::encoded_size> out{};
        Group::write(*generator<Group>(), out.data());
        return out;
    }

    // Builds an MSM input pairing the points G, 2G, 3G, ... with the given
    // scalars, where G is the group's generator.
    template <typename Group>
    byte_string make_msm_input(std::vector<bytes32_t> const &scalars)
    {
        byte_string input;
        typename Group::Point point;
        Group::from_affine(&point, generator<Group>());
        for (auto const &scalar : scalars) {
            typename Group::AffinePoint affine;
            Group::to_affine(&affine, &point);
            std::array<uint8_t, Group::encoded_size> encoded{};
            Group::write(affine, encoded.data());
            input.append(encoded.data(), encoded.size());
            input.append(scalar.bytes, sizeof(scalar.bytes));
            Group::add(&point, &point, generator<Group>());
        }
        return input;
    }

    template <typename Group>
    std::array<uint8_t, Group::encoded_size> run_msm(byte_string const &input)
    {
        std::array<uint8_t, Group::encoded_size> out{};
        auto const result = bls12::msm<Group>(input, out);
        EXPECT_EQ(result.size, Group::encoded_size);
        return out;
    }

    template <typename Group>
    class BLS12Msm : public ::testing::Test
    {
    };

    using BLS12Groups = ::testing::Types<bls12::G1, bls12::G2>;
} // namespace

TEST(BLS12ReadScalar, ReducesModGroupOrder)
{
    auto order_minus_one = group_order;
    order_minus_one.bytes[31] -= 1; // n ends in 0x01, so no borrow

    EXPECT_EQ(read_scalar_be(bytes32_t{}), bytes32_t{});
    EXPECT_EQ(read_scalar_be(order_minus_one), order_minus_one);
    EXPECT_EQ(read_scalar_be(group_order), bytes32_t{});
    EXPECT_EQ(read_scalar_be(add_small(group_order, 1)), bytes32_t{1});
    EXPECT_EQ(read_scalar_be(add_small(twice_group_order, 7)), bytes32_t{7});
    EXPECT_EQ(read_scalar_be(max_scalar), max_scalar_mod_order);
}

TYPED_TEST_SUITE(BLS12Msm, BLS12Groups);

TYPED_TEST(BLS12Msm, ScalarMultipleOfGroupOrder)
{
    using Group = TypeParam;

    // n * G is the point at infinity, encoded as all zeros, and (n + 1) * G
    // is G.
    std::array<uint8_t, Group::encoded_size> const infinity{};
    EXPECT_EQ(run_msm<Group>(make_msm_input<Group>({group_order})), infinity);
    EXPECT_EQ(
        run_msm<Group>(make_msm_input<Group>({add_small(group_order, 1)})),
        encoded_generator<Group>());
}

TYPED_TEST(BLS12Msm, UnreducedScalarsMatchReducedScalars)
{
    using Group = TypeParam;

    // k = 1 takes the single-point multiplication path, k = 2 blst's small-k
    // MSM, and k = 128 blst's Pippenger MSM, which it switches to above 64 G1
    // or 32 G2 points. Every unreduced scalar is at least 2^255.
    for (size_t const k : {size_t{1}, size_t{2}, size_t{128}}) {
        std::vector<bytes32_t> unreduced{max_scalar};
        std::vector<bytes32_t> reduced{max_scalar_mod_order};
        for (size_t i = 1; i < k; ++i) {
            unreduced.push_back(add_small(twice_group_order, i));
            reduced.emplace_back(uint64_t{i});
        }
        EXPECT_EQ(
            run_msm<Group>(make_msm_input<Group>(unreduced)),
            run_msm<Group>(make_msm_input<Group>(reduced)))
            << "k = " << k;
    }
}
