// Copyright (C) 2025 Category Labs, Inc.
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

#include "fixture.hpp"

#include <category/core/address.hpp>
#include <category/core/bytes.hpp>
#include <category/core/int.hpp>
#include <category/core/runtime/uint256.hpp>
#include <category/vm/runtime/transmute.hpp>
#include <category/vm/runtime/transmute/intrinsics.hpp>

#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <cstring>

using namespace monad;
using namespace monad::vm::runtime;
using namespace monad::vm::test;

namespace
{
    bytes32_t get_test_bytes32()
    {
        bytes32_t b;
        for (uint8_t i = 0; i < 32; ++i) {
            b.bytes[31 - i] = i + 1;
        }
        return b;
    }

    Address get_test_address()
    {
        Address b;
        for (uint8_t i = 0; i < 20; ++i) {
            b.bytes[19 - i] = i + 1;
        }
        return b;
    }

    uint256_t get_test_uint256()
    {
        uint256_t u;
        uint8_t *b = as_bytes(u);
        for (uint8_t i = 0; i < 32; ++i) {
            b[i] = i + 1;
        }
        return u;
    }
};

TEST_F(RuntimeTest, TransmuteBytes32)
{
    bytes32_t const b = get_test_bytes32();
    uint256_t const u = get_test_uint256();
    ASSERT_EQ(store_be_as<bytes32_t>(u), b);
    ASSERT_EQ(u, load_be<uint256_t>(b));
}

TEST_F(RuntimeTest, TransmuteAddress)
{
    Address const a = get_test_address();
    uint256_t u = get_test_uint256();
    ASSERT_EQ(address_from_uint256(u), a);
    uint8_t *b = as_bytes(u);
    for (auto i = 20; i < 32; ++i) {
        b[i] = 0;
    }
    ASSERT_EQ(u, uint256_from_address(a));
}

TEST_F(RuntimeTest, LoadBounded)
{
    uint8_t src_buffer[32];
    for (uint8_t i = 0; i < 32; ++i) {
        src_buffer[i] = i + 1;
    }
    for (int64_t n = -5; n <= 37; ++n) {
        uint256_t expected_le;
        if (n > 0) {
            std::memcpy(
                as_bytes(expected_le),
                src_buffer,
                static_cast<size_t>(std::min(n, int64_t{32})));
        }

        auto x = monad_vm_runtime_load_bounded_le(
            src_buffer, std::min(n, int64_t{32}));
        uint256_t le1{x};
        ASSERT_EQ(le1, expected_le);

        uint256_t le2 = uint256_load_bounded_le(src_buffer, n);
        ASSERT_EQ(le2, expected_le);

        uint256_t be = uint256_load_bounded_be(src_buffer, n);
        ASSERT_EQ(be, bswap(expected_le));
    }
}

TEST_F(RuntimeTest, LoadBoundedRawPreservesRegisters)
{
    using enum TestRegisters::Gpr;

    uint8_t src_buffer[32];
    for (uint8_t i = 0; i < 32; ++i) {
        src_buffer[i] = i + 1;
    }

    TestRegisters in{};
    for (size_t i = 0; i < in.gpr.size(); ++i) {
        in.gpr[i] = 0x0101010101010101 * (0x10 + i);
    }
    for (size_t i = 0; i < in.ymm.size(); ++i) {
        for (size_t k = 0; k < 4; ++k) {
            in.ymm[i][k] = 0x0101010101010101 * (0x80 + 4 * i + k);
        }
    }
    in.gpr[rdi] = reinterpret_cast<uint64_t>(&src_buffer[0]);

    for (int64_t n = -5; n <= 32; ++n) {
        in.gpr[rsi] = static_cast<uint64_t>(n);
        TestRegisters out{};
        tests_call_with_registers(
            reinterpret_cast<void (*)()>(monad_vm_runtime_load_bounded_le_raw),
            &in,
            &out);

        uint256_t expected{};
        if (n > 0) {
            std::memcpy(as_bytes(expected), src_buffer, static_cast<size_t>(n));
        }
        EXPECT_EQ(out.ymm[15], expected) << n;
        for (auto const r :
             {rax, rbx, rbp, r8, r9, r10, r11, r12, r13, r14, r15}) {
            EXPECT_EQ(out.gpr[r], in.gpr[r]) << n << " " << r;
        }
        for (size_t i = 0; i < 14; ++i) {
            EXPECT_EQ(out.ymm[i], in.ymm[i]) << n << " " << i;
        }
    }
}
