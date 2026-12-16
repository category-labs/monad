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

#include <category/vm/compiler/ir/x86/verifier.hpp>

#include <gtest/gtest.h>

#include <array>
#include <cstdint>

using namespace monad::vm::compiler::native;

TEST(Verifier, accepts_decodable_code)
{
    // nop; mov rax, rbx; ret
    std::array<uint8_t, 5> const code{0x90, 0x48, 0x89, 0xd8, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 1, .evm_offset = 0}}};
    verify_native_code({.code = code, .blocks = blocks, .blocks_end = 5});
}

TEST(VerifierDeathTest, rejects_undecodable_bytes)
{
    // nop; push es (invalid in 64-bit mode); ret
    std::array<uint8_t, 3> const code{0x90, 0x06, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 3}),
        "native offset 0x1, EVM block 0x0: undecodable bytes");
}

TEST(VerifierDeathTest, rejects_truncated_instruction)
{
    // nop; mov with REX.W and no ModRM byte
    std::array<uint8_t, 3> const code{0x90, 0x48, 0x8b};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 3}),
        "native offset 0x1, EVM block 0x0: undecodable bytes");
}

TEST(VerifierDeathTest, reports_containing_block)
{
    // nop; nop; nop; push es
    std::array<uint8_t, 4> const code{0x90, 0x90, 0x90, 0x06};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 2, .evm_offset = 0x2a}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 4}),
        "native offset 0x3, EVM block 0x2a: undecodable bytes");
}

TEST(VerifierDeathTest, reports_last_block_at_shared_offset)
{
    // nop; push es
    std::array<uint8_t, 2> const code{0x90, 0x06};
    std::array<VerifierBlock, 3> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 1, .evm_offset = 0x5},
         {.native_offset = 1, .evm_offset = 0x7}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 2}),
        "native offset 0x1, EVM block 0x7: undecodable bytes");
}

TEST(VerifierDeathTest, reports_before_first_block)
{
    // push es; nop
    std::array<uint8_t, 2> const code{0x06, 0x90};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 1, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 2}),
        "native offset 0x0, before the first block: undecodable bytes");
}

TEST(VerifierDeathTest, reports_code_after_last_block)
{
    // nop; nop; push es
    std::array<uint8_t, 3> const code{0x90, 0x90, 0x06};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 2}),
        "native offset 0x2, after the last block: undecodable bytes");
}

TEST(VerifierDeathTest, report_shows_disassembly_window)
{
    // nop; mov rax, rbx; push es
    std::array<uint8_t, 5> const code{0x90, 0x48, 0x89, 0xd8, 0x06};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 5}),
        "  0x00000001  48 89 d8 +mov rax, rbx");
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 5}),
        "> 0x00000004  06 +\\(undecodable\\)");
}

TEST(VerifierDeathTest, report_window_keeps_last_eight_instructions)
{
    // ten nops; push es
    std::array<uint8_t, 11> const code{
        0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x06};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 11}),
        "11 bytes of code\n  0x00000002  90 ");
}
