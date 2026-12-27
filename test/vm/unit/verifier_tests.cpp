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
#include <bit>
#include <cstdint>
#include <span>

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

TEST(Verifier, accepts_recorded_direct_call)
{
    // call rel32 with a REX prefix, as asmjit emits it; ret
    std::array<uint8_t, 7> const code{0x40, 0xe8, 0x00, 0x10, 0x00, 0x00, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierCall, 1> const calls{
        {{.native_offset = 0,
          .target = std::bit_cast<uint64_t>(code.data()) + 6 + 0x1000}}};
    verify_native_code(
        {.code = code, .blocks = blocks, .blocks_end = 7, .calls = calls});
}

TEST(Verifier, accepts_recorded_address_table_call)
{
    // call [rip+2], the table's first slot; ret; int3
    struct
    {
        std::array<uint8_t, 8> code;
        std::array<uint64_t, 1> table;
    } const memory{
        .code = {0xff, 0x15, 0x02, 0x00, 0x00, 0x00, 0xc3, 0xcc},
        .table = {0x123456789abc}};

    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierCall, 1> const calls{
        {{.native_offset = 0, .target = 0x123456789abc}}};
    verify_native_code(
        {.code = std::span{memory.code}.first(7),
         .blocks = blocks,
         .blocks_end = 7,
         .calls = calls,
         .address_table = memory.table});
}

TEST(Verifier, accepts_two_recorded_calls)
{
    // call rel32; call rel32 to a different target; ret
    std::array<uint8_t, 11> const code{
        0xe8, 0x00, 0x10, 0x00, 0x00, 0xe8, 0x00, 0x20, 0x00, 0x00, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierCall, 2> const calls{
        {{.native_offset = 0,
          .target = std::bit_cast<uint64_t>(code.data()) + 5 + 0x1000},
         {.native_offset = 5,
          .target = std::bit_cast<uint64_t>(code.data()) + 10 + 0x2000}}};
    verify_native_code(
        {.code = code, .blocks = blocks, .blocks_end = 11, .calls = calls});
}

TEST(VerifierDeathTest, rejects_unrecorded_call)
{
    // nop; call rel32; ret
    std::array<uint8_t, 8> const code{
        0x90, 0x40, 0xe8, 0x00, 0x10, 0x00, 0x00, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 8}),
        "native offset 0x1, EVM block 0x0: call the emitter did not record");
}

TEST(VerifierDeathTest, rejects_wrong_direct_target)
{
    // call rel32; ret
    std::array<uint8_t, 7> const code{0x40, 0xe8, 0x00, 0x10, 0x00, 0x00, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierCall, 1> const calls{
        {{.native_offset = 0,
          .target = std::bit_cast<uint64_t>(code.data()) + 6 + 0x1001}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code, .blocks = blocks, .blocks_end = 7, .calls = calls}),
        "native offset 0x0, EVM block 0x0: call target 0x[0-9a-f]+, emitter "
        "recorded 0x[0-9a-f]+");
}

TEST(VerifierDeathTest, rejects_wrong_address_table_target)
{
    // call [rip+2], the table's first slot; ret; int3
    struct
    {
        std::array<uint8_t, 8> code;
        std::array<uint64_t, 1> table;
    } const memory{
        .code = {0xff, 0x15, 0x02, 0x00, 0x00, 0x00, 0xc3, 0xcc},
        .table = {0x123456789abc}};

    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierCall, 1> const calls{
        {{.native_offset = 0, .target = 0x123456789abd}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = std::span{memory.code}.first(7),
             .blocks = blocks,
             .blocks_end = 7,
             .calls = calls,
             .address_table = memory.table}),
        "native offset 0x0, EVM block 0x0: call target 0x123456789abc, "
        "emitter recorded 0x123456789abd");
}

TEST(VerifierDeathTest, rejects_call_outside_address_table)
{
    // call [rip+0], through the ret; ret; int3
    struct
    {
        std::array<uint8_t, 8> code;
        std::array<uint64_t, 1> table;
    } const memory{
        .code = {0xff, 0x15, 0x00, 0x00, 0x00, 0x00, 0xc3, 0xcc},
        .table = {0x123456789abc}};

    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierCall, 1> const calls{
        {{.native_offset = 0, .target = 0x123456789abc}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = std::span{memory.code}.first(7),
             .blocks = blocks,
             .blocks_end = 7,
             .calls = calls,
             .address_table = memory.table}),
        "native offset 0x0, EVM block 0x0: call through 0x[0-9a-f]+, outside "
        "the address table");
}

TEST(VerifierDeathTest, rejects_call_past_address_table)
{
    // call [rip+10], the slot just past the table; ret; int3
    struct
    {
        std::array<uint8_t, 8> code;
        std::array<uint64_t, 2> table;
    } const memory{
        .code = {0xff, 0x15, 0x0a, 0x00, 0x00, 0x00, 0xc3, 0xcc},
        .table = {0x123456789abc, 0x123456789abd}};

    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierCall, 1> const calls{
        {{.native_offset = 0, .target = 0x123456789abd}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = std::span{memory.code}.first(7),
             .blocks = blocks,
             .blocks_end = 7,
             .calls = calls,
             .address_table = std::span{memory.table}.first(1)}),
        "native offset 0x0, EVM block 0x0: call through 0x[0-9a-f]+, outside "
        "the address table");
}

TEST(VerifierDeathTest, rejects_address_table_call_without_table)
{
    // call [rip+2], the table's first slot; ret; int3
    struct
    {
        std::array<uint8_t, 8> code;
        std::array<uint64_t, 1> table;
    } const memory{
        .code = {0xff, 0x15, 0x02, 0x00, 0x00, 0x00, 0xc3, 0xcc},
        .table = {0x123456789abc}};

    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierCall, 1> const calls{
        {{.native_offset = 0, .target = 0x123456789abc}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = std::span{memory.code}.first(7),
             .blocks = blocks,
             .blocks_end = 7,
             .calls = calls}),
        "native offset 0x0, EVM block 0x0: call through 0x[0-9a-f]+, outside "
        "the address table");
}

TEST(VerifierDeathTest, rejects_misaligned_address_table_slot)
{
    // call [rip+3], one byte into the table; ret; int3
    struct
    {
        std::array<uint8_t, 8> code;
        std::array<uint64_t, 2> table;
    } const memory{
        .code = {0xff, 0x15, 0x03, 0x00, 0x00, 0x00, 0xc3, 0xcc},
        .table = {0x123456789abc, 0}};

    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierCall, 1> const calls{
        {{.native_offset = 0, .target = 0x123456789abc}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = std::span{memory.code}.first(7),
             .blocks = blocks,
             .blocks_end = 7,
             .calls = calls,
             .address_table = memory.table}),
        "native offset 0x0, EVM block 0x0: call through 0x[0-9a-f]+, outside "
        "the address table");
}

TEST(VerifierDeathTest, rejects_register_call)
{
    // call rax; ret
    std::array<uint8_t, 3> const code{0xff, 0xd0, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierCall, 1> const calls{
        {{.native_offset = 0, .target = 0x123456789abc}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code, .blocks = blocks, .blocks_end = 3, .calls = calls}),
        "native offset 0x0, EVM block 0x0: call is neither `call rel32` nor "
        "through the address table");
}

TEST(VerifierDeathTest, rejects_segment_override_call)
{
    // call fs:[rip+1], the table's first slot offset by the fs base; ret
    struct
    {
        std::array<uint8_t, 8> code;
        std::array<uint64_t, 1> table;
    } const memory{
        .code = {0x64, 0xff, 0x15, 0x01, 0x00, 0x00, 0x00, 0xc3},
        .table = {0x123456789abc}};

    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierCall, 1> const calls{
        {{.native_offset = 0, .target = 0x123456789abc}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = memory.code,
             .blocks = blocks,
             .blocks_end = 8,
             .calls = calls,
             .address_table = memory.table}),
        "native offset 0x0, EVM block 0x0: call is neither `call rel32` nor "
        "through the address table");
}

TEST(VerifierDeathTest, rejects_operand_size_prefix_call)
{
    // call with a 66 prefix: rel32 on Intel, rel16 on AMD; ret
    std::array<uint8_t, 7> const code{0x66, 0xe8, 0x00, 0x10, 0x00, 0x00, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierCall, 1> const calls{
        {{.native_offset = 0,
          .target = std::bit_cast<uint64_t>(code.data()) + 6 + 0x1000}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code, .blocks = blocks, .blocks_end = 7, .calls = calls}),
        "native offset 0x0, EVM block 0x0: call is neither `call rel32` nor "
        "through the address table");
}

TEST(VerifierDeathTest, rejects_record_without_call)
{
    // nop; ret
    std::array<uint8_t, 2> const code{0x90, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierCall, 1> const calls{
        {{.native_offset = 0, .target = 0x123456789abc}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code, .blocks = blocks, .blocks_end = 2, .calls = calls}),
        "native offset 0x0, EVM block 0x0: emitter recorded a call here");
}

TEST(VerifierDeathTest, rejects_record_inside_instruction)
{
    // mov rax, rbx; ret
    std::array<uint8_t, 4> const code{0x48, 0x89, 0xd8, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierCall, 1> const calls{
        {{.native_offset = 1, .target = 0x123456789abc}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code, .blocks = blocks, .blocks_end = 4, .calls = calls}),
        "native offset 0x0, EVM block 0x0: emitter recorded a call at 0x1, "
        "inside this instruction");
}

TEST(VerifierDeathTest, rejects_record_past_end_of_code)
{
    // nop; ret
    std::array<uint8_t, 2> const code{0x90, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierCall, 1> const calls{
        {{.native_offset = 2, .target = 0x123456789abc}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code, .blocks = blocks, .blocks_end = 2, .calls = calls}),
        "emitter recorded a call at 0x2, past the end of the code");
}
