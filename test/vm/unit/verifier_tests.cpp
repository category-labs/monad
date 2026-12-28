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

#include <category/vm/compiler/ir/basic_blocks.hpp>
#include <category/vm/compiler/ir/x86.hpp>
#include <category/vm/compiler/ir/x86/types.hpp>
#include <category/vm/compiler/ir/x86/verifier.hpp>
#include <category/vm/evm/opcodes.hpp>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/utils/debug.hpp>

#include <asmjit/core/jit_runtime.h>

#include <gtest/gtest.h>

#include <array>
#include <bit>
#include <cstdint>
#include <limits>
#include <memory>
#include <span>
#include <utility>

using namespace monad;
using namespace monad::vm::compiler;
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

TEST(Verifier, accepts_branches_to_jump_dest)
{
    // jmp to block 1; ret; block 1: nop, jnz back to its start; ret
    std::array<uint8_t, 7> const code{0xeb, 0x01, 0xc3, 0x90, 0x75, 0xfd, 0xc3};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 3, .evm_offset = 1, .is_jump_dest = true}}};
    verify_native_code({.code = code, .blocks = blocks, .blocks_end = 7});
}

TEST(Verifier, accepts_branch_to_jump_dest_sharing_offset)
{
    // ret; ret; jmp back to the second ret, where an empty block and a
    // JUMPDEST block start
    std::array<uint8_t, 4> const code{0xc3, 0xc3, 0xeb, 0xfd};
    std::array<VerifierBlock, 4> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 1, .evm_offset = 1},
         {.native_offset = 1, .evm_offset = 2, .is_jump_dest = true},
         {.native_offset = 2, .evm_offset = 3}}};
    verify_native_code({.code = code, .blocks = blocks, .blocks_end = 4});
}

TEST(Verifier, accepts_branch_to_next_block)
{
    // jz to block 1, which follows; nop; block 1: ret
    std::array<uint8_t, 4> const code{0x74, 0x01, 0x90, 0xc3};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 3, .evm_offset = 1}}};
    verify_native_code({.code = code, .blocks = blocks, .blocks_end = 4});
}

TEST(Verifier, accepts_forward_branch_in_block)
{
    // jz over the nop; nop; ret
    std::array<uint8_t, 4> const code{0x74, 0x01, 0x90, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    verify_native_code({.code = code, .blocks = blocks, .blocks_end = 4});
}

TEST(Verifier, accepts_branches_to_exits)
{
    // jz to the error label; jmp to the epilogue; ret; ret
    std::array<uint8_t, 6> const code{0x74, 0x02, 0xeb, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    verify_native_code(
        {.code = code,
         .blocks = blocks,
         .blocks_end = 4,
         .error_label = 4,
         .epilogue = 5});
}

TEST(Verifier, accepts_handler_round_trip)
{
    // jl to the handler; nop; ret; handler: nop, jmp back to the first nop
    std::array<uint8_t, 7> const code{0x7c, 0x02, 0x90, 0xc3, 0x90, 0xeb, 0xfb};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 4, .jump = 5, .resume = 2}}};
    verify_native_code(
        {.code = code,
         .blocks = blocks,
         .blocks_end = 4,
         .handlers = handlers});
}

TEST(Verifier, accepts_near_branches)
{
    // jmp rel32 over the nop; nop; jz rel32 to the ret; ret
    std::array<uint8_t, 13> const code{
        0xe9,
        0x01,
        0x00,
        0x00,
        0x00,
        0x90,
        0x0f,
        0x84,
        0x00,
        0x00,
        0x00,
        0x00,
        0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    verify_native_code({.code = code, .blocks = blocks, .blocks_end = 13});
}

TEST(Verifier, accepts_last_block_falling_into_epilogue)
{
    // mov rax, rbx, falling into the epilogue; ret
    std::array<uint8_t, 4> const code{0x48, 0x89, 0xd8, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    verify_native_code(
        {.code = code, .blocks = blocks, .blocks_end = 3, .epilogue = 3});
}

TEST(Verifier, accepts_padding_before_error_block)
{
    // ret; nop; error block: ret
    std::array<uint8_t, 3> const code{0xc3, 0x90, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    verify_native_code(
        {.code = code, .blocks = blocks, .blocks_end = 1, .error_label = 2});
}

TEST(VerifierDeathTest, rejects_branch_into_another_block)
{
    // jmp into the middle of block 1; ret; block 1: nop; ret
    std::array<uint8_t, 5> const code{0xeb, 0x02, 0xc3, 0x90, 0xc3};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 3, .evm_offset = 1, .is_jump_dest = true}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 5}),
        "native offset 0x0, EVM block 0x0: branch to 0x4 \\(EVM block 0x1\\) "
        "is not an allowed target");
}

TEST(VerifierDeathTest, rejects_branch_into_block_before_jump_dest)
{
    // jmp into the middle of block 1; ret; block 1: nop; ret; block 2: ret
    std::array<uint8_t, 6> const code{0xeb, 0x02, 0xc3, 0x90, 0xc3, 0xc3};
    std::array<VerifierBlock, 3> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 3, .evm_offset = 1},
         {.native_offset = 5, .evm_offset = 2, .is_jump_dest = true}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 6}),
        "native offset 0x0, EVM block 0x0: branch to 0x4 \\(EVM block 0x1\\) "
        "is not an allowed target");
}

TEST(VerifierDeathTest, rejects_branch_to_block_that_does_not_follow)
{
    // jmp to block 2, which doesn't follow block 0; ret; ret; ret
    std::array<uint8_t, 5> const code{0xeb, 0x02, 0xc3, 0xc3, 0xc3};
    std::array<VerifierBlock, 3> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 3, .evm_offset = 1},
         {.native_offset = 4, .evm_offset = 2}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 5}),
        "native offset 0x0, EVM block 0x0: branch to 0x4 \\(EVM block 0x2\\) "
        "is not an allowed target");
}

TEST(VerifierDeathTest, rejects_backward_branch_in_block)
{
    // nop; nop; jnz back to the second nop; ret
    std::array<uint8_t, 5> const code{0x90, 0x90, 0x75, 0xfd, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 5}),
        "native offset 0x2, EVM block 0x0: branch to 0x1 \\(EVM block 0x0\\) "
        "is not an allowed target");
}

TEST(VerifierDeathTest, rejects_branch_to_itself)
{
    // nop; jmp to itself
    std::array<uint8_t, 3> const code{0x90, 0xeb, 0xfe};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 3}),
        "native offset 0x1, EVM block 0x0: branch to 0x1 \\(EVM block 0x0\\) "
        "is not an allowed target");
}

TEST(VerifierDeathTest, rejects_branch_from_before_first_block)
{
    // jz into the first block; nop; block 0: nop; ret
    std::array<uint8_t, 5> const code{0x74, 0x01, 0x90, 0x90, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 2, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 5}),
        "native offset 0x0, before the first block: branch to 0x3 \\(EVM "
        "block 0x0\\) is not an allowed target");
}

TEST(VerifierDeathTest, rejects_branch_inside_instruction)
{
    // jz into the middle of the mov; mov rax, rbx; ret
    std::array<uint8_t, 6> const code{0x74, 0x01, 0x48, 0x89, 0xd8, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 6}),
        "native offset 0x0, EVM block 0x0: branch to 0x3, inside an "
        "instruction");
}

TEST(VerifierDeathTest, rejects_block_start_inside_instruction)
{
    // mov rax, rbx; ret
    std::array<uint8_t, 4> const code{0x48, 0x89, 0xd8, 0xc3};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 1, .evm_offset = 1}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 4}),
        "native offset 0x1, EVM block 0x1: block start recorded inside an "
        "instruction");
}

TEST(VerifierDeathTest, rejects_block_end_inside_instruction)
{
    // mov rax, rbx; ret
    std::array<uint8_t, 4> const code{0x48, 0x89, 0xd8, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 1}),
        "native offset 0x1, after the last block: end of the last block "
        "recorded inside an instruction");
}

TEST(VerifierDeathTest, rejects_branch_into_tail)
{
    // jmp into the tail; ret; nop; ret
    std::array<uint8_t, 5> const code{0xeb, 0x01, 0xc3, 0x90, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code, .blocks = blocks, .blocks_end = 3, .epilogue = 4}),
        "native offset 0x0, EVM block 0x0: branch to 0x3 \\(after the last "
        "block\\) is not an allowed target");
}

TEST(VerifierDeathTest, rejects_branch_to_jump_dest_at_end_of_blocks)
{
    // jmp to the empty block at the end of the blocks; ret; ret
    std::array<uint8_t, 4> const code{0xeb, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 3, .evm_offset = 1, .is_jump_dest = true}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 3}),
        "native offset 0x0, EVM block 0x0: branch to 0x3 \\(after the last "
        "block\\) is not an allowed target");
}

TEST(VerifierDeathTest, rejects_forward_branch_in_tail)
{
    // ret; jmp forward inside the tail; ret
    std::array<uint8_t, 4> const code{0xc3, 0xeb, 0x00, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 1}),
        "native offset 0x1, after the last block: branch to 0x3 \\(after the "
        "last block\\) is not an allowed target");
}

TEST(VerifierDeathTest, rejects_branch_outside_code)
{
    // jmp to the end of the code; ret
    std::array<uint8_t, 3> const code{0xeb, 0x01, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 3}),
        "native offset 0x0, EVM block 0x0: branch to 0x[0-9a-f]+, outside the "
        "code");
}

TEST(VerifierDeathTest, rejects_operand_size_prefix_branch)
{
    // jnz rel8 with a 66 prefix, which AMD truncates to a 16-bit target; ret
    std::array<uint8_t, 4> const code{0x66, 0x75, 0x00, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 4}),
        "native offset 0x0, EVM block 0x0: branch is not `jmp` or `jcc` with "
        "a rel8 or rel32 target");
}

TEST(VerifierDeathTest, rejects_loop)
{
    // loop; ret
    std::array<uint8_t, 3> const code{0xe2, 0x00, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 3}),
        "native offset 0x0, EVM block 0x0: branch is not `jmp` or `jcc` with "
        "a rel8 or rel32 target");
}

TEST(VerifierDeathTest, rejects_handler_from_another_block)
{
    // jl to the handler; block 1: nop; ret; handler: nop, jmp back to block 1
    std::array<uint8_t, 7> const code{0x7c, 0x02, 0x90, 0xc3, 0x90, 0xeb, 0xfb};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 2, .evm_offset = 1}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 4, .jump = 5, .resume = 2}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 4,
             .handlers = handlers}),
        "native offset 0x0, EVM block 0x0: branch to 0x4 \\(after the last "
        "block\\) is not an allowed target");
}

TEST(VerifierDeathTest, rejects_handler_resuming_before_branch)
{
    // nop; jl to the handler; ret; handler: nop, jmp back to the first nop
    std::array<uint8_t, 7> const code{0x90, 0x7c, 0x01, 0xc3, 0x90, 0xeb, 0xf9};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 4, .jump = 5, .resume = 0}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 4,
             .handlers = handlers}),
        "native offset 0x1, EVM block 0x0: branch to 0x4 \\(after the last "
        "block\\) is not an allowed target");
}

TEST(VerifierDeathTest, rejects_handler_resuming_at_branch)
{
    // jl to the handler; nop; ret; handler: nop, jmp back to the jl
    std::array<uint8_t, 7> const code{0x7c, 0x02, 0x90, 0xc3, 0x90, 0xeb, 0xf9};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 4, .jump = 5, .resume = 0}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 4,
             .handlers = handlers}),
        "native offset 0x0, EVM block 0x0: branch to 0x4 \\(after the last "
        "block\\) is not an allowed target");
}

TEST(VerifierDeathTest, rejects_branch_into_tail_before_handler)
{
    // jl into the tail just before the handler; nop; ret; nop; handler: nop,
    // jmp back to the first nop
    std::array<uint8_t, 8> const code{
        0x7c, 0x02, 0x90, 0xc3, 0x90, 0x90, 0xeb, 0xfa};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 5, .jump = 6, .resume = 2}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 4,
             .handlers = handlers}),
        "native offset 0x0, EVM block 0x0: branch to 0x4 \\(after the last "
        "block\\) is not an allowed target");
}

TEST(VerifierDeathTest, rejects_handler_jump_that_is_jcc)
{
    // jl to the handler; nop; ret; handler: nop, jnz back to the first nop; ret
    std::array<uint8_t, 8> const code{
        0x7c, 0x02, 0x90, 0xc3, 0x90, 0x75, 0xfb, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 4, .jump = 5, .resume = 2}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 4,
             .handlers = handlers}),
        "native offset 0x5, after the last block: recorded handler jump is "
        "not `jmp` to 0x2");
}

TEST(VerifierDeathTest, rejects_handler_jump_to_wrong_place)
{
    // jl to the handler; nop; ret; handler: nop, jmp back to the ret
    std::array<uint8_t, 7> const code{0x7c, 0x02, 0x90, 0xc3, 0x90, 0xeb, 0xfc};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 4, .jump = 5, .resume = 2}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 4,
             .handlers = handlers}),
        "native offset 0x5, after the last block: recorded handler jump is "
        "not `jmp` to 0x2");
}

TEST(VerifierDeathTest, rejects_handler_jump_on_other_instruction)
{
    // jl to the handler; nop; ret; handler: nop, nop, jmp back to the first nop
    std::array<uint8_t, 8> const code{
        0x7c, 0x02, 0x90, 0xc3, 0x90, 0x90, 0xeb, 0xfa};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 4, .jump = 5, .resume = 2}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 4,
             .handlers = handlers}),
        "native offset 0x5, after the last block: recorded handler jump is "
        "not `jmp` to 0x2");
}

TEST(VerifierDeathTest, rejects_handler_jump_that_is_indirect)
{
    // jl to the handler; nop; ret; handler: nop, jmp rax
    std::array<uint8_t, 7> const code{0x7c, 0x02, 0x90, 0xc3, 0x90, 0xff, 0xe0};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 4, .jump = 5, .resume = 2}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 4,
             .handlers = handlers}),
        "native offset 0x5, after the last block: recorded handler jump is "
        "not `jmp` to 0x2");
}

TEST(VerifierDeathTest, rejects_handler_jump_inside_instruction)
{
    // jl to the handler; nop; ret; handler: jmp back to the nop
    std::array<uint8_t, 6> const code{0x7c, 0x02, 0x90, 0xc3, 0xeb, 0xfc};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 4, .jump = 5, .resume = 2}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 4,
             .handlers = handlers}),
        "native offset 0x4, after the last block: emitter recorded a handler "
        "jump at 0x5, inside this instruction");
}

TEST(VerifierDeathTest, rejects_handler_jump_past_end_of_code)
{
    // jl to the handler; nop; ret; handler: nop, jmp back to the first nop
    std::array<uint8_t, 7> const code{0x7c, 0x02, 0x90, 0xc3, 0x90, 0xeb, 0xfb};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 4, .jump = 7, .resume = 2}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 4,
             .handlers = handlers}),
        "emitter recorded a handler jump at 0x7, past the end of the code");
}

TEST(VerifierDeathTest, rejects_falling_into_handler)
{
    // ret; mov rax, rbx; handler: nop, jmp back to the ret
    std::array<uint8_t, 7> const code{0xc3, 0x48, 0x89, 0xd8, 0x90, 0xeb, 0xf9};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 4, .jump = 5, .resume = 0}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 1,
             .handlers = handlers}),
        "native offset 0x4, after the last block: handler reached by falling "
        "through");
}

TEST(VerifierDeathTest, rejects_falling_from_block_into_handler)
{
    // nop; ret; block 1: nop, falling into the handler; handler: nop, jmp
    // back to the ret
    std::array<uint8_t, 6> const code{0x90, 0xc3, 0x90, 0x90, 0xeb, 0xfb};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 2, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 3, .jump = 4, .resume = 1}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 3,
             .handlers = handlers}),
        "native offset 0x3, after the last block: handler reached by falling "
        "through");
}

TEST(VerifierDeathTest, rejects_falling_into_error_block)
{
    // ret; jz to the error block, falling into it when not taken; error block:
    // ret
    std::array<uint8_t, 4> const code{0xc3, 0x74, 0x00, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 1,
             .error_label = 3}),
        "native offset 0x3, after the last block: error block reached by "
        "falling through");
}

TEST(VerifierDeathTest, rejects_falling_through_padding_into_error_block)
{
    // mov rax, rbx; nop; error block: ret
    std::array<uint8_t, 5> const code{0x48, 0x89, 0xd8, 0x90, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 3,
             .error_label = 4}),
        "native offset 0x4, after the last block: error block reached by "
        "falling through");
}

TEST(VerifierDeathTest, rejects_falling_from_exit_into_handler)
{
    // jl to the handler; nop; ret; error block: nop; handler: nop, jmp back to
    // the first nop
    std::array<uint8_t, 8> const code{
        0x7c, 0x03, 0x90, 0xc3, 0x90, 0x90, 0xeb, 0xfa};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 5, .jump = 6, .resume = 2}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 4,
             .error_label = 4,
             .handlers = handlers}),
        "native offset 0x5, after the last block: handler reached by falling "
        "through");
}

TEST(VerifierDeathTest, rejects_falling_off_end_of_code)
{
    // mov rax, rbx
    std::array<uint8_t, 3> const code{0x48, 0x89, 0xd8};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 3}),
        "native offset 0x0, EVM block 0x0: falls through off the end of the "
        "code");
}

TEST(VerifierDeathTest, rejects_error_label_inside_block)
{
    // ret; ret
    std::array<uint8_t, 2> const code{0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 1,
             .error_label = 0}),
        "native offset 0x0, EVM block 0x0: error label recorded before the end "
        "of the last block");
}

TEST(VerifierDeathTest, rejects_handler_entry_inside_block)
{
    // ret; jmp back to the ret
    std::array<uint8_t, 3> const code{0xc3, 0xeb, 0xfd};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 0, .jump = 1, .resume = 0}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 1,
             .handlers = handlers}),
        "native offset 0x0, EVM block 0x0: handler entry recorded before the "
        "end of the last block or of the previous handler");
}

TEST(VerifierDeathTest, rejects_overlapping_handlers)
{
    // ret; two handlers from the same nop: nop, jmp back to the ret; jmp back
    // to the ret
    std::array<uint8_t, 6> const code{0xc3, 0x90, 0xeb, 0xfc, 0xeb, 0xfa};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierHandler, 2> const handlers{
        {{.entry = 1, .jump = 2, .resume = 0},
         {.entry = 1, .jump = 4, .resume = 0}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 1,
             .handlers = handlers}),
        "native offset 0x1, after the last block: handler entry recorded "
        "before the end of the last block or of the previous handler");
}

TEST(VerifierDeathTest, rejects_handler_entry_at_previous_jump)
{
    // jl to the second handler; nop; ret; block 1: nop; nop; ret; first
    // handler: nop, jmp back to block 1's second nop; second handler, starting
    // at that jmp: jmp back to block 0's nop
    std::array<uint8_t, 12> const code{
        0x7c, 0x06, 0x90, 0xc3, 0x90, 0x90, 0xc3, 0x90, 0xeb, 0xfb, 0xeb, 0xf6};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 4, .evm_offset = 1}}};
    std::array<VerifierHandler, 2> const handlers{
        {{.entry = 7, .jump = 8, .resume = 5},
         {.entry = 8, .jump = 10, .resume = 2}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 7,
             .handlers = handlers}),
        "native offset 0x8, after the last block: handler entry recorded "
        "before the end of the last block or of the previous handler");
}

TEST(VerifierDeathTest, rejects_handler_jump_before_entry)
{
    // ret; jmp back to the first ret; ret
    std::array<uint8_t, 4> const code{0xc3, 0xeb, 0xfd, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 3, .jump = 1, .resume = 0}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 1,
             .handlers = handlers}),
        "native offset 0x1, after the last block: handler jump recorded at or "
        "before its entry 0x3");
}

TEST(VerifierDeathTest, rejects_handler_entry_inside_instruction)
{
    // ret; mov rax, rbx; jmp back to the ret
    std::array<uint8_t, 6> const code{0xc3, 0x48, 0x89, 0xd8, 0xeb, 0xfa};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 2, .jump = 4, .resume = 0}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 1,
             .handlers = handlers}),
        "native offset 0x2, after the last block: handler entry recorded "
        "inside an instruction");
}

TEST(VerifierDeathTest, rejects_handler_resuming_outside_blocks)
{
    // ret; handler: nop, jmp back to the nop
    std::array<uint8_t, 4> const code{0xc3, 0x90, 0xeb, 0xfd};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 1, .jump = 2, .resume = 1}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 1,
             .handlers = handlers}),
        "native offset 0x2, after the last block: handler resumes at 0x1, "
        "after the last block");
}

TEST(VerifierDeathTest, rejects_exit_inside_instruction)
{
    // ret; mov rax, rbx; ret
    std::array<uint8_t, 5> const code{0xc3, 0x48, 0x89, 0xd8, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code, .blocks = blocks, .blocks_end = 1, .epilogue = 2}),
        "native offset 0x2, after the last block: epilogue recorded inside an "
        "instruction");
}

TEST(VerifierDeathTest, rejects_exit_inside_handler)
{
    // jl to the handler; nop; ret; handler: nop, jmp back to the first nop
    std::array<uint8_t, 7> const code{0x7c, 0x02, 0x90, 0xc3, 0x90, 0xeb, 0xfb};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 4, .jump = 5, .resume = 2}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 4,
             .epilogue = 5,
             .handlers = handlers}),
        "native offset 0x5, after the last block: epilogue recorded inside the "
        "handler at 0x4");
}

TEST(VerifierDeathTest, rejects_exit_at_handler_entry)
{
    // jz to the error label; ret; block 1: jl to the handler; nop; ret;
    // handler and error label: nop, jmp back to block 1's nop
    std::array<uint8_t, 10> const code{
        0x74, 0x05, 0xc3, 0x7c, 0x02, 0x90, 0xc3, 0x90, 0xeb, 0xfb};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 3, .evm_offset = 1}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 7, .jump = 8, .resume = 5}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 7,
             .error_label = 7,
             .handlers = handlers}),
        "native offset 0x7, after the last block: error label recorded inside "
        "the handler at 0x7");
}

TEST(VerifierDeathTest, rejects_exit_past_end_of_code)
{
    // ret
    std::array<uint8_t, 1> const code{0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 1,
             .error_label = 1}),
        "emitter recorded the error label at 0x1, past the end of the code");
}

TEST(VerifierDeathTest, rejects_block_end_past_end_of_code)
{
    // ret
    std::array<uint8_t, 1> const code{0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 2}),
        "end of the last block recorded at 0x2, past the end of the code");
}

TEST(VerifierDeathTest, rejects_blocks_out_of_order)
{
    // ret; ret, with the blocks recorded in reverse order
    std::array<uint8_t, 2> const code{0xc3, 0xc3};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 1, .evm_offset = 1},
         {.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 2}),
        "block starts recorded out of order");
}

TEST(Verifier, accepts_gas_check)
{
    // sub [rbx+8], 5; jl to the error label; ret; error label: ret
    std::array<uint8_t, 9> const code{
        0x48, 0x83, 0x6b, 0x08, 0x05, 0x7c, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5}}};
    verify_native_code(
        {.code = code, .blocks = blocks, .blocks_end = 8, .error_label = 8});
}

TEST(Verifier, accepts_largest_imm32_gas_charge)
{
    // sub [rbx+8], INT32_MAX; jl to the error label; ret; error label: ret
    std::array<uint8_t, 12> const code{
        0x48, 0x81, 0x6b, 0x08, 0xff, 0xff, 0xff, 0x7f, 0x7c, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0,
          .evm_offset = 0,
          .static_gas = std::numeric_limits<int32_t>::max()}}};
    verify_native_code(
        {.code = code, .blocks = blocks, .blocks_end = 11, .error_label = 11});
}

TEST(Verifier, accepts_stack_bound_checks_before_gas_check)
{
    // cmp [rsp+48], 2; jb to the error label; cmp [rsp+48], 127; ja to the
    // error label; sub [rbx+8], 5; jl to the error label; ret; error label: ret
    std::array<uint8_t, 25> const code{0x48, 0x83, 0x7c, 0x24, 0x30, 0x02, 0x72,
                                       0x10, 0x48, 0x83, 0x7c, 0x24, 0x30, 0x7f,
                                       0x77, 0x08, 0x48, 0x83, 0x6b, 0x08, 0x05,
                                       0x7c, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5}}};
    verify_native_code(
        {.code = code, .blocks = blocks, .blocks_end = 24, .error_label = 24});
}

TEST(Verifier, accepts_error_jump_for_gas_over_int32_max)
{
    // jmp to the error label; ret; error label: ret
    std::array<uint8_t, 4> const code{0xeb, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0,
          .evm_offset = 0,
          .static_gas = int64_t{std::numeric_limits<int32_t>::max()} + 1}}};
    verify_native_code(
        {.code = code, .blocks = blocks, .blocks_end = 3, .error_label = 3});
}

TEST(Verifier, accepts_block_with_zero_gas)
{
    // ret
    std::array<uint8_t, 1> const code{0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 0}}};
    verify_native_code({.code = code, .blocks = blocks, .blocks_end = 1});
}

TEST(Verifier, accepts_block_that_cannot_be_entered)
{
    // jmp to the error label; block 1: ret; error label: ret
    std::array<uint8_t, 4> const code{0xeb, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 2, .evm_offset = 1, .static_gas = 0}}};
    verify_native_code(
        {.code = code, .blocks = blocks, .blocks_end = 3, .error_label = 3});
}

TEST(VerifierDeathTest, rejects_call_before_gas_check)
{
    // call rel32; sub [rbx+8], 5; jl to the error label; ret; error label: ret
    std::array<uint8_t, 15> const code{
        0x40,
        0xe8,
        0x00,
        0x10,
        0x00,
        0x00,
        0x48,
        0x83,
        0x6b,
        0x08,
        0x05,
        0x7c,
        0x01,
        0xc3,
        0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5}}};
    std::array<VerifierCall, 1> const calls{
        {{.native_offset = 0,
          .target = std::bit_cast<uint64_t>(code.data()) + 6 + 0x1000}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 14,
             .calls = calls,
             .error_label = 14}),
        "native offset 0x0, EVM block 0x0: expected the block's gas charge of "
        "5");
}

TEST(VerifierDeathTest, rejects_store_before_gas_check)
{
    // mov qword [rsp+48], 0; jb to the error label; sub [rbx+8], 5; jl to the
    // error label; ret; error label: ret
    std::array<uint8_t, 20> const code{0x48, 0xc7, 0x44, 0x24, 0x30, 0x00, 0x00,
                                       0x00, 0x00, 0x72, 0x08, 0x48, 0x83, 0x6b,
                                       0x08, 0x05, 0x7c, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 19,
             .error_label = 19}),
        "native offset 0x0, EVM block 0x0: expected the block's gas charge of "
        "5");
}

TEST(VerifierDeathTest, rejects_jump_over_gas_check)
{
    // jmp to the first ret; sub [rbx+8], 5; jl to the error label; ret; error
    // label: ret
    std::array<uint8_t, 11> const code{
        0xeb, 0x07, 0x48, 0x83, 0x6b, 0x08, 0x05, 0x7c, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 10,
             .error_label = 10}),
        "native offset 0x0, EVM block 0x0: expected the block's gas charge of "
        "5");
}

TEST(VerifierDeathTest, rejects_wrong_gas_amount)
{
    // sub [rbx+8], 5; jl to the error label; ret; error label: ret
    std::array<uint8_t, 9> const code{
        0x48, 0x83, 0x6b, 0x08, 0x05, 0x7c, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 6}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 8,
             .error_label = 8}),
        "native offset 0x0, EVM block 0x0: expected the block's gas charge of "
        "6");
}

TEST(VerifierDeathTest, rejects_gas_charge_at_other_offset)
{
    // sub [rbx+16], 5; jl to the error label; ret; error label: ret
    std::array<uint8_t, 9> const code{
        0x48, 0x83, 0x6b, 0x10, 0x05, 0x7c, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 8,
             .error_label = 8}),
        "native offset 0x0, EVM block 0x0: expected the block's gas charge of "
        "5");
}

TEST(VerifierDeathTest, rejects_gas_charge_on_other_base)
{
    // sub [rax+8], 5; jl to the error label; ret; error label: ret
    std::array<uint8_t, 9> const code{
        0x48, 0x83, 0x68, 0x08, 0x05, 0x7c, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 8,
             .error_label = 8}),
        "native offset 0x0, EVM block 0x0: expected the block's gas charge of "
        "5");
}

TEST(VerifierDeathTest, rejects_gas_charge_with_index)
{
    // sub [rbx+rcx+8], 5; jl to the error label; ret; error label: ret
    std::array<uint8_t, 10> const code{
        0x48, 0x83, 0x6c, 0x0b, 0x08, 0x05, 0x7c, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 9,
             .error_label = 9}),
        "native offset 0x0, EVM block 0x0: expected the block's gas charge of "
        "5");
}

TEST(VerifierDeathTest, rejects_gas_charge_with_segment)
{
    // sub fs:[rbx+8], 5; jl to the error label; ret; error label: ret
    std::array<uint8_t, 10> const code{
        0x64, 0x48, 0x83, 0x6b, 0x08, 0x05, 0x7c, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 9,
             .error_label = 9}),
        "native offset 0x0, EVM block 0x0: expected the block's gas charge of "
        "5");
}

TEST(VerifierDeathTest, rejects_32_bit_gas_charge)
{
    // sub dword [rbx+8], 5; jl to the error label; ret; error label: ret
    std::array<uint8_t, 8> const code{
        0x83, 0x6b, 0x08, 0x05, 0x7c, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 7,
             .error_label = 7}),
        "native offset 0x0, EVM block 0x0: expected the block's gas charge of "
        "5");
}

TEST(VerifierDeathTest, rejects_gas_charge_from_register)
{
    // sub [rbx+8], rax; jl to the error label; ret; error label: ret
    std::array<uint8_t, 8> const code{
        0x48, 0x29, 0x43, 0x08, 0x7c, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 7,
             .error_label = 7}),
        "native offset 0x0, EVM block 0x0: expected the block's gas charge of "
        "5");
}

TEST(VerifierDeathTest, rejects_add_instead_of_gas_charge)
{
    // add [rbx+8], 5; jl to the error label; ret; error label: ret
    std::array<uint8_t, 9> const code{
        0x48, 0x83, 0x43, 0x08, 0x05, 0x7c, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 8,
             .error_label = 8}),
        "native offset 0x0, EVM block 0x0: expected the block's gas charge of "
        "5");
}

TEST(VerifierDeathTest, rejects_gas_charge_without_branch)
{
    // sub [rbx+8], 5; ret; error label: ret
    std::array<uint8_t, 7> const code{0x48, 0x83, 0x6b, 0x08, 0x05, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 6,
             .error_label = 6}),
        "native offset 0x5, EVM block 0x0: gas charge is not followed by `jl` "
        "to the error label");
}

TEST(VerifierDeathTest, rejects_gas_charge_with_other_condition)
{
    // sub [rbx+8], 5; js to the error label; ret; error label: ret
    std::array<uint8_t, 9> const code{
        0x48, 0x83, 0x6b, 0x08, 0x05, 0x78, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 8,
             .error_label = 8}),
        "native offset 0x5, EVM block 0x0: gas charge is not followed by `jl` "
        "to the error label");
}

TEST(VerifierDeathTest, rejects_gas_check_branching_to_epilogue)
{
    // sub [rbx+8], 5; jl to the epilogue; ret; error label: ret; epilogue: ret
    std::array<uint8_t, 10> const code{
        0x48, 0x83, 0x6b, 0x08, 0x05, 0x7c, 0x02, 0xc3, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 8,
             .error_label = 8,
             .epilogue = 9}),
        "native offset 0x5, EVM block 0x0: gas charge is not followed by `jl` "
        "to the error label");
}

TEST(VerifierDeathTest, rejects_stack_bound_check_branching_to_epilogue)
{
    // cmp [rsp+48], 2; jb to the epilogue; sub [rbx+8], 5; jl to the error
    // label; ret; error label: ret; epilogue: ret
    std::array<uint8_t, 18> const code{
        0x48,
        0x83,
        0x7c,
        0x24,
        0x30,
        0x02,
        0x72,
        0x09,
        0x48,
        0x83,
        0x6b,
        0x08,
        0x05,
        0x7c,
        0x01,
        0xc3,
        0xc3,
        0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 16,
             .error_label = 16,
             .epilogue = 17}),
        "native offset 0x6, EVM block 0x0: stack bound check is not followed "
        "by `jb` or `ja` to the error label");
}

TEST(VerifierDeathTest, rejects_stack_bound_check_with_other_condition)
{
    // cmp [rsp+48], 2; jz to the error label; sub [rbx+8], 5; jl to the error
    // label; ret; error label: ret
    std::array<uint8_t, 17> const code{
        0x48,
        0x83,
        0x7c,
        0x24,
        0x30,
        0x02,
        0x74,
        0x08,
        0x48,
        0x83,
        0x6b,
        0x08,
        0x05,
        0x7c,
        0x01,
        0xc3,
        0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 16,
             .error_label = 16}),
        "native offset 0x6, EVM block 0x0: stack bound check is not followed "
        "by `jb` or `ja` to the error label");
}

TEST(VerifierDeathTest, rejects_other_compare_before_gas_check)
{
    // cmp [rax+48], 2; jb to the error label; sub [rbx+8], 5; jl to the error
    // label; ret; error label: ret
    std::array<uint8_t, 16> const code{
        0x48,
        0x83,
        0x78,
        0x30,
        0x02,
        0x72,
        0x08,
        0x48,
        0x83,
        0x6b,
        0x08,
        0x05,
        0x7c,
        0x01,
        0xc3,
        0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 15,
             .error_label = 15}),
        "native offset 0x0, EVM block 0x0: expected the block's gas charge of "
        "5");
}

TEST(VerifierDeathTest, rejects_error_jump_for_gas_that_fits_int32)
{
    // jmp to the error label; ret; error label: ret
    std::array<uint8_t, 4> const code{0xeb, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0,
          .evm_offset = 0,
          .static_gas = std::numeric_limits<int32_t>::max()}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 3,
             .error_label = 3}),
        "native offset 0x0, EVM block 0x0: expected the block's gas charge of "
        "2147483647");
}

TEST(VerifierDeathTest, rejects_jl_for_gas_over_int32_max)
{
    // jl to the error label; ret; error label: ret
    std::array<uint8_t, 4> const code{0x7c, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0,
          .evm_offset = 0,
          .static_gas = int64_t{std::numeric_limits<int32_t>::max()} + 1}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 3,
             .error_label = 3}),
        "native offset 0x0, EVM block 0x0: expected the block's gas charge of "
        "2147483648");
}

TEST(VerifierDeathTest, rejects_block_ending_before_gas_charge)
{
    // cmp [rsp+48], 2; jb to the error label; block 1: ret; error label: ret
    std::array<uint8_t, 10> const code{
        0x48, 0x83, 0x7c, 0x24, 0x30, 0x02, 0x72, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5},
         {.native_offset = 8, .evm_offset = 1, .static_gas = 0}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 9,
             .error_label = 9}),
        "native offset 0x6, EVM block 0x0: block 0x0 ends before its gas "
        "check");
}

TEST(VerifierDeathTest, rejects_gas_check_split_across_blocks)
{
    // sub [rbx+8], 5; block 1: jl to the error label; ret; error label: ret
    std::array<uint8_t, 9> const code{
        0x48, 0x83, 0x6b, 0x08, 0x05, 0x7c, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5},
         {.native_offset = 5, .evm_offset = 1, .static_gas = 0}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 8,
             .error_label = 8}),
        "native offset 0x0, EVM block 0x0: block 0x0 ends before its gas "
        "check");
}

TEST(VerifierDeathTest, rejects_empty_block_with_gas)
{
    // blocks 0 and 1: sub [rbx+8], 5; jl to the error label; ret; error label:
    // ret
    std::array<uint8_t, 9> const code{
        0x48, 0x83, 0x6b, 0x08, 0x05, 0x7c, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5},
         {.native_offset = 0, .evm_offset = 1, .static_gas = 5}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 8,
             .error_label = 8}),
        "native offset 0x0, EVM block 0x1: block 0x0 ends before its gas "
        "check");
}

TEST(VerifierDeathTest, rejects_later_block_without_gas_check)
{
    // sub [rbx+8], 5; jl to the error label; block 1: ret; error label: ret
    std::array<uint8_t, 9> const code{
        0x48, 0x83, 0x6b, 0x08, 0x05, 0x7c, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5},
         {.native_offset = 7, .evm_offset = 1, .static_gas = 5}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 8,
             .error_label = 8}),
        "native offset 0x7, EVM block 0x1: expected the block's gas charge of "
        "5");
}

TEST(VerifierDeathTest, rejects_enterable_block_with_no_recorded_gas)
{
    // sub [rbx+8], 5; jl to the error label; block 1: ret; error label: ret
    std::array<uint8_t, 9> const code{
        0x48, 0x83, 0x6b, 0x08, 0x05, 0x7c, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 5},
         {.native_offset = 7, .evm_offset = 1}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 8,
             .error_label = 8}),
        "native offset 0x7, EVM block 0x1: block with no recorded gas does not "
        "start with `jmp` to the error label");
}

TEST(VerifierDeathTest, rejects_jl_in_block_with_no_recorded_gas)
{
    // ret; block 1: jl to the error label; ret; error label: ret
    std::array<uint8_t, 5> const code{0xc3, 0x7c, 0x01, 0xc3, 0xc3};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0, .static_gas = 0},
         {.native_offset = 1, .evm_offset = 1}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 4,
             .error_label = 4}),
        "native offset 0x1, EVM block 0x1: block with no recorded gas does not "
        "start with `jmp` to the error label");
}

TEST(Verifier, accepts_compiled_input_stack_store)
{
    // The first block has no body, so the store's `jz` lands on the next
    // block's start, which the branch rules must accept.
    auto const ir =
        basic_blocks::BasicBlocksIR::unsafe_from({JUMPDEST, JUMPDEST, STOP});
    bool const was_fuzzing =
        std::exchange(vm::utils::is_fuzzing_monad_vm, true);
    auto const native =
        compile_basic_blocks<EvmTraits<EvmRevision::LatestStable>>(
            std::make_shared<asmjit::JitRuntime>(), ir);
    vm::utils::is_fuzzing_monad_vm = was_fuzzing;
    EXPECT_NE(native->entrypoint(), nullptr);
}

TEST(Verifier, accepts_compiled_runtime_debug_trace)
{
    // The literal keeps the read-only data non-empty, which tracing relies on.
    auto const ir = basic_blocks::BasicBlocksIR::unsafe_from(
        {JUMPDEST, PUSH1, 1, JUMPDEST, STOP});
    CompilerConfig config{};
    config.runtime_debug_trace = true;
    auto const native =
        compile_basic_blocks<EvmTraits<EvmRevision::LatestStable>>(
            std::make_shared<asmjit::JitRuntime>(), ir, config);
    EXPECT_NE(native->entrypoint(), nullptr);
}
