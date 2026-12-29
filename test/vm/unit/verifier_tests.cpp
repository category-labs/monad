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
#include <cstddef>
#include <cstdint>
#include <limits>
#include <memory>
#include <span>
#include <utility>

using namespace monad;
using namespace monad::vm::compiler;
using namespace monad::vm::compiler::native;

namespace
{
    // Code followed by its jump table. Tests pad `code` with `nop`s to a
    // multiple of 4, so the table starts right after it.
    template <size_t N, size_t M>
    struct CodeWithTable
    {
        std::array<uint8_t, N> code;
        std::array<int32_t, M> table;
    };
}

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

TEST(Verifier, accepts_register_form_jump)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    verify_native_code(
        {.code = image.code,
         .blocks = blocks,
         .blocks_end = 31,
         .error_label = 31,
         .indirect_jumps = jumps,
         .jump_table = image.table});
}

TEST(Verifier, accepts_register_form_jump_with_rdx_index)
{
    // cmp rdx, 2; jnb error; or rcx, rsi; or rcx, rdi; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + rdx*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x48, 0x83, 0xfa, 0x02, 0x73, 0x19, 0x48, 0x09, 0xf1, 0x48, 0x09,
         0xf9, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x48,
         0x63, 0x0c, 0x90, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    verify_native_code(
        {.code = image.code,
         .blocks = blocks,
         .blocks_end = 31,
         .error_label = 31,
         .indirect_jumps = jumps,
         .jump_table = image.table});
}

TEST(Verifier, accepts_jump_table_with_imm32_size)
{
    // cmp r12, 128; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<36, 128> image{
        {0x49, 0x81, 0xfc, 0x80, 0x00, 0x00, 0x00, 0x73, 0x19,
         0x4d, 0x09, 0xf5, 0x4d, 0x09, 0xfd, 0x75, 0x11, 0x48,
         0x8d, 0x05, 0x0c, 0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c,
         0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x90},
        {}};
    image.table.fill(-2);
    image.table[1] = -3;
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 33, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 31}}};
    verify_native_code(
        {.code = image.code,
         .blocks = blocks,
         .blocks_end = 34,
         .error_label = 34,
         .indirect_jumps = jumps,
         .jump_table = image.table});
}

TEST(Verifier, accepts_memory_form_jump)
{
    // mov rcx, qword ptr [rbp + 0x10]; cmp rcx, 2; jnb error;
    // mov rdx, qword ptr [rbp + 0x18]; or rdx, qword ptr [rbp + 0x20];
    // or rdx, qword ptr [rbp + 0x28]; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + rcx*4]; add rax, rcx; jmp rax;
    // jumpdest: ret; error: ret
    CodeWithTable<44, 2> const image{
        {0x48, 0x8b, 0x4d, 0x10, 0x48, 0x83, 0xf9, 0x02, 0x73, 0x1f, 0x48,
         0x8b, 0x55, 0x18, 0x48, 0x0b, 0x55, 0x20, 0x48, 0x0b, 0x55, 0x28,
         0x75, 0x11, 0x48, 0x8d, 0x05, 0x0d, 0x00, 0x00, 0x00, 0x48, 0x63,
         0x0c, 0x88, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 40, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 38}}};
    verify_native_code(
        {.code = image.code,
         .blocks = blocks,
         .blocks_end = 41,
         .error_label = 41,
         .indirect_jumps = jumps,
         .jump_table = image.table});
}

TEST(Verifier, accepts_memory_form_jump_from_rsp)
{
    // mov rcx, qword ptr [rsp + 0x10]; cmp rcx, 2; jnb error;
    // mov rdx, qword ptr [rsp + 0x18]; or rdx, qword ptr [rsp + 0x20];
    // or rdx, qword ptr [rsp + 0x28]; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + rcx*4]; add rax, rcx; jmp rax;
    // jumpdest: ret; error: ret
    CodeWithTable<48, 2> const image{
        {0x48, 0x8b, 0x4c, 0x24, 0x10, 0x48, 0x83, 0xf9, 0x02, 0x73,
         0x22, 0x48, 0x8b, 0x54, 0x24, 0x18, 0x48, 0x0b, 0x54, 0x24,
         0x20, 0x48, 0x0b, 0x54, 0x24, 0x28, 0x75, 0x11, 0x48, 0x8d,
         0x05, 0x0d, 0x00, 0x00, 0x00, 0x48, 0x63, 0x0c, 0x88, 0x48,
         0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 44, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 42}}};
    verify_native_code(
        {.code = image.code,
         .blocks = blocks,
         .blocks_end = 45,
         .error_label = 45,
         .indirect_jumps = jumps,
         .jump_table = image.table});
}

TEST(Verifier, accepts_two_jumps_sharing_table)
{
    // cmp r12, 3; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; cmp r8, 3; jnb error; or r9, r10; or r9, r11;
    // jnz error; lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r8*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<64, 3> const image{
        {0x49, 0x83, 0xfc, 0x03, 0x73, 0x37, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x2f, 0x48, 0x8d, 0x05, 0x2b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0x49, 0x83, 0xf8,
         0x03, 0x73, 0x19, 0x4d, 0x09, 0xd1, 0x4d, 0x09, 0xd9, 0x75, 0x11,
         0x48, 0x8d, 0x05, 0x0d, 0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0x80,
         0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -3, -4}};
    std::array<VerifierBlock, 3> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1},
         {.native_offset = 60, .evm_offset = 2, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 2> const jumps{
        {{.start = 0, .jump = 28}, {.start = 30, .jump = 58}}};
    verify_native_code(
        {.code = image.code,
         .blocks = blocks,
         .blocks_end = 61,
         .error_label = 61,
         .indirect_jumps = jumps,
         .jump_table = image.table});
}

TEST(Verifier, accepts_branch_to_jump_table_sequence_start)
{
    // jz to the sequence; cmp r12, 2; jnb error; or r13, r14; or r13, r15;
    // jnz error; lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<36, 2> const image{
        {0x74, 0x00, 0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d,
         0x09, 0xf5, 0x4d, 0x09, 0xfd, 0x75, 0x11, 0x48, 0x8d,
         0x05, 0x0d, 0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0xa0,
         0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 32, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 2, .jump = 30}}};
    verify_native_code(
        {.code = image.code,
         .blocks = blocks,
         .blocks_end = 33,
         .error_label = 33,
         .indirect_jumps = jumps,
         .jump_table = image.table});
}

TEST(Verifier, accepts_branch_past_indirect_jump)
{
    // jz past the jmp; cmp r12, 2; jnb error; or r13, r14; or r13, r15;
    // jnz error; lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; after: ret; jumpdest: ret; error: ret
    CodeWithTable<36, 2> const image{
        {0x74, 0x1e, 0x49, 0x83, 0xfc, 0x02, 0x73, 0x1a, 0x4d,
         0x09, 0xf5, 0x4d, 0x09, 0xfd, 0x75, 0x12, 0x48, 0x8d,
         0x05, 0x0d, 0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0xa0,
         0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0xc3, 0x90},
        {-2, -3}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 33, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 2, .jump = 30}}};
    verify_native_code(
        {.code = image.code,
         .blocks = blocks,
         .blocks_end = 34,
         .error_label = 34,
         .indirect_jumps = jumps,
         .jump_table = image.table});
}

TEST(VerifierDeathTest, rejects_unrecorded_indirect_jump)
{
    // jmp rax
    std::array<uint8_t, 2> const code{0xff, 0xe0};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 2}),
        "native offset 0x0, EVM block 0x0: indirect jump the emitter did not "
        "record");
}

TEST(VerifierDeathTest, rejects_unrecorded_memory_jump)
{
    // jmp qword ptr [rip]
    std::array<uint8_t, 6> const code{0xff, 0x25, 0x00, 0x00, 0x00, 0x00};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 6}),
        "native offset 0x0, EVM block 0x0: indirect jump the emitter did not "
        "record");
}

TEST(VerifierDeathTest, rejects_unrecorded_far_jump)
{
    // jmp far [rip]
    std::array<uint8_t, 7> const code{0x48, 0xff, 0x2d, 0x00, 0x00, 0x00, 0x00};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code({.code = code, .blocks = blocks, .blocks_end = 7}),
        "native offset 0x0, EVM block 0x0: indirect jump the emitter did not "
        "record");
}

TEST(VerifierDeathTest, rejects_record_without_indirect_jump)
{
    // nop; nop; ret
    std::array<uint8_t, 3> const code{0x90, 0x90, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 1}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 3,
             .indirect_jumps = jumps}),
        "native offset 0x1, EVM block 0x0: emitter recorded an indirect jump "
        "here");
}

TEST(VerifierDeathTest, rejects_indirect_jump_record_inside_instruction)
{
    // mov eax, 1; ret
    std::array<uint8_t, 6> const code{0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 1}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 6,
             .indirect_jumps = jumps}),
        "native offset 0x0, EVM block 0x0: emitter recorded an indirect jump "
        "at 0x1, inside this instruction");
}

TEST(VerifierDeathTest, rejects_indirect_jump_record_past_end_of_code)
{
    // ret
    std::array<uint8_t, 1> const code{0xc3};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 1}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 1,
             .indirect_jumps = jumps}),
        "emitter recorded an indirect jump at 0x1, past the end of the code");
}

TEST(VerifierDeathTest, rejects_sequence_start_inside_instruction)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 1, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x1c, EVM block 0x0: jump table sequence recorded at "
        "0x1, inside an instruction");
}

TEST(VerifierDeathTest, rejects_sequence_start_at_its_jump)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{
        {{.start = 28, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x1c, EVM block 0x0: jump table sequence recorded at "
        "0x1c, not before its jump");
}

TEST(VerifierDeathTest, rejects_extra_instruction_at_sequence_start)
{
    // nop; cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<36, 2> const image{
        {0x90, 0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09,
         0xf5, 0x4d, 0x09, 0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05,
         0x0e, 0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0xa0, 0x48,
         0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x0f, 0x1f, 0x00},
        {-4, -5}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 31, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 29}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 32,
             .error_label = 32,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x0, EVM block 0x0: jump table sequence: expected `cmp` "
        "of a 64-bit index register with 2, the table size");
}

TEST(VerifierDeathTest, rejects_overlapping_sequences)
{
    // cmp r12, 3; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; cmp r8, 3; jnb error; or r9, r10; or r9, r11;
    // jnz error; lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r8*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<64, 3> const image{
        {0x49, 0x83, 0xfc, 0x03, 0x73, 0x37, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x2f, 0x48, 0x8d, 0x05, 0x2b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0x49, 0x83, 0xf8,
         0x03, 0x73, 0x19, 0x4d, 0x09, 0xd1, 0x4d, 0x09, 0xd9, 0x75, 0x11,
         0x48, 0x8d, 0x05, 0x0d, 0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0x80,
         0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -3, -4}};
    std::array<VerifierBlock, 3> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1},
         {.native_offset = 60, .evm_offset = 2, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 2> const jumps{
        {{.start = 0, .jump = 28}, {.start = 28, .jump = 58}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 61,
             .error_label = 61,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x3a, EVM block 0x1: jump table sequence recorded at "
        "0x1c, before the previous indirect jump");
}

TEST(VerifierDeathTest, rejects_sequence_crossing_block_start)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 3> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 14, .evm_offset = 2},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x1c, EVM block 0x2: jump table sequence from 0x0 is "
        "not inside one block");
}

TEST(VerifierDeathTest, rejects_block_starting_at_indirect_jump)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 3> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 28, .evm_offset = 2},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x1c, EVM block 0x2: jump table sequence from 0x0 is "
        "not inside one block");
}

TEST(VerifierDeathTest, rejects_sequence_before_first_block)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 14, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x1c, EVM block 0x0: jump table sequence from 0x0 is "
        "not inside one block");
}

TEST(VerifierDeathTest, rejects_indirect_jump_without_table)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    std::array<uint8_t, 32> const code{
        0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
        0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
        0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps}),
        "native offset 0x1c, EVM block 0x0: indirect jump with no jump table");
}

TEST(VerifierDeathTest, rejects_jump_table_without_indirect_jumps)
{
    // ret
    CodeWithTable<4, 1> const image{{0xc3, 0x0f, 0x1f, 0x00}, {0}};
    std::array<VerifierBlock, 1> const blocks{
        {{.native_offset = 0, .evm_offset = 0}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 1,
             .jump_table = image.table}),
        "jump table recorded with no indirect jumps");
}

TEST(VerifierDeathTest, rejects_jump_table_bound_too_large)
{
    // cmp r12, 3; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x03, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x0, EVM block 0x0: jump table sequence: expected `cmp` "
        "of a 64-bit index register with 2, the table size");
}

TEST(VerifierDeathTest, rejects_bound_too_large_in_second_of_two_sequences)
{
    // cmp r12, 3; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; cmp r8, 4; jnb error; or r9, r10; or r9, r11;
    // jnz error; lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r8*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<64, 3> const image{
        {0x49, 0x83, 0xfc, 0x03, 0x73, 0x37, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x2f, 0x48, 0x8d, 0x05, 0x2b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0x49, 0x83, 0xf8,
         0x04, 0x73, 0x19, 0x4d, 0x09, 0xd1, 0x4d, 0x09, 0xd9, 0x75, 0x11,
         0x48, 0x8d, 0x05, 0x0d, 0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0x80,
         0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -3, -4}};
    std::array<VerifierBlock, 3> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1},
         {.native_offset = 60, .evm_offset = 2, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 2> const jumps{
        {{.start = 0, .jump = 28}, {.start = 30, .jump = 58}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 61,
             .error_label = 61,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x1e, EVM block 0x1: jump table sequence: expected "
        "`cmp` of a 64-bit index register with 3, the table size");
}

TEST(VerifierDeathTest, rejects_jump_table_bound_too_small)
{
    // cmp r12, 1; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x01, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x0, EVM block 0x0: jump table sequence: expected `cmp` "
        "of a 64-bit index register with 2, the table size");
}

TEST(VerifierDeathTest, rejects_32_bit_jump_table_bound)
{
    // cmp r12d, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x41, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x0, EVM block 0x0: jump table sequence: expected `cmp` "
        "of a 64-bit index register with 2, the table size");
}

TEST(VerifierDeathTest, rejects_jump_table_bound_against_memory)
{
    // 58 entries: Zydis reads the base, rbp (58), as an immediate value
    // cmp r12, qword ptr [rbp + 0x10]; jnb error; or r13, r14; or r13, r15;
    // jnz error; lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 58> image{
        {0x4c, 0x3b, 0x65, 0x10, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {}};
    image.table.fill(-1);
    image.table[1] = -2;
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x0, EVM block 0x0: jump table sequence: expected `cmp` "
        "of a 64-bit index register with 58, the table size");
}

TEST(VerifierDeathTest, rejects_sub_in_place_of_jump_table_bound)
{
    // sub r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xec, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x0, EVM block 0x0: jump table sequence: expected `cmp` "
        "of a 64-bit index register with 2, the table size");
}

TEST(VerifierDeathTest, rejects_rax_as_jump_table_index)
{
    // cmp rax, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + rax*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x48, 0x83, 0xf8, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x48,
         0x63, 0x0c, 0x80, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x0, EVM block 0x0: jump table sequence: expected `cmp` "
        "of a 64-bit index register with 2, the table size");
}

TEST(VerifierDeathTest, rejects_memory_form_bound_on_other_register)
{
    // mov rcx, qword ptr [rbp + 0x10]; cmp rdx, 2; jnb error;
    // mov rdx, qword ptr [rbp + 0x18]; or rdx, qword ptr [rbp + 0x20];
    // or rdx, qword ptr [rbp + 0x28]; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + rcx*4]; add rax, rcx; jmp rax;
    // jumpdest: ret; error: ret
    CodeWithTable<44, 2> const image{
        {0x48, 0x8b, 0x4d, 0x10, 0x48, 0x83, 0xfa, 0x02, 0x73, 0x1f, 0x48,
         0x8b, 0x55, 0x18, 0x48, 0x0b, 0x55, 0x20, 0x48, 0x0b, 0x55, 0x28,
         0x75, 0x11, 0x48, 0x8d, 0x05, 0x0d, 0x00, 0x00, 0x00, 0x48, 0x63,
         0x0c, 0x88, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 40, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 38}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 41,
             .error_label = 41,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x4, EVM block 0x0: jump table sequence: expected `cmp "
        "rcx` with 2, the table size");
}

TEST(VerifierDeathTest, rejects_ja_in_place_of_jnb)
{
    // cmp r12, 2; ja error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x77, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x4, EVM block 0x0: jump table sequence: expected `jnb` "
        "to the error label");
}

TEST(VerifierDeathTest, rejects_jnl_in_place_of_jnb)
{
    // cmp r12, 2; jnl error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x7d, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x4, EVM block 0x0: jump table sequence: expected `jnb` "
        "to the error label");
}

TEST(VerifierDeathTest, rejects_missing_jnb)
{
    // cmp r12, 2; or r13, r14; or r13, r15; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + r12*4]; add rax, rcx; jmp rax;
    // jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x4d, 0x09, 0xf5, 0x4d, 0x09, 0xfd, 0x75,
         0x11, 0x48, 0x8d, 0x05, 0x0d, 0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c,
         0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 28, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 26}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 29,
             .error_label = 29,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x4, EVM block 0x0: jump table sequence: expected `jnb` "
        "to the error label");
}

TEST(VerifierDeathTest, rejects_jnb_to_epilogue)
{
    // cmp r12, 2; jnb epilogue; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret; epilogue: ret
    CodeWithTable<36, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x1a, 0x4d, 0x09, 0xf5,
         0x4d, 0x09, 0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0f,
         0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0xa0, 0x48, 0x01,
         0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0xc3, 0x0f, 0x1f, 0x00},
        {-5, -6}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .epilogue = 32,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x4, EVM block 0x0: jump table sequence: expected `jnb` "
        "to the error label");
}

TEST(VerifierDeathTest, rejects_limb_or_writing_index)
{
    // cmp r12, 2; jnb error; or r12, r14; or r12, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf4, 0x4d, 0x09,
         0xfc, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x6, EVM block 0x0: jump table sequence: expected `or` "
        "of two other 64-bit registers");
}

TEST(VerifierDeathTest, rejects_limb_or_of_one_register)
{
    // cmp r12, 2; jnb error; or r13, r13; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xed, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x6, EVM block 0x0: jump table sequence: expected `or` "
        "of two other 64-bit registers");
}

TEST(VerifierDeathTest, rejects_repeated_limb_register)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r14; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xf5, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x9, EVM block 0x0: jump table sequence: expected `or "
        "r13` with a third 64-bit register");
}

TEST(VerifierDeathTest, rejects_missing_limb_check)
{
    // cmp r12, 2; jnb error; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + r12*4]; add rax, rcx; jmp rax;
    // jumpdest: ret; error: ret
    CodeWithTable<28, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x13, 0x75, 0x11, 0x48, 0x8d,
         0x05, 0x0d, 0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0xa0, 0x48,
         0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 24, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 22}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 25,
             .error_label = 25,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x6, EVM block 0x0: jump table sequence: expected `or` "
        "of two other 64-bit registers");
}

TEST(VerifierDeathTest, rejects_and_in_place_of_limb_or)
{
    // cmp r12, 2; jnb error; and r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x21, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x6, EVM block 0x0: jump table sequence: expected `or` "
        "of two other 64-bit registers");
}

TEST(VerifierDeathTest, rejects_limb_or_reading_index)
{
    // cmp r12, 2; jnb error; or r13, r12; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xe5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x6, EVM block 0x0: jump table sequence: expected `or` "
        "of two other 64-bit registers");
}

TEST(VerifierDeathTest, rejects_limb_or_reading_rax)
{
    // cmp r12, 2; jnb error; or r13, rax; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x49, 0x09, 0xc5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x6, EVM block 0x0: jump table sequence: expected `or` "
        "of two other 64-bit registers");
}

TEST(VerifierDeathTest, rejects_limb_or_reading_rsp)
{
    // cmp r12, 2; jnb error; or r13, rsp; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x49, 0x09, 0xe5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x6, EVM block 0x0: jump table sequence: expected `or` "
        "of two other 64-bit registers");
}

TEST(VerifierDeathTest, rejects_limb_or_reading_rbp)
{
    // cmp r12, 2; jnb error; or r13, rbp; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x49, 0x09, 0xed, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x6, EVM block 0x0: jump table sequence: expected `or` "
        "of two other 64-bit registers");
}

TEST(VerifierDeathTest, rejects_and_in_place_of_second_limb_or)
{
    // cmp r12, 2; jnb error; or r13, r14; and r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x21,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x9, EVM block 0x0: jump table sequence: expected `or "
        "r13` with a third 64-bit register");
}

TEST(VerifierDeathTest, rejects_second_limb_or_into_other_register)
{
    // cmp r12, 2; jnb error; or r13, r14; or r14, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfe, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x9, EVM block 0x0: jump table sequence: expected `or "
        "r13` with a third 64-bit register");
}

TEST(VerifierDeathTest, rejects_second_limb_or_repeating_first)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r13; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xed, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x9, EVM block 0x0: jump table sequence: expected `or "
        "r13` with a third 64-bit register");
}

TEST(VerifierDeathTest, rejects_second_limb_or_reading_index)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r12; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xe5, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x9, EVM block 0x0: jump table sequence: expected `or "
        "r13` with a third 64-bit register");
}

TEST(VerifierDeathTest, rejects_jnz_to_epilogue)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz epilogue;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret; epilogue: ret
    CodeWithTable<36, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5,
         0x4d, 0x09, 0xfd, 0x75, 0x12, 0x48, 0x8d, 0x05, 0x0f,
         0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0xa0, 0x48, 0x01,
         0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0xc3, 0x0f, 0x1f, 0x00},
        {-5, -6}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .epilogue = 32,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xc, EVM block 0x0: jump table sequence: expected `jnz` "
        "to the error label");
}

TEST(VerifierDeathTest, rejects_limb_loaded_into_index)
{
    // mov rcx, qword ptr [rbp + 0x10]; cmp rcx, 2; jnb error;
    // mov rcx, qword ptr [rbp + 0x18]; or rcx, qword ptr [rbp + 0x20];
    // or rcx, qword ptr [rbp + 0x28]; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + rcx*4]; add rax, rcx; jmp rax;
    // jumpdest: ret; error: ret
    CodeWithTable<44, 2> const image{
        {0x48, 0x8b, 0x4d, 0x10, 0x48, 0x83, 0xf9, 0x02, 0x73, 0x1f, 0x48,
         0x8b, 0x4d, 0x18, 0x48, 0x0b, 0x4d, 0x20, 0x48, 0x0b, 0x4d, 0x28,
         0x75, 0x11, 0x48, 0x8d, 0x05, 0x0d, 0x00, 0x00, 0x00, 0x48, 0x63,
         0x0c, 0x88, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 40, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 38}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 41,
             .error_label = 41,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xa, EVM block 0x0: jump table sequence: expected `mov` "
        "of limb 1 of the word into a free 64-bit register");
}

TEST(VerifierDeathTest, rejects_limb_register_as_word_base)
{
    // mov rcx, qword ptr [rbp + 0x10]; cmp rcx, 2; jnb error;
    // mov rbp, qword ptr [rbp + 0x18]; or rbp, qword ptr [rbp + 0x20];
    // or rbp, qword ptr [rbp + 0x28]; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + rcx*4]; add rax, rcx; jmp rax;
    // jumpdest: ret; error: ret
    CodeWithTable<44, 2> const image{
        {0x48, 0x8b, 0x4d, 0x10, 0x48, 0x83, 0xf9, 0x02, 0x73, 0x1f, 0x48,
         0x8b, 0x6d, 0x18, 0x48, 0x0b, 0x6d, 0x20, 0x48, 0x0b, 0x6d, 0x28,
         0x75, 0x11, 0x48, 0x8d, 0x05, 0x0d, 0x00, 0x00, 0x00, 0x48, 0x63,
         0x0c, 0x88, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 40, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 38}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 41,
             .error_label = 41,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xa, EVM block 0x0: jump table sequence: expected `mov` "
        "of limb 1 of the word into a free 64-bit register");
}

TEST(VerifierDeathTest, rejects_wrong_limb_displacement)
{
    // mov rcx, qword ptr [rbp + 0x10]; cmp rcx, 2; jnb error;
    // mov rdx, qword ptr [rbp + 0x18]; or rdx, qword ptr [rbp + 0x28];
    // or rdx, qword ptr [rbp + 0x20]; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + rcx*4]; add rax, rcx; jmp rax;
    // jumpdest: ret; error: ret
    CodeWithTable<44, 2> const image{
        {0x48, 0x8b, 0x4d, 0x10, 0x48, 0x83, 0xf9, 0x02, 0x73, 0x1f, 0x48,
         0x8b, 0x55, 0x18, 0x48, 0x0b, 0x55, 0x28, 0x48, 0x0b, 0x55, 0x20,
         0x75, 0x11, 0x48, 0x8d, 0x05, 0x0d, 0x00, 0x00, 0x00, 0x48, 0x63,
         0x0c, 0x88, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 40, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 38}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 41,
             .error_label = 41,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xe, EVM block 0x0: jump table sequence: expected `or "
        "rdx` with limb 2 of the word");
}

TEST(VerifierDeathTest, rejects_word_with_other_base)
{
    // mov rcx, qword ptr [ebp + 0x10]; cmp rcx, 2; jnb error;
    // mov rdx, qword ptr [rbp + 0x18]; or rdx, qword ptr [rbp + 0x20];
    // or rdx, qword ptr [rbp + 0x28]; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + rcx*4]; add rax, rcx; jmp rax;
    // jumpdest: ret; error: ret
    CodeWithTable<44, 2> const image{
        {0x67, 0x48, 0x8b, 0x4d, 0x10, 0x48, 0x83, 0xf9, 0x02, 0x73, 0x1f,
         0x48, 0x8b, 0x55, 0x18, 0x48, 0x0b, 0x55, 0x20, 0x48, 0x0b, 0x55,
         0x28, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0c, 0x00, 0x00, 0x00, 0x48,
         0x63, 0x0c, 0x88, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x90},
        {-2, -3}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 41, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 39}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 42,
             .error_label = 42,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x0, EVM block 0x0: jump table sequence: expected `mov "
        "rcx, qword ptr \\[rbp \\+ d\\]` or `\\[rsp \\+ d\\]`");
}

TEST(VerifierDeathTest, rejects_word_loaded_into_other_register)
{
    // mov rdx, qword ptr [rbp + 0x10]; cmp rcx, 2; jnb error;
    // mov rdx, qword ptr [rbp + 0x18]; or rdx, qword ptr [rbp + 0x20];
    // or rdx, qword ptr [rbp + 0x28]; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + rcx*4]; add rax, rcx; jmp rax;
    // jumpdest: ret; error: ret
    CodeWithTable<44, 2> const image{
        {0x48, 0x8b, 0x55, 0x10, 0x48, 0x83, 0xf9, 0x02, 0x73, 0x1f, 0x48,
         0x8b, 0x55, 0x18, 0x48, 0x0b, 0x55, 0x20, 0x48, 0x0b, 0x55, 0x28,
         0x75, 0x11, 0x48, 0x8d, 0x05, 0x0d, 0x00, 0x00, 0x00, 0x48, 0x63,
         0x0c, 0x88, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 40, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 38}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 41,
             .error_label = 41,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x0, EVM block 0x0: jump table sequence: expected `mov "
        "rcx, qword ptr \\[rbp \\+ d\\]` or `\\[rsp \\+ d\\]`");
}

TEST(VerifierDeathTest, rejects_and_in_place_of_limb_load)
{
    // mov rcx, qword ptr [rbp + 0x10]; cmp rcx, 2; jnb error;
    // and rdx, qword ptr [rbp + 0x18]; or rdx, qword ptr [rbp + 0x20];
    // or rdx, qword ptr [rbp + 0x28]; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + rcx*4]; add rax, rcx; jmp rax;
    // jumpdest: ret; error: ret
    CodeWithTable<44, 2> const image{
        {0x48, 0x8b, 0x4d, 0x10, 0x48, 0x83, 0xf9, 0x02, 0x73, 0x1f, 0x48,
         0x23, 0x55, 0x18, 0x48, 0x0b, 0x55, 0x20, 0x48, 0x0b, 0x55, 0x28,
         0x75, 0x11, 0x48, 0x8d, 0x05, 0x0d, 0x00, 0x00, 0x00, 0x48, 0x63,
         0x0c, 0x88, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 40, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 38}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 41,
             .error_label = 41,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xa, EVM block 0x0: jump table sequence: expected `mov` "
        "of limb 1 of the word into a free 64-bit register");
}

TEST(VerifierDeathTest, rejects_wrong_first_limb_displacement)
{
    // mov rcx, qword ptr [rbp + 0x10]; cmp rcx, 2; jnb error;
    // mov rdx, qword ptr [rbp + 0x20]; or rdx, qword ptr [rbp + 0x20];
    // or rdx, qword ptr [rbp + 0x28]; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + rcx*4]; add rax, rcx; jmp rax;
    // jumpdest: ret; error: ret
    CodeWithTable<44, 2> const image{
        {0x48, 0x8b, 0x4d, 0x10, 0x48, 0x83, 0xf9, 0x02, 0x73, 0x1f, 0x48,
         0x8b, 0x55, 0x20, 0x48, 0x0b, 0x55, 0x20, 0x48, 0x0b, 0x55, 0x28,
         0x75, 0x11, 0x48, 0x8d, 0x05, 0x0d, 0x00, 0x00, 0x00, 0x48, 0x63,
         0x0c, 0x88, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 40, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 38}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 41,
             .error_label = 41,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xa, EVM block 0x0: jump table sequence: expected `mov` "
        "of limb 1 of the word into a free 64-bit register");
}

TEST(VerifierDeathTest, rejects_limb_from_other_base)
{
    // mov rcx, qword ptr [rbp + 0x10]; cmp rcx, 2; jnb error;
    // mov rdx, qword ptr [rsp + 0x18]; or rdx, qword ptr [rsp + 0x20];
    // or rdx, qword ptr [rsp + 0x28]; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + rcx*4]; add rax, rcx; jmp rax;
    // jumpdest: ret; error: ret
    CodeWithTable<48, 2> const image{
        {0x48, 0x8b, 0x4d, 0x10, 0x48, 0x83, 0xf9, 0x02, 0x73, 0x22,
         0x48, 0x8b, 0x54, 0x24, 0x18, 0x48, 0x0b, 0x54, 0x24, 0x20,
         0x48, 0x0b, 0x54, 0x24, 0x28, 0x75, 0x11, 0x48, 0x8d, 0x05,
         0x0e, 0x00, 0x00, 0x00, 0x48, 0x63, 0x0c, 0x88, 0x48, 0x01,
         0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x0f, 0x1f, 0x00},
        {-4, -5}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 43, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 41}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 44,
             .error_label = 44,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xa, EVM block 0x0: jump table sequence: expected `mov` "
        "of limb 1 of the word into a free 64-bit register");
}

TEST(VerifierDeathTest, rejects_limb_loaded_into_rax)
{
    // mov rcx, qword ptr [rbp + 0x10]; cmp rcx, 2; jnb error;
    // mov rax, qword ptr [rbp + 0x18]; or rax, qword ptr [rbp + 0x20];
    // or rax, qword ptr [rbp + 0x28]; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + rcx*4]; add rax, rcx; jmp rax;
    // jumpdest: ret; error: ret
    CodeWithTable<44, 2> const image{
        {0x48, 0x8b, 0x4d, 0x10, 0x48, 0x83, 0xf9, 0x02, 0x73, 0x1f, 0x48,
         0x8b, 0x45, 0x18, 0x48, 0x0b, 0x45, 0x20, 0x48, 0x0b, 0x45, 0x28,
         0x75, 0x11, 0x48, 0x8d, 0x05, 0x0d, 0x00, 0x00, 0x00, 0x48, 0x63,
         0x0c, 0x88, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 40, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 38}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 41,
             .error_label = 41,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xa, EVM block 0x0: jump table sequence: expected `mov` "
        "of limb 1 of the word into a free 64-bit register");
}

TEST(VerifierDeathTest, rejects_limb_loaded_into_rsp)
{
    // mov rcx, qword ptr [rbp + 0x10]; cmp rcx, 2; jnb error;
    // mov rsp, qword ptr [rbp + 0x18]; or rsp, qword ptr [rbp + 0x20];
    // or rsp, qword ptr [rbp + 0x28]; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + rcx*4]; add rax, rcx; jmp rax;
    // jumpdest: ret; error: ret
    CodeWithTable<44, 2> const image{
        {0x48, 0x8b, 0x4d, 0x10, 0x48, 0x83, 0xf9, 0x02, 0x73, 0x1f, 0x48,
         0x8b, 0x65, 0x18, 0x48, 0x0b, 0x65, 0x20, 0x48, 0x0b, 0x65, 0x28,
         0x75, 0x11, 0x48, 0x8d, 0x05, 0x0d, 0x00, 0x00, 0x00, 0x48, 0x63,
         0x0c, 0x88, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 40, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 38}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 41,
             .error_label = 41,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xa, EVM block 0x0: jump table sequence: expected `mov` "
        "of limb 1 of the word into a free 64-bit register");
}

TEST(VerifierDeathTest, rejects_and_in_place_of_memory_limb_or)
{
    // mov rcx, qword ptr [rbp + 0x10]; cmp rcx, 2; jnb error;
    // mov rdx, qword ptr [rbp + 0x18]; and rdx, qword ptr [rbp + 0x20];
    // or rdx, qword ptr [rbp + 0x28]; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + rcx*4]; add rax, rcx; jmp rax;
    // jumpdest: ret; error: ret
    CodeWithTable<44, 2> const image{
        {0x48, 0x8b, 0x4d, 0x10, 0x48, 0x83, 0xf9, 0x02, 0x73, 0x1f, 0x48,
         0x8b, 0x55, 0x18, 0x48, 0x23, 0x55, 0x20, 0x48, 0x0b, 0x55, 0x28,
         0x75, 0x11, 0x48, 0x8d, 0x05, 0x0d, 0x00, 0x00, 0x00, 0x48, 0x63,
         0x0c, 0x88, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 40, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 38}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 41,
             .error_label = 41,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xe, EVM block 0x0: jump table sequence: expected `or "
        "rdx` with limb 2 of the word");
}

TEST(VerifierDeathTest, rejects_memory_limb_or_into_other_register)
{
    // mov rcx, qword ptr [rbp + 0x10]; cmp rcx, 2; jnb error;
    // mov rdx, qword ptr [rbp + 0x18]; or rsi, qword ptr [rbp + 0x20];
    // or rdx, qword ptr [rbp + 0x28]; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + rcx*4]; add rax, rcx; jmp rax;
    // jumpdest: ret; error: ret
    CodeWithTable<44, 2> const image{
        {0x48, 0x8b, 0x4d, 0x10, 0x48, 0x83, 0xf9, 0x02, 0x73, 0x1f, 0x48,
         0x8b, 0x55, 0x18, 0x48, 0x0b, 0x75, 0x20, 0x48, 0x0b, 0x55, 0x28,
         0x75, 0x11, 0x48, 0x8d, 0x05, 0x0d, 0x00, 0x00, 0x00, 0x48, 0x63,
         0x0c, 0x88, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 40, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 38}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 41,
             .error_label = 41,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xe, EVM block 0x0: jump table sequence: expected `or "
        "rdx` with limb 2 of the word");
}

TEST(VerifierDeathTest, rejects_word_with_index)
{
    // mov rcx, qword ptr [rbp + rbx + 0x10]; cmp rcx, 2; jnb error;
    // mov rdx, qword ptr [rbp + 0x18]; or rdx, qword ptr [rbp + 0x20];
    // or rdx, qword ptr [rbp + 0x28]; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + rcx*4]; add rax, rcx; jmp rax;
    // jumpdest: ret; error: ret
    CodeWithTable<44, 2> const image{
        {0x48, 0x8b, 0x4c, 0x1d, 0x10, 0x48, 0x83, 0xf9, 0x02, 0x73, 0x1f,
         0x48, 0x8b, 0x55, 0x18, 0x48, 0x0b, 0x55, 0x20, 0x48, 0x0b, 0x55,
         0x28, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0c, 0x00, 0x00, 0x00, 0x48,
         0x63, 0x0c, 0x88, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x90},
        {-2, -3}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 41, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 39}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 42,
             .error_label = 42,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x0, EVM block 0x0: jump table sequence: expected `mov "
        "rcx, qword ptr \\[rbp \\+ d\\]` or `\\[rsp \\+ d\\]`");
}

TEST(VerifierDeathTest, rejects_word_with_fs_segment)
{
    // mov rcx, qword ptr fs:[rbp + 0x10]; cmp rcx, 2; jnb error;
    // mov rdx, qword ptr [rbp + 0x18]; or rdx, qword ptr [rbp + 0x20];
    // or rdx, qword ptr [rbp + 0x28]; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + rcx*4]; add rax, rcx; jmp rax;
    // jumpdest: ret; error: ret
    CodeWithTable<44, 2> const image{
        {0x64, 0x48, 0x8b, 0x4d, 0x10, 0x48, 0x83, 0xf9, 0x02, 0x73, 0x1f,
         0x48, 0x8b, 0x55, 0x18, 0x48, 0x0b, 0x55, 0x20, 0x48, 0x0b, 0x55,
         0x28, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0c, 0x00, 0x00, 0x00, 0x48,
         0x63, 0x0c, 0x88, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x90},
        {-2, -3}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 41, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 39}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 42,
             .error_label = 42,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x0, EVM block 0x0: jump table sequence: expected `mov "
        "rcx, qword ptr \\[rbp \\+ d\\]` or `\\[rsp \\+ d\\]`");
}

TEST(VerifierDeathTest, rejects_lea_not_to_jump_table)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table + 4]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0f, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xe, EVM block 0x0: jump table sequence: expected `lea "
        "rax` of the jump table's address");
}

TEST(VerifierDeathTest, rejects_32_bit_lea)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea eax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x18, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x10, 0x8d, 0x05, 0x0c, 0x00, 0x00, 0x00, 0x4a, 0x63,
         0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x90},
        {-2, -3}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 29, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 27}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 30,
             .error_label = 30,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xe, EVM block 0x0: jump table sequence: expected `lea "
        "rax` of the jump table's address");
}

TEST(VerifierDeathTest, rejects_mov_in_place_of_lea)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // mov rax, qword ptr [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8b, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xe, EVM block 0x0: jump table sequence: expected `lea "
        "rax` of the jump table's address");
}

TEST(VerifierDeathTest, rejects_lea_from_register_base)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rbx + 0x10]; movsxd rcx, dword ptr [rax + r12*4]; add rax, rcx;
    // jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x16, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x0e, 0x48, 0x8d, 0x43, 0x10, 0x4a, 0x63, 0x0c, 0xa0,
         0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x0f, 0x1f, 0x00},
        {-4, -5}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 27, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 25}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 28,
             .error_label = 28,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xe, EVM block 0x0: jump table sequence: expected `lea "
        "rax` of the jump table's address");
}

TEST(VerifierDeathTest, rejects_lea_with_address_size_prefix)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [eip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<36, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x1a, 0x4d, 0x09, 0xf5,
         0x4d, 0x09, 0xfd, 0x75, 0x12, 0x67, 0x48, 0x8d, 0x05,
         0x0e, 0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0xa0, 0x48,
         0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x0f, 0x1f, 0x00},
        {-4, -5}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 31, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 29}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 32,
             .error_label = 32,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xe, EVM block 0x0: jump table sequence: expected `lea "
        "rax` of the jump table's address");
}

TEST(VerifierDeathTest, rejects_entry_load_into_other_register)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rdx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x14, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x15, EVM block 0x0: jump table sequence: expected "
        "`movsxd rcx` of the entry at index r12");
}

TEST(VerifierDeathTest, rejects_entry_load_with_other_index)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r13*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa8, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x15, EVM block 0x0: jump table sequence: expected "
        "`movsxd rcx` of the entry at index r12");
}

TEST(VerifierDeathTest, rejects_entry_load_with_scale_8)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*8];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xe0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x15, EVM block 0x0: jump table sequence: expected "
        "`movsxd rcx` of the entry at index r12");
}

TEST(VerifierDeathTest, rejects_entry_load_from_other_base)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rdx + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa2, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x15, EVM block 0x0: jump table sequence: expected "
        "`movsxd rcx` of the entry at index r12");
}

TEST(VerifierDeathTest, rejects_entry_load_with_displacement)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4 + 4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<36, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x1a, 0x4d, 0x09, 0xf5,
         0x4d, 0x09, 0xfd, 0x75, 0x12, 0x48, 0x8d, 0x05, 0x0f,
         0x00, 0x00, 0x00, 0x4a, 0x63, 0x4c, 0xa0, 0x04, 0x48,
         0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x0f, 0x1f, 0x00},
        {-4, -5}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 31, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 29}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 32,
             .error_label = 32,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x15, EVM block 0x0: jump table sequence: expected "
        "`movsxd rcx` of the entry at index r12");
}

TEST(VerifierDeathTest, rejects_entry_load_with_fs_segment)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr fs:[rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<36, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x1a, 0x4d, 0x09, 0xf5,
         0x4d, 0x09, 0xfd, 0x75, 0x12, 0x48, 0x8d, 0x05, 0x0f,
         0x00, 0x00, 0x00, 0x64, 0x4a, 0x63, 0x0c, 0xa0, 0x48,
         0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x0f, 0x1f, 0x00},
        {-4, -5}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 31, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 29}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 32,
             .error_label = 32,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x15, EVM block 0x0: jump table sequence: expected "
        "`movsxd rcx` of the entry at index r12");
}

TEST(VerifierDeathTest, rejects_entry_load_with_address_size_prefix)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [eax + r12d*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<36, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x1a, 0x4d, 0x09, 0xf5,
         0x4d, 0x09, 0xfd, 0x75, 0x12, 0x48, 0x8d, 0x05, 0x0f,
         0x00, 0x00, 0x00, 0x67, 0x4a, 0x63, 0x0c, 0xa0, 0x48,
         0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x0f, 0x1f, 0x00},
        {-4, -5}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 31, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 29}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 32,
             .error_label = 32,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x15, EVM block 0x0: jump table sequence: expected "
        "`movsxd rcx` of the entry at index r12");
}

TEST(VerifierDeathTest, rejects_float_conversion_in_place_of_entry_load)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; cvttss2si rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<36, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x1b, 0x4d, 0x09, 0xf5,
         0x4d, 0x09, 0xfd, 0x75, 0x13, 0x48, 0x8d, 0x05, 0x0f,
         0x00, 0x00, 0x00, 0xf3, 0x4a, 0x0f, 0x2c, 0x0c, 0xa0,
         0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 32, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 30}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 33,
             .error_label = 33,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x15, EVM block 0x0: jump table sequence: expected "
        "`movsxd rcx` of the entry at index r12");
}

TEST(VerifierDeathTest, rejects_zero_extending_entry_load)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; mov ecx, dword ptr [rax + r12*4]; add rax, rcx;
    // jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x42,
         0x8b, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x15, EVM block 0x0: jump table sequence: expected "
        "`movsxd rcx` of the entry at index r12");
}

TEST(VerifierDeathTest, rejects_32_bit_entry_add)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add eax, ecx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x18, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x10, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x90},
        {-2, -3}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 29, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 27}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 30,
             .error_label = 30,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x19, EVM block 0x0: jump table sequence: expected `add "
        "rax, rcx`");
}

TEST(VerifierDeathTest, rejects_add_of_other_register)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rdx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xd0, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x19, EVM block 0x0: jump table sequence: expected `add "
        "rax, rcx`");
}

TEST(VerifierDeathTest, rejects_entry_add_into_other_register)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rdx, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xca, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x19, EVM block 0x0: jump table sequence: expected `add "
        "rax, rcx`");
}

TEST(VerifierDeathTest, rejects_sub_in_place_of_entry_add)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // sub rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x29, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x19, EVM block 0x0: jump table sequence: expected `add "
        "rax, rcx`");
}

TEST(VerifierDeathTest, rejects_indirect_jump_through_rcx)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rcx; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe1, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x1c, EVM block 0x0: jump table sequence: expected `jmp "
        "rax` at the recorded indirect jump");
}

TEST(VerifierDeathTest, rejects_indirect_jump_through_r8)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp r8; jumpdest: ret; error: ret
    CodeWithTable<36, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x1a, 0x4d, 0x09, 0xf5,
         0x4d, 0x09, 0xfd, 0x75, 0x12, 0x48, 0x8d, 0x05, 0x0f,
         0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0xa0, 0x48, 0x01,
         0xc8, 0x41, 0xff, 0xe0, 0xc3, 0xc3, 0x0f, 0x1f, 0x00},
        {-4, -5}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 31, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 32,
             .error_label = 32,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x1c, EVM block 0x0: jump table sequence: expected `jmp "
        "rax` at the recorded indirect jump");
}

TEST(VerifierDeathTest, rejects_operand_size_prefix_indirect_jump)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp ax; jumpdest: ret; error: ret
    CodeWithTable<36, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x1a, 0x4d, 0x09, 0xf5,
         0x4d, 0x09, 0xfd, 0x75, 0x12, 0x48, 0x8d, 0x05, 0x0f,
         0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0xa0, 0x48, 0x01,
         0xc8, 0x66, 0xff, 0xe0, 0xc3, 0xc3, 0x0f, 0x1f, 0x00},
        {-4, -5}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 31, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 32,
             .error_label = 32,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x1c, EVM block 0x0: jump table sequence: expected `jmp "
        "rax` at the recorded indirect jump");
}

TEST(VerifierDeathTest, rejects_branch_into_jump_table_sequence)
{
    // jz to the jnb; cmp r12, 2; jnb error; or r13, r14; or r13, r15;
    // jnz error; lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<36, 2> const image{
        {0x74, 0x04, 0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d,
         0x09, 0xf5, 0x4d, 0x09, 0xfd, 0x75, 0x11, 0x48, 0x8d,
         0x05, 0x0d, 0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0xa0,
         0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 32, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 2, .jump = 30}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 33,
             .error_label = 33,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x0, EVM block 0x0: branch to 0x6, inside the jump "
        "table sequence at 0x2");
}

TEST(VerifierDeathTest, rejects_branch_to_jump_table_lea)
{
    // jz to the lea; cmp r12, 2; jnb error; or r13, r14; or r13, r15;
    // jnz error; lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<36, 2> const image{
        {0x74, 0x0e, 0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d,
         0x09, 0xf5, 0x4d, 0x09, 0xfd, 0x75, 0x11, 0x48, 0x8d,
         0x05, 0x0d, 0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0xa0,
         0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 32, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 2, .jump = 30}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 33,
             .error_label = 33,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x0, EVM block 0x0: branch to 0x10, inside the jump "
        "table sequence at 0x2");
}

TEST(VerifierDeathTest, rejects_branch_to_jump_table_entry_load)
{
    // jz to the movsxd; cmp r12, 2; jnb error; or r13, r14; or r13, r15;
    // jnz error; lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<36, 2> const image{
        {0x74, 0x15, 0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d,
         0x09, 0xf5, 0x4d, 0x09, 0xfd, 0x75, 0x11, 0x48, 0x8d,
         0x05, 0x0d, 0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0xa0,
         0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 32, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 2, .jump = 30}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 33,
             .error_label = 33,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x0, EVM block 0x0: branch to 0x17, inside the jump "
        "table sequence at 0x2");
}

TEST(VerifierDeathTest, rejects_branch_to_indirect_jump)
{
    // jz to the jmp; cmp r12, 2; jnb error; or r13, r14; or r13, r15;
    // jnz error; lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<36, 2> const image{
        {0x74, 0x1c, 0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d,
         0x09, 0xf5, 0x4d, 0x09, 0xfd, 0x75, 0x11, 0x48, 0x8d,
         0x05, 0x0d, 0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0xa0,
         0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0x66, 0x90},
        {-3, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 32, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 2, .jump = 30}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 33,
             .error_label = 33,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x0, EVM block 0x0: branch to 0x1e, inside the jump "
        "table sequence at 0x2");
}

TEST(VerifierDeathTest, rejects_branch_into_second_of_two_jump_table_sequences)
{
    // cmp r12, 3; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jz to the second lea; cmp r8, 3; jnb error;
    // or r9, r10; or r9, r11; jnz error; lea rax, [rip + table];
    // movsxd rcx, dword ptr [rax + r8*4]; add rax, rcx; jmp rax; jumpdest: ret;
    // error: ret
    CodeWithTable<64, 3> const image{
        {0x49, 0x83, 0xfc, 0x03, 0x73, 0x39, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x31, 0x48, 0x8d, 0x05, 0x2b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0x74, 0x0e, 0x49,
         0x83, 0xf8, 0x03, 0x73, 0x19, 0x4d, 0x09, 0xd1, 0x4d, 0x09, 0xd9,
         0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a, 0x63,
         0x0c, 0x80, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -1, -2}};
    std::array<VerifierBlock, 3> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1},
         {.native_offset = 62, .evm_offset = 2, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 2> const jumps{
        {{.start = 0, .jump = 28}, {.start = 32, .jump = 60}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 63,
             .error_label = 63,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x1e, EVM block 0x1: branch to 0x2e, inside the jump "
        "table sequence at 0x20");
}

TEST(VerifierDeathTest, rejects_handler_resuming_inside_jump_table_sequence)
{
    // jl to the handler; cmp r12, 2; jnb error; or r13, r14; or r13, r15;
    // jnz error; lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret; handler: nop;
    // jmp back to the lea
    CodeWithTable<40, 2> const image{
        {0x7c, 0x20, 0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09,
         0xf5, 0x4d, 0x09, 0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x11,
         0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8,
         0xff, 0xe0, 0xc3, 0xc3, 0x90, 0xeb, 0xeb, 0x0f, 0x1f, 0x00},
        {-7, -8}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 32, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierHandler, 1> const handlers{
        {{.entry = 34, .jump = 35, .resume = 16}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 2, .jump = 30}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 33,
             .error_label = 33,
             .handlers = handlers,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0x23, after the last block: branch to 0x10, inside the "
        "jump table sequence at 0x2");
}

TEST(VerifierDeathTest, rejects_jump_dest_entry_to_error_label)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -1}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xe, EVM block 0x0: jump table entry 0x1 targets 0x1f, "
        "expected 0x1e");
}

TEST(VerifierDeathTest, rejects_entry_to_non_jump_dest_block)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; plain: ret; error: ret
    CodeWithTable<36, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x1a, 0x4d, 0x09, 0xf5,
         0x4d, 0x09, 0xfd, 0x75, 0x12, 0x48, 0x8d, 0x05, 0x0f,
         0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0xa0, 0x48, 0x01,
         0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0xc3, 0x0f, 0x1f, 0x00},
        {-4, -5}};
    std::array<VerifierBlock, 3> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true},
         {.native_offset = 31, .evm_offset = 2}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 32,
             .error_label = 32,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xe, EVM block 0x0: jump table entry 0x1 targets 0x1f, "
        "expected 0x1e");
}

TEST(VerifierDeathTest, rejects_shifted_jump_table)
{
    // cmp r12, 3; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jd_a: ret; jd_b: ret; error: ret
    CodeWithTable<36, 3> const image{
        {0x49, 0x83, 0xfc, 0x03, 0x73, 0x1a, 0x4d, 0x09, 0xf5,
         0x4d, 0x09, 0xfd, 0x75, 0x12, 0x48, 0x8d, 0x05, 0x0f,
         0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0xa0, 0x48, 0x01,
         0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0xc3, 0x0f, 0x1f, 0x00},
        {-6, -5, -4}};
    std::array<VerifierBlock, 3> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true},
         {.native_offset = 31, .evm_offset = 2, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 32,
             .error_label = 32,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xe, EVM block 0x0: jump table entry 0x0 targets 0x1e, "
        "expected 0x20");
}

TEST(VerifierDeathTest, rejects_jump_table_entry_inside_block)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -18}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xe, EVM block 0x0: jump table entry 0x1 targets 0xe, "
        "expected 0x1e");
}

TEST(VerifierDeathTest, rejects_jump_table_entry_to_epilogue)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret; epilogue: ret
    CodeWithTable<36, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5,
         0x4d, 0x09, 0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0f,
         0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0xa0, 0x48, 0x01,
         0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0xc3, 0x0f, 0x1f, 0x00},
        {-5, -4}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .epilogue = 32,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xe, EVM block 0x0: jump table entry 0x1 targets 0x20, "
        "expected 0x1e");
}

TEST(VerifierDeathTest, rejects_non_jump_dest_entry_not_to_error_label)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-2, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xe, EVM block 0x0: jump table entry 0x0 targets 0x1e, "
        "expected 0x1f");
}

TEST(VerifierDeathTest, rejects_jump_table_before_code)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    struct
    {
        std::array<int32_t, 2> table;
        std::array<uint8_t, 32> code;
    } const image{{39, 38}, {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09,
                             0xf5, 0x4d, 0x09, 0xfd, 0x75, 0x11, 0x48, 0x8d,
                             0x05, 0xe3, 0xff, 0xff, 0xff, 0x4a, 0x63, 0x0c,
                             0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3}};

    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xe, EVM block 0x0: jump table at 0x[0-9a-f]+ is not "
        "after the code");
}

TEST(VerifierDeathTest, rejects_jump_dest_block_past_jump_table)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -1}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 2, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 31,
             .error_label = 31,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xe, EVM block 0x0: JUMPDEST block 0x2 is past the end "
        "of the jump table");
}

TEST(VerifierDeathTest, rejects_jump_dest_block_after_last_block)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; epilogue: ret; error: ret
    CodeWithTable<32, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x19, 0x4d, 0x09, 0xf5, 0x4d, 0x09,
         0xfd, 0x75, 0x11, 0x48, 0x8d, 0x05, 0x0b, 0x00, 0x00, 0x00, 0x4a,
         0x63, 0x0c, 0xa0, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3},
        {-1, -2}};
    std::array<VerifierBlock, 2> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 30,
             .error_label = 31,
             .epilogue = 30,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "native offset 0xe, EVM block 0x0: JUMPDEST block 0x1 recorded at "
        "0x1e, after the last block");
}

TEST(VerifierDeathTest, rejects_jump_dest_recorded_twice)
{
    // cmp r12, 2; jnb error; or r13, r14; or r13, r15; jnz error;
    // lea rax, [rip + table]; movsxd rcx, dword ptr [rax + r12*4];
    // add rax, rcx; jmp rax; jumpdest: ret; jd_b: ret; error: ret
    CodeWithTable<36, 2> const image{
        {0x49, 0x83, 0xfc, 0x02, 0x73, 0x1a, 0x4d, 0x09, 0xf5,
         0x4d, 0x09, 0xfd, 0x75, 0x12, 0x48, 0x8d, 0x05, 0x0f,
         0x00, 0x00, 0x00, 0x4a, 0x63, 0x0c, 0xa0, 0x48, 0x01,
         0xc8, 0xff, 0xe0, 0xc3, 0xc3, 0xc3, 0x0f, 0x1f, 0x00},
        {-4, -6}};
    std::array<VerifierBlock, 3> const blocks{
        {{.native_offset = 0, .evm_offset = 0},
         {.native_offset = 30, .evm_offset = 1, .is_jump_dest = true},
         {.native_offset = 31, .evm_offset = 1, .is_jump_dest = true}}};
    std::array<VerifierIndirectJump, 1> const jumps{{{.start = 0, .jump = 28}}};
    EXPECT_DEATH(
        verify_native_code(
            {.code = image.code,
             .blocks = blocks,
             .blocks_end = 32,
             .error_label = 32,
             .indirect_jumps = jumps,
             .jump_table = image.table}),
        "JUMPDEST block 0x1 recorded twice");
}

TEST(Verifier, accepts_compiled_jump_from_stack)
{
    // The destination is an input stack word, so the jump reads it from memory.
    auto const ir =
        basic_blocks::BasicBlocksIR::unsafe_from({JUMP, JUMPDEST, STOP});
    auto const native =
        compile_basic_blocks<EvmTraits<EvmRevision::LatestStable>>(
            std::make_shared<asmjit::JitRuntime>(), ir);
    EXPECT_NE(native->entrypoint(), nullptr);
}

TEST(Verifier, accepts_compiled_jump_from_register)
{
    // The destination is computed, so the jump reads it from registers.
    auto const ir = basic_blocks::BasicBlocksIR::unsafe_from(
        {PUSH1, 0, CALLDATALOAD, PUSH1, 1, ADD, JUMP, JUMPDEST, STOP});
    auto const native =
        compile_basic_blocks<EvmTraits<EvmRevision::LatestStable>>(
            std::make_shared<asmjit::JitRuntime>(), ir);
    EXPECT_NE(native->entrypoint(), nullptr);
}

TEST(Verifier, accepts_compiled_jumpi)
{
    // The condition isn't a literal, so the JUMPI's negated branch lands after
    // `jmp rax`.
    auto const ir = basic_blocks::BasicBlocksIR::unsafe_from(
        {CALLDATASIZE, PUSH0, CALLDATALOAD, JUMPI, JUMPDEST, STOP});
    auto const native =
        compile_basic_blocks<EvmTraits<EvmRevision::LatestStable>>(
            std::make_shared<asmjit::JitRuntime>(), ir);
    EXPECT_NE(native->entrypoint(), nullptr);
}
