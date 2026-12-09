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

#include <category/core/address.hpp>
#include <category/core/int.hpp>
#include <category/core/runtime/uint256.hpp>
#include <category/vm/compiler/ir/basic_blocks.hpp>
#include <category/vm/compiler/ir/x86.hpp>
#include <category/vm/compiler/ir/x86/emitter.hpp>
#include <category/vm/compiler/ir/x86/types.hpp>
#include <category/vm/compiler/ir/x86/virtual_stack.hpp>
#include <category/vm/compiler/types.hpp>
#include <category/vm/evm/opcodes.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/evm/tx_context.hpp>
#include <category/vm/interpreter/intercode.hpp>
#include <category/vm/runtime/allocator.hpp>
#include <category/vm/runtime/math.hpp>
#include <category/vm/runtime/types.hpp>

#include <test/vm/utils/test_context.hpp>

#include "test_params.hpp"

#include <asmjit/core/error.h>
#include <asmjit/core/jit_runtime.h>

#include <gtest/gtest.h>

#include <unistd.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <functional>
#include <limits>
#include <memory>
#include <regex>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace runtime = monad::vm::runtime;
using namespace monad;
using namespace monad::vm;
using namespace monad::vm::compiler;
using namespace monad::vm::compiler::native;
using namespace monad::vm::interpreter;
using namespace monad::vm::runtime;

namespace
{
    static int test_emitter_ix = 0;

    std::string new_emitter_asm_log_path()
    {
        test_emitter_ix++;
        return std::string(std::format(
            "/tmp/monad_vm_test_logs/emitter_test_{}.s", test_emitter_ix));
    }

    struct TestEmitter : Emitter
    {

        std::string log_path_storage_;

        CompilerConfig
        add_asm_log_path(CompilerConfig c, std::string const log_path)
        {
            if (!c.asm_log_path &&
                monad::vm::test::params.dump_asm_on_failure) {
                c.asm_log_path = log_path.c_str();
            }
            return c;
        }

        // Default log path, used if c.asm_log_path is not set. The only reason
        // to have this constructor is so that the lifetime of the
        // new_emitter_asm_log_path extends to after the Emitter constructor.
        TestEmitter(
            asmjit::JitRuntime const &rt, code_size_t const bytecode_size,
            CompilerConfig const &c = {},
            std::string const &log_path = new_emitter_asm_log_path())
            : Emitter(rt, bytecode_size, add_asm_log_path(c, log_path))
            , log_path_storage_(log_path)
        {
        }

        // Override finish_contract to flush debug_logger_'s file handle
        entrypoint_t finish_contract(asmjit::JitRuntime &rt)
        {
            auto entrypoint = Emitter::finish_contract(rt);

            // Flush the debug logger in case the code segfaults before the
            // Emitter destructor is called.
            flush_debug_logger();
            if (monad::vm::test::params.dump_asm_on_failure) {
                std::cout << "See disassembly at:\n  " << log_path_storage_
                          << std::endl;
            }

            return entrypoint;
        }
    };

    Address max_address()
    {
        Address ret;
        std::memset(ret.bytes, -1, sizeof(ret.bytes) / sizeof(*ret.bytes));
        return ret;
    }

    bytes32_t max_bytes32()
    {
        bytes32_t ret;
        std::memset(ret.bytes, -1, sizeof(ret.bytes) / sizeof(*ret.bytes));
        return ret;
    }

    runtime::Result test_result()
    {
        runtime::Result ret;
        ret.status = static_cast<runtime::StatusCode>(
            std::numeric_limits<uint64_t>::max());
        memcpy(ret.offset, max_bytes32().bytes, 32);
        memcpy(ret.size, max_bytes32().bytes, 32);
        return ret;
    }

    monad::vm::test::TestContext test_context(
        TxContext const *const tx_context,
        int64_t const gas_remaining = (uint64_t{1} << 63) - 1)
    {
        return monad::vm::test::TestContext{[&](auto &x) {
            x.gas_remaining = gas_remaining;
            x.env.recipient = max_address();
            x.env.sender = max_address();
            x.env.value = max_bytes32();
            x.env.create2_salt = max_bytes32();
            x.env.tx_context = tx_context;
            x.result = test_result();
        }};
    }

    auto test_stack_memory()
    {
        return EvmStackAllocator{0}.allocate();
    }

    std::vector<Emitter::LocationType> const all_locations = {
        Emitter::LocationType::Literal,
        Emitter::LocationType::AvxReg,
        Emitter::LocationType::GeneralReg,
        Emitter::LocationType::StackOffset};

    void mov_literal_to_location_type(
        Emitter &emit, int32_t const stack_index,
        Emitter::LocationType const loc)
    {
        StackElem *spill;
        Stack &stack = emit.get_stack();
        auto elem = stack.get(stack_index);
        ASSERT_TRUE(
            elem->literal() && !elem->stack_offset() && !elem->avx_reg() &&
            !elem->general_reg());
        switch (loc) {
        case Emitter::LocationType::AvxReg:
            emit.mov_stack_index_to_avx_reg(stack_index);
            stack.spill_literal(elem);
            ASSERT_TRUE(
                elem->avx_reg() && !elem->stack_offset() && !elem->literal() &&
                !elem->general_reg());
            break;
        case Emitter::LocationType::GeneralReg:
            emit.mov_stack_index_to_general_reg(stack_index);
            stack.spill_literal(elem);
            ASSERT_TRUE(
                elem->general_reg() && !elem->stack_offset() &&
                !elem->literal() && !elem->avx_reg());
            break;
        case Emitter::LocationType::StackOffset:
            emit.mov_stack_index_to_stack_offset(stack_index);
            stack.spill_literal(elem);
            ASSERT_TRUE(elem->avx_reg().has_value());
            spill = stack.spill_avx_reg(elem);
            ASSERT_EQ(spill, nullptr);
            ASSERT_TRUE(
                elem->stack_offset() && !elem->general_reg() &&
                !elem->literal() && !elem->avx_reg());
            break;
        case Emitter::LocationType::Literal:
            break;
        }
    }

    void copy_stack_offset_to_location_type(
        Emitter &emit, int32_t const stack_index,
        Emitter::LocationType const loc)
    {
        Stack &stack = emit.get_stack();
        auto elem = stack.get(stack_index);
        ASSERT_TRUE(
            elem->stack_offset() && !elem->general_reg() && !elem->avx_reg() &&
            !elem->literal());
        switch (loc) {
        case Emitter::LocationType::AvxReg:
            emit.mov_stack_index_to_avx_reg(stack_index);
            ASSERT_TRUE(
                elem->avx_reg() && elem->stack_offset() && !elem->literal() &&
                !elem->general_reg());
            break;
        case Emitter::LocationType::GeneralReg:
            emit.mov_stack_index_to_general_reg(stack_index);
            ASSERT_TRUE(
                elem->general_reg() && elem->stack_offset() &&
                !elem->literal() && !elem->avx_reg());
            break;
        case Emitter::LocationType::StackOffset:
            break;
        case Emitter::LocationType::Literal:
            ASSERT_TRUE(false);
            break;
        }
    }

    using PureEmitterInstr = std::function<void(Emitter &)>;
    using PureEmitterInstrPtr = void (Emitter::*)();

    void pure_bin_instr_test_instance(
        asmjit::JitRuntime &rt, PureEmitterInstr const instr,
        uint256_t const &left, Emitter::LocationType const left_loc,
        uint256_t const &right, Emitter::LocationType const right_loc,
        uint256_t const &result, basic_blocks::BasicBlocksIR const &ir,
        bool const dup)
    {
#if 0
        if (left_loc != Emitter::LocationType::Literal || right_loc != Emitter::LocationType::AvxReg || dup) {
            return;
        }
#endif
#if 0
        std::cout <<
            std::format("LEFT {} : {}  and  RIGHT {} : {}",
                    left, Emitter::location_type_to_string(left_loc),
                    right, Emitter::location_type_to_string(right_loc)) << std::endl;
#endif

        TestEmitter emit{rt, ir.codesize};
        (void)emit.begin_new_block(ir.blocks()[0]);
        emit.push(right);
        if (dup) {
            emit.dup(1);
        }
        emit.push(left);
        if (dup) {
            emit.dup(1);
            emit.swap(2);
            emit.swap(1);
        }

        mov_literal_to_location_type(emit, 1 + 2 * dup, left_loc);
        mov_literal_to_location_type(emit, 2 * dup, right_loc);

        instr(emit);

        if (dup) {
            emit.swap(2);
            emit.swap(1);
            instr(emit);
        }
        else {
            emit.push(0);
        }
        emit.return_();

        entrypoint_t entry = emit.finish_contract(rt);
        TxContext tx_context{};
        auto ctx = test_context(&tx_context);
        auto const &ret = ctx->result;

        auto stack_memory = test_stack_memory();
        entry(&*ctx, stack_memory.get());

        ASSERT_EQ(ret.status, runtime::StatusCode::Success);
        if (dup) {
            ASSERT_EQ(load_le<uint256_t>(ret.offset), result)
                << std::format(
                       "Left operand: {} ({}), ",
                       left,
                       Emitter::location_type_to_string(left_loc))
                << std::format(
                       "Right operand: {} ({})",
                       right,
                       Emitter::location_type_to_string(right_loc));
        }
        else {
            ASSERT_EQ(load_le<uint256_t>(ret.offset), 0)
                << std::format(
                       "Left operand: {} ({}), ",
                       left,
                       Emitter::location_type_to_string(left_loc))
                << std::format(
                       "Right operand: {} ({})",
                       right,
                       Emitter::location_type_to_string(right_loc));
        }
        ASSERT_EQ(load_le<uint256_t>(ret.size), result)
            << std::format(
                   "Left operand: {} ({}), ",
                   left,
                   Emitter::location_type_to_string(left_loc))
            << std::format(
                   "Right operand: {} ({})",
                   right,
                   Emitter::location_type_to_string(right_loc));
    }

    template <Traits traits = EvmTraits<EvmRevision::LatestStable>>
    void pure_una_instr_test_instance(
        asmjit::JitRuntime &rt, PureEmitterInstr instr, uint256_t const &input,
        Emitter::LocationType loc, uint256_t const &result,
        basic_blocks::BasicBlocksIR const &ir, bool dup)
    {
#if 0
        if (loc != Emitter::LocationType::GeneralReg || dup) {
            return;
        }
#endif
#if 0
        std::cout <<
            std::format("INPUT {} : {} with dup = {}",
                    input, Emitter::location_type_to_string(loc), dup)
            << std::endl;
#endif

        TestEmitter emit{rt, ir.codesize};
        (void)emit.begin_new_block(ir.blocks()[0]);
        emit.push(input);
        if (dup) {
            emit.dup(1);
        }

        mov_literal_to_location_type(emit, dup, loc);

        instr(emit);

        if (dup) {
            emit.swap(1);
            instr(emit);
        }
        else {
            emit.push(0);
        }
        emit.return_();

        entrypoint_t entry = emit.finish_contract(rt);
        TxContext tx_context{};
        auto ctx = test_context(&tx_context);
        auto const &ret = ctx->result;

        auto stack_memory = test_stack_memory();
        entry(&*ctx, stack_memory.get());

        ASSERT_EQ(ret.status, runtime::StatusCode::Success);
        if (dup) {
            ASSERT_EQ(load_le<uint256_t>(ret.offset), result);
        }
        else {
            ASSERT_EQ(load_le<uint256_t>(ret.offset), 0);
        }
        ASSERT_EQ(load_le<uint256_t>(ret.size), result);
    }

    void pure_bin_instr_test(
        asmjit::JitRuntime &rt, EvmOpCode const opcode,
        PureEmitterInstr const instr, uint256_t const &left,
        uint256_t const &right, uint256_t const &result)
    {
        std::vector<uint8_t> bytecode1{PUSH0, PUSH0, opcode, PUSH0, RETURN};
        auto ir1 =
            basic_blocks::BasicBlocksIR::unsafe_from(std::move(bytecode1));
        for (auto left_loc : all_locations) {
            for (auto right_loc : all_locations) {
                pure_bin_instr_test_instance(
                    rt,
                    instr,
                    left,
                    left_loc,
                    right,
                    right_loc,
                    result,
                    ir1,
                    false);
            }
        }

        std::vector<uint8_t> bytecode2{
            PUSH0,
            PUSH0,
            DUP1,
            PUSH0,
            DUP1,
            SWAP2,
            SWAP1,
            opcode,
            POP,
            opcode,
            RETURN};
        auto ir2 =
            basic_blocks::BasicBlocksIR::unsafe_from(std::move(bytecode2));
        for (auto left_loc : all_locations) {
            for (auto right_loc : all_locations) {
                pure_bin_instr_test_instance(
                    rt,
                    instr,
                    left,
                    left_loc,
                    right,
                    right_loc,
                    result,
                    ir2,
                    true);
            }
        }
    }

    void dynamic_gas_bin_instr_test_instance(
        asmjit::JitRuntime &rt, PureEmitterInstr const instr,
        uint256_t const &left, Emitter::LocationType const left_loc,
        uint256_t const &right, Emitter::LocationType const right_loc,
        uint256_t const &expected_gas, basic_blocks::BasicBlocksIR const &ir)
    {
        TestEmitter emit{rt, ir.codesize};
        emit.checked_debug_comment("Block prologue:");
        (void)emit.begin_new_block(ir.blocks()[0]);
        emit.checked_debug_comment("Initial gas:");
        emit.gas(0);
        emit.checked_debug_comment("Place operands in their locations:");
        emit.push(right);
        emit.push(left);

        mov_literal_to_location_type(emit, 2, left_loc);
        mov_literal_to_location_type(emit, 1, right_loc);

        emit.checked_debug_comment("<Instruction>:");
        instr(emit);
        emit.swap(1); // result, start gas
        emit.checked_debug_comment("Final gas:");
        emit.gas(0); // result, start gas, gas
        emit.swap(1); // result, gas, start gas
        emit.sub(); // result, gas used (start gas - gas)

        emit.checked_debug_comment("Return:");
        emit.return_();

        entrypoint_t entry = emit.finish_contract(rt);
        TxContext tx_context{};
        auto ctx = test_context(&tx_context);
        auto const &ret = ctx->result;

        auto stack_memory = test_stack_memory();
        entry(&*ctx, stack_memory.get());

        ASSERT_EQ(ret.status, runtime::StatusCode::Success);
        ASSERT_EQ(load_le<uint256_t>(ret.offset), expected_gas)
            << std::format(
                   "Left operand: {} ({}), ",
                   left,
                   Emitter::location_type_to_string(left_loc))
            << std::format(
                   "Right operand: {} ({})",
                   right,
                   Emitter::location_type_to_string(right_loc));
    }

    void dynamic_gas_test(
        asmjit::JitRuntime &rt, EvmOpCode const opcode,
        PureEmitterInstr const instr, uint256_t const &left,
        uint256_t const &right, uint256_t const &expected_gas)
    {
        std::vector<uint8_t> bytecode1{
            GAS, PUSH0, PUSH0, opcode, SWAP1, GAS, SUB, RETURN};
        auto ir1 =
            basic_blocks::BasicBlocksIR::unsafe_from(std::move(bytecode1));
        for (auto left_loc : all_locations) {
            for (auto right_loc : all_locations) {
                dynamic_gas_bin_instr_test_instance(
                    rt,
                    instr,
                    left,
                    left_loc,
                    right,
                    right_loc,
                    expected_gas,
                    ir1);
            }
        }
    }

    void pure_bin_instr_test(
        asmjit::JitRuntime &rt, EvmOpCode const opcode,
        PureEmitterInstrPtr instr, uint256_t const &left,
        uint256_t const &right, uint256_t const &result)
    {
        pure_bin_instr_test(
            rt, opcode, [&](Emitter &e) { (e.*instr)(); }, left, right, result);
    }

    template <Traits traits = EvmTraits<EvmRevision::LatestStable>>
    void pure_una_instr_test(
        asmjit::JitRuntime &rt, EvmOpCode opcode, PureEmitterInstr instr,
        uint256_t const &input, uint256_t const &result)
    {
        std::vector<uint8_t> bytecode1{PUSH0, opcode, PUSH0, RETURN};
        auto ir1 = basic_blocks::BasicBlocksIR::unsafe_from<traits>(
            std::move(bytecode1));
        for (auto loc : all_locations) {
            pure_una_instr_test_instance<traits>(
                rt, instr, input, loc, result, ir1, false);
        }

        std::vector<uint8_t> bytecode2{
            PUSH0, DUP1, opcode, SWAP1, opcode, RETURN};
        auto ir2 = basic_blocks::BasicBlocksIR::unsafe_from<traits>(
            std::move(bytecode2));
        for (auto loc : all_locations) {
            pure_una_instr_test_instance<traits>(
                rt, instr, input, loc, result, ir1, true);
        }
    }

    void pure_una_instr_test(
        asmjit::JitRuntime &rt, EvmOpCode const opcode,
        PureEmitterInstrPtr instr, uint256_t const &input,
        uint256_t const &result)
    {
        pure_una_instr_test(
            rt, opcode, [&](Emitter &e) { (e.*instr)(); }, input, result);
    }

    void jump_test(
        Emitter::LocationType const loc1, Emitter::LocationType const loc2,
        Emitter::LocationType const loc_dest, bool const swap)
    {
#if 0
        if (swap || loc1 != Emitter::LocationType::Literal || loc2 != Emitter::LocationType::AvxReg || loc_dest != Emitter::LocationType::Literal) {
            return;
        }
#endif
#if 0
        std::cout <<
            std::format("LOC1 {}  and  LOC2 {}  and  LOC_DEST {}",
                    Emitter::location_type_to_string(loc1),
                    Emitter::location_type_to_string(loc2),
                    Emitter::location_type_to_string(loc_dest)) << std::endl;
#endif

        auto ir =
            swap ? basic_blocks::BasicBlocksIR::unsafe_from(
                       {PUSH0, PUSH0, PUSH0, SWAP1, JUMP, JUMPDEST, RETURN})
                 : basic_blocks::BasicBlocksIR::unsafe_from(
                       {PUSH0, PUSH0, PUSH0, JUMP, JUMPDEST, RETURN});

        asmjit::JitRuntime rt;
        TestEmitter emit{rt, ir.codesize};

        for (auto const &[k, _] : ir.jump_dests()) {
            emit.add_jump_dest(k);
        }

        (void)emit.begin_new_block(ir.blocks()[0]);
        emit.push(1);
        mov_literal_to_location_type(emit, 0, loc1);
        if (swap) {
            emit.push(5);
            mov_literal_to_location_type(emit, 1, loc_dest);
            emit.push(2);
            mov_literal_to_location_type(emit, 2, loc2);
            emit.swap(1);
        }
        else {
            emit.push(2);
            mov_literal_to_location_type(emit, 1, loc2);
            emit.push(4);
            mov_literal_to_location_type(emit, 2, loc_dest);
        }
        emit.jump();
        (void)emit.begin_new_block(ir.blocks()[1]);
        emit.return_();

        entrypoint_t entry = emit.finish_contract(rt);
        TxContext tx_context{};
        auto ctx = test_context(&tx_context);
        auto const &ret = ctx->result;

        auto stack_memory = test_stack_memory();
        entry(&*ctx, stack_memory.get());

        ASSERT_EQ(load_le<uint256_t>(ret.offset), 2);
        ASSERT_EQ(load_le<uint256_t>(ret.size), 1);
    }

    basic_blocks::BasicBlocksIR get_jumpi_ir(
        bool const deferred_comparison, bool const swap, bool const dup,
        bool const jumpdest_fallthrough)
    {
        std::vector<uint8_t> bytecode;
        if (deferred_comparison && swap) {
            if (dup) {
                bytecode = {PUSH0, PUSH0, DUP2, ISZERO, DUP2, SWAP2, JUMPI};
            }
            else {
                bytecode = {PUSH0, PUSH0, PUSH0, ISZERO, PUSH0, SWAP2, JUMPI};
            }
        }
        else if (deferred_comparison) {
            if (dup) {
                bytecode = {PUSH0, PUSH0, DUP2, ISZERO, DUP2, JUMPI};
            }
            else {
                bytecode = {PUSH0, PUSH0, PUSH0, ISZERO, PUSH0, JUMPI};
            }
        }
        else if (swap) {
            if (dup) {
                bytecode = {PUSH0, PUSH0, DUP2, DUP2, SWAP2, JUMPI};
            }
            else {
                bytecode = {PUSH0, PUSH0, PUSH0, PUSH0, SWAP2, JUMPI};
            }
        }
        else if (dup) {
            bytecode = {PUSH0, PUSH0, DUP2, DUP2, JUMPI};
        }
        else {
            bytecode = {PUSH0, PUSH0, PUSH0, PUSH0, JUMPI};
        }

        if (jumpdest_fallthrough) {
            bytecode.push_back(JUMPDEST);
        }

        bytecode.push_back(RETURN);
        bytecode.push_back(JUMPDEST);
        bytecode.push_back(REVERT);

        return basic_blocks::BasicBlocksIR::unsafe_from(std::move(bytecode));
    }

    void jumpi_test(
        asmjit::JitRuntime &rt, Emitter::LocationType const loc1,
        Emitter::LocationType const loc2, Emitter::LocationType const loc_cond,
        Emitter::LocationType const loc_dest, bool const take_jump,
        bool const deferred_comparison, bool const swap, bool const dup,
        bool const jumpdest_fallthrough)
    {
#if 0
        if (!take_jump || deferred_comparison || swap || dup || !jumpdest_fallthrough || loc1 != Emitter::LocationType::GeneralReg || loc2 != Emitter::LocationType::GeneralReg || loc_cond != Emitter::LocationType::GeneralReg || loc_dest != Emitter::LocationType::StackOffset) {
            return;
        }
        std::cout <<
            std::format("LOC1 {}  and  LOC2 {}  and  LOC_COND {}  and  LOC_DEST {} and take_jump {} and deferred_comparison {} and swap {} and dup {}",
                    Emitter::location_type_to_string(loc1),
                    Emitter::location_type_to_string(loc2),
                    Emitter::location_type_to_string(loc_cond),
                    Emitter::location_type_to_string(loc_dest),
                    take_jump,
                    deferred_comparison,
                    swap,
                    dup) << std::endl;
#endif

        auto ir =
            get_jumpi_ir(deferred_comparison, swap, dup, jumpdest_fallthrough);

        TestEmitter emit{rt, ir.codesize};

        for (auto const &[k, _] : ir.jump_dests()) {
            emit.add_jump_dest(k);
        }

        uint256_t const cond = (take_jump + deferred_comparison) & 1;
        uint256_t const dest =
            6 + swap + deferred_comparison + jumpdest_fallthrough;

        (void)emit.begin_new_block(ir.blocks()[0]);

        emit.push(cond);
        if (dup) {
            mov_literal_to_location_type(emit, 0, loc_cond);
        }
        else {
            mov_literal_to_location_type(emit, 0, loc1);
        }
        emit.push(dest);
        if (swap || dup) {
            mov_literal_to_location_type(emit, 1, loc_dest);
        }
        else {
            mov_literal_to_location_type(emit, 1, loc2);
        }
        if (dup) {
            emit.dup(2);
        }
        else {
            emit.push(cond);
            mov_literal_to_location_type(emit, 2, loc_cond);
        }
        if (deferred_comparison) {
            emit.iszero();
        }
        if (dup) {
            emit.dup(2);
        }
        else {
            emit.push(dest);
            if (swap) {
                mov_literal_to_location_type(emit, 3, loc2);
            }
            else {
                mov_literal_to_location_type(emit, 3, loc_dest);
            }
        }
        if (swap) {
            emit.swap(2);
        }
        emit.jumpi(ir.blocks()[1]);

        (void)emit.begin_new_block(ir.blocks()[1]);
        emit.return_();

        (void)emit.begin_new_block(ir.blocks()[2]);
        emit.revert();

        entrypoint_t entry = emit.finish_contract(rt);
        TxContext tx_context{};
        auto ctx = test_context(&tx_context);
        auto const &ret = ctx->result;

        auto stack_memory = test_stack_memory();
        entry(&*ctx, stack_memory.get());

        if (take_jump) {
            ASSERT_EQ(ret.status, runtime::StatusCode::Revert);
        }
        else {
            ASSERT_EQ(ret.status, runtime::StatusCode::Success);
        }
        ASSERT_EQ(load_le<uint256_t>(ret.offset), dest);
        ASSERT_EQ(load_le<uint256_t>(ret.size), cond);
    }

    void block_epilogue_test(
        Emitter::LocationType const loc1, Emitter::LocationType const loc2,
        Emitter::LocationType const loc3, Emitter::LocationType const loc4,
        Emitter::LocationType const loc5)
    {
#if 0
        if (loc1 != Emitter::LocationType::StackOffset || loc2 != Emitter::LocationType::StackOffset || loc3 != Emitter::LocationType::StackOffset || loc4 != Emitter::LocationType::StackOffset || loc5 != Emitter::LocationType::StackOffset) {
            return;
        }
#endif
#if 0
        std::cout <<
            std::format("LOC1 {}  and  LOC2 {}  and  LOC3 {}  and  LOC4 {}  and  LOC5 {}",
                    Emitter::location_type_to_string(loc1),
                    Emitter::location_type_to_string(loc2),
                    Emitter::location_type_to_string(loc3),
                    Emitter::location_type_to_string(loc4),
                    Emitter::location_type_to_string(loc5)) << std::endl;
#endif

        auto ir = basic_blocks::BasicBlocksIR::unsafe_from(
            {PUSH0,
             PUSH0,
             JUMPDEST,
             PUSH0,
             SWAP2,
             SWAP1,
             DUP1,
             DUP1,
             PUSH0,
             PUSH0,
             SWAP1,
             JUMPDEST,
             SUB,
             SUB,
             SUB,
             SUB,
             SUB,
             RETURN});

        asmjit::JitRuntime rt;
        TestEmitter emit{rt, ir.codesize};

        (void)emit.begin_new_block(ir.blocks()[0]);
        emit.push(1);
        emit.push(10);
        emit.fallthrough();

        (void)emit.begin_new_block(ir.blocks()[1]);
        copy_stack_offset_to_location_type(emit, -2, loc1);
        copy_stack_offset_to_location_type(emit, -1, loc2);

        emit.push(2); // [2, 10, 1]
        mov_literal_to_location_type(emit, 0, loc3);
        emit.swap(2); // [1, 10, 2]
        emit.swap(1); // [10, 1, 2]
        emit.dup(1); // [10, 10, 1, 2]
        emit.dup(1); // [10, 10 10, 1, 2]
        emit.push(1000); // [1000, 10, 10 10, 1, 2]
        mov_literal_to_location_type(emit, 3, loc4);
        emit.push(100); // [100, 1000, 10, 10 10, 1, 2]
        mov_literal_to_location_type(emit, 4, loc5);
        emit.swap(1); // [1000, 100, 10, 10 10, 1, 2]
        emit.fallthrough();

        (void)emit.begin_new_block(ir.blocks()[2]);
        emit.sub(); // [900, 10, 10 10, 1, 2]
        emit.sub(); // [890, 10 10, 1, 2]
        emit.sub(); // [880, 10, 1, 2]
        emit.sub(); // [870, 1, 2]
        emit.sub(); // [869, 2]
        emit.return_();

        entrypoint_t entry = emit.finish_contract(rt);
        TxContext tx_context{};
        auto ctx = test_context(&tx_context);
        auto const &ret = ctx->result;

        auto stack_memory = test_stack_memory();
        entry(&*ctx, stack_memory.get());

        ASSERT_EQ(ret.status, runtime::StatusCode::Success);
        ASSERT_EQ(load_le<uint256_t>(ret.offset), 869);
        ASSERT_EQ(load_le<uint256_t>(ret.size), 2);
    }

    void runtime_test_12_arg_fun(
        runtime::Context *const ctx, uint256_t *const result,
        uint256_t const *const a, uint256_t const *const b,
        uint256_t const *const c, uint256_t const *const d,
        uint256_t const *const e, uint256_t const *const f,
        uint256_t const *const g, uint256_t const *const h,
        uint256_t const *const i, int64_t const remaining_base_gas)
    {
        *result = uint256_t{ctx->gas_remaining} -
                  (uint256_t{remaining_base_gas} -
                   (*a - (*b - (*c - (*d - (*e - (*f - (*g - (*h - *i)))))))));
    }

    void runtime_test_11_arg_fun(
        runtime::Context *const ctx, uint256_t *const result,
        uint256_t const *const a, uint256_t const *const b,
        uint256_t const *const c, uint256_t const *const d,
        uint256_t const *const e, uint256_t const *const f,
        uint256_t const *const g, uint256_t const *const h,
        int64_t const remaining_base_gas)
    {
        *result = uint256_t{ctx->gas_remaining} -
                  (uint256_t{remaining_base_gas} -
                   (*a - (*b - (*c - (*d - (*e - (*f - (*g - *h))))))));
    }
}

TEST(Emitter, empty)
{
    asmjit::JitRuntime rt;
    TestEmitter emit{rt, code_size_t{}};

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    entry(&*ctx, nullptr);

    ASSERT_EQ(
        static_cast<uint64_t>(ret.status),
        std::numeric_limits<uint64_t>::max());
}

TEST(Emitter, stop)
{
    asmjit::JitRuntime rt;
    TestEmitter emit{rt, bin<1>};
    emit.stop();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    entry(&*ctx, nullptr);

    ASSERT_EQ(ret.status, runtime::StatusCode::Success);
}

TEST(Emitter, fail_with_error)
{
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, bin<1>};
    // Test that asmjit error handler is in place:
    EXPECT_THROW(
        emit.fail_with_error(asmjit::Error::kInvalidState), Emitter::Error);
}

TEST(Emitter, invalid_instruction)
{
    asmjit::JitRuntime rt;
    TestEmitter emit{rt, bin<1>};
    emit.invalid_instruction();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    entry(&*ctx, nullptr);

    ASSERT_EQ(ret.status, runtime::StatusCode::Error);
}

TEST(Emitter, gas_decrement_static_work_no_check_1)
{
    asmjit::JitRuntime rt;
    TestEmitter emit{rt, code_size_t{}};
    emit.gas_decrement_static_work(2);
    emit.gas_decrement_static_work(2);
    emit.stop();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context, 5);
    auto const &ret = ctx->result;

    entry(&*ctx, nullptr);

    ASSERT_EQ(ctx->gas_remaining, 1);
    ASSERT_EQ(ret.status, runtime::StatusCode::Success);
}

TEST(Emitter, gas_decrement_static_work_no_check_2)
{
    asmjit::JitRuntime rt;
    TestEmitter emit{rt, code_size_t{}};
    emit.gas_decrement_static_work(
        Emitter::STATIC_WORK_GAS_CHECK_THRESHOLD - 1);
    emit.gas_decrement_static_work(1);
    emit.stop();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx =
        test_context(&tx_context, Emitter::STATIC_WORK_GAS_CHECK_THRESHOLD - 1);
    auto const &ret = ctx->result;

    entry(&*ctx, nullptr);

    ASSERT_EQ(ctx->gas_remaining, -1);
    ASSERT_EQ(ret.status, runtime::StatusCode::Error);
}

TEST(Emitter, gas_decrement_static_work_check_non_negative_1)
{
    asmjit::JitRuntime rt;
    TestEmitter emit{rt, code_size_t{}};
    emit.gas_decrement_static_work(Emitter::STATIC_WORK_GAS_CHECK_THRESHOLD);
    emit.gas_decrement_static_work(1);
    emit.stop();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx =
        test_context(&tx_context, Emitter::STATIC_WORK_GAS_CHECK_THRESHOLD);
    auto const &ret = ctx->result;

    entry(&*ctx, nullptr);

    ASSERT_EQ(ctx->gas_remaining, -1);
    ASSERT_EQ(ret.status, runtime::StatusCode::Success);
}

TEST(Emitter, gas_decrement_static_work_check_non_negative_2)
{
    asmjit::JitRuntime rt;
    TestEmitter emit{rt, code_size_t{}};
    emit.gas_decrement_static_work(Emitter::STATIC_WORK_GAS_CHECK_THRESHOLD);
    emit.gas_decrement_static_work(1);
    emit.stop();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx =
        test_context(&tx_context, Emitter::STATIC_WORK_GAS_CHECK_THRESHOLD + 1);
    auto const &ret = ctx->result;

    entry(&*ctx, nullptr);

    ASSERT_EQ(ctx->gas_remaining, 0);
    ASSERT_EQ(ret.status, runtime::StatusCode::Success);
}

TEST(Emitter, gas_decrement_static_work_check_non_negative_3)
{
    asmjit::JitRuntime rt;
    TestEmitter emit{rt, code_size_t{}};
    emit.gas_decrement_static_work(
        Emitter::STATIC_WORK_GAS_CHECK_THRESHOLD - 1);
    emit.gas_decrement_static_work(
        Emitter::STATIC_WORK_GAS_CHECK_THRESHOLD - 1);
    emit.gas_decrement_static_work(
        Emitter::STATIC_WORK_GAS_CHECK_THRESHOLD - 1);
    emit.gas_decrement_static_work(13);
    emit.gas_decrement_static_work(Emitter::STATIC_WORK_GAS_CHECK_THRESHOLD);
    emit.stop();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx =
        test_context(&tx_context, 4 * Emitter::STATIC_WORK_GAS_CHECK_THRESHOLD);
    auto const &ret = ctx->result;

    entry(&*ctx, nullptr);

    ASSERT_EQ(ctx->gas_remaining, -10);
    ASSERT_EQ(ret.status, runtime::StatusCode::Error);
}

TEST(Emitter, gas_decrement_unbounded_work)
{
    asmjit::JitRuntime rt;
    TestEmitter emit{rt, code_size_t{}};
    emit.gas_decrement_unbounded_work(5);
    emit.gas_decrement_unbounded_work(1);
    emit.gas_decrement_unbounded_work(1);
    emit.stop();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context, 5);
    auto const &ret = ctx->result;

    entry(&*ctx, nullptr);

    ASSERT_EQ(ctx->gas_remaining, -1);
    ASSERT_EQ(ret.status, runtime::StatusCode::Error);
}

TEST(Emitter, return_)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH1, 1, PUSH1, 2});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    uint256_t const size_value = uint256_t{1} << 255;
    uint256_t const offset_value =
        std::numeric_limits<uint256_t>::max() - (uint256_t{1} << 31) + 1;
    emit.push(size_value);
    emit.push(offset_value);
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    entry(&*ctx, nullptr);

    ASSERT_EQ(ret.status, runtime::StatusCode::Success);
    ASSERT_EQ(load_le<uint256_t>(ret.offset), offset_value);
    ASSERT_EQ(load_le<uint256_t>(ret.size), size_value);
}

TEST(Emitter, revert)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH1, 1, PUSH1, 2});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    uint256_t const size_value = uint256_t{1} << 31;
    uint256_t const offset_value = (uint256_t{1} << 31) - 1;
    emit.push(size_value);
    emit.push(offset_value);
    emit.revert();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    entry(&*ctx, nullptr);

    ASSERT_EQ(ret.status, runtime::StatusCode::Revert);
    ASSERT_EQ(load_le<uint256_t>(ret.offset), offset_value);
    ASSERT_EQ(load_le<uint256_t>(ret.size), size_value);
}

TEST(Emitter, mov_stack_index_to_avx_reg)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH1, 1, PUSH1, 2});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    Stack &stack = emit.get_stack();
    emit.push(1);
    emit.push(2);

    auto e0 = stack.get(0);

    emit.mov_stack_index_to_avx_reg(0); // literal -> avx reg
    stack.spill_literal(e0);
    ASSERT_TRUE(
        e0->avx_reg() && !e0->stack_offset() && !e0->literal() &&
        !e0->general_reg());

    emit.mov_stack_index_to_avx_reg(0); // avx reg -> avx reg
    ASSERT_TRUE(
        e0->avx_reg() && !e0->stack_offset() && !e0->literal() &&
        !e0->general_reg());

    emit.mov_stack_index_to_general_reg(0);
    stack.spill_stack_offset(e0);
    (void)stack.spill_avx_reg(e0);
    ASSERT_TRUE(
        e0->general_reg() && !e0->stack_offset() && !e0->literal() &&
        !e0->avx_reg());

    emit.mov_stack_index_to_avx_reg(0); // general reg -> stack offset & avx reg
    (void)stack.spill_general_reg(e0);
    (void)stack.spill_avx_reg(e0);
    ASSERT_TRUE(
        e0->stack_offset() && !e0->general_reg() && !e0->literal() &&
        !e0->avx_reg());

    emit.mov_stack_index_to_avx_reg(0); // stack offset -> avx reg
    stack.spill_stack_offset(e0);
    ASSERT_TRUE(
        e0->avx_reg() && !e0->general_reg() && !e0->literal() &&
        !e0->stack_offset());

    e0.reset();

    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    auto stack_memory = test_stack_memory();
    entry(&*ctx, stack_memory.get());

    ASSERT_EQ(ret.status, runtime::StatusCode::Success);
    ASSERT_EQ(load_le<uint256_t>(ret.offset), 2);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 1);
}

TEST(Emitter, mov_literal_to_ymm)
{
    std::vector<uint256_t> literals{
        0, // vpxor
        std::numeric_limits<uint256_t>::max(), // vpcmpeqd (ymm)
        std::numeric_limits<uint256_t>::max() >> 128, // vpcmpeqd (xmm)
        std::numeric_limits<uint32_t>::max() - 2, // vmovd
        std::numeric_limits<uint64_t>::max() - 2, // vmovq
        (std::numeric_limits<uint256_t>::max() >> 128) - 2, // vmovups (xmm)
        std::numeric_limits<uint256_t>::max() - 2, // vmovaps (ymm)
    };

    for (auto const &lit0 : literals) {
        for (auto const &lit1 : literals) {
            auto ir = basic_blocks::BasicBlocksIR::unsafe_from(
                {PUSH0, PUSH0, RETURN});

            asmjit::JitRuntime rt;
            TestEmitter emit{rt, ir.codesize};
            (void)emit.begin_new_block(ir.blocks()[0]);
            Stack &stack = emit.get_stack();
            emit.push(lit0);
            emit.push(lit1);

            auto e0 = stack.get(0);
            emit.mov_stack_index_to_avx_reg(0);
            stack.spill_literal(e0);
            ASSERT_TRUE(
                e0->avx_reg() && !e0->stack_offset() && !e0->literal() &&
                !e0->general_reg());

            auto e1 = stack.get(1);
            emit.mov_stack_index_to_avx_reg(1);
            stack.spill_literal(e1);
            ASSERT_TRUE(
                e1->avx_reg() && !e1->stack_offset() && !e1->literal() &&
                !e1->general_reg());

            emit.return_();

            entrypoint_t entry = emit.finish_contract(rt);
            TxContext tx_context{};
            auto ctx = test_context(&tx_context);
            auto const &ret = ctx->result;

            auto stack_memory = test_stack_memory();
            entry(&*ctx, stack_memory.get());

            ASSERT_EQ(ret.status, runtime::StatusCode::Success);
            ASSERT_EQ(load_le<uint256_t>(ret.offset), lit1);
            ASSERT_EQ(load_le<uint256_t>(ret.size), lit0);
        }
    }
}

TEST(Emitter, mov_stack_index_to_general_reg)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH1, 1, PUSH1, 2});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    Stack &stack = emit.get_stack();
    emit.push(1);
    emit.push(2);

    auto e1 = stack.get(1);

    emit.mov_stack_index_to_general_reg(1); // literal -> general reg
    stack.spill_literal(e1);
    ASSERT_TRUE(
        e1->general_reg() && !e1->stack_offset() && !e1->literal() &&
        !e1->avx_reg());

    emit.mov_stack_index_to_general_reg(1); // general reg -> general reg
    ASSERT_TRUE(
        e1->general_reg() && !e1->stack_offset() && !e1->literal() &&
        !e1->avx_reg());

    emit.mov_stack_index_to_avx_reg(1);
    (void)stack.spill_general_reg(e1);
    ASSERT_TRUE(
        e1->avx_reg() && !e1->stack_offset() && !e1->literal() &&
        !e1->general_reg());

    emit.mov_stack_index_to_general_reg(
        1); // avx reg -> stack offset & general reg
    (void)stack.spill_avx_reg(e1);
    (void)stack.spill_general_reg(e1);
    ASSERT_TRUE(
        e1->stack_offset() && !e1->avx_reg() && !e1->literal() &&
        !e1->general_reg());

    emit.mov_stack_index_to_general_reg(1); // stack offset -> general reg
    stack.spill_stack_offset(e1);
    ASSERT_TRUE(
        e1->general_reg() && !e1->avx_reg() && !e1->literal() &&
        !e1->stack_offset());

    e1.reset();

    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    auto stack_memory = test_stack_memory();
    entry(&*ctx, stack_memory.get());

    ASSERT_EQ(ret.status, runtime::StatusCode::Success);
    ASSERT_EQ(load_le<uint256_t>(ret.offset), 2);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 1);
}

TEST(Emitter, mov_stack_index_to_stack_offset)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH1, 1, PUSH1, 2});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    Stack &stack = emit.get_stack();
    emit.push(1);
    emit.push(2);

    auto e1 = stack.get(1);

    emit.mov_stack_index_to_stack_offset(1); // literal -> stack offset
    stack.spill_literal(e1);
    ASSERT_TRUE(
        e1->stack_offset() && !e1->general_reg() && !e1->literal() &&
        e1->avx_reg());

    auto *spill = stack.spill_avx_reg(e1);
    ASSERT_EQ(spill, nullptr);
    ASSERT_TRUE(
        e1->stack_offset() && !e1->general_reg() && !e1->literal() &&
        !e1->avx_reg());

    emit.mov_stack_index_to_stack_offset(1); // stack offset -> stack offset
    ASSERT_TRUE(
        e1->stack_offset() && !e1->general_reg() && !e1->literal() &&
        !e1->avx_reg());

    emit.mov_stack_index_to_avx_reg(1);
    stack.spill_stack_offset(e1);
    ASSERT_TRUE(
        e1->avx_reg() && !e1->stack_offset() && !e1->literal() &&
        !e1->general_reg());

    emit.mov_stack_index_to_stack_offset(1); // avx reg -> stack offset
    spill = stack.spill_avx_reg(e1);
    ASSERT_EQ(spill, nullptr);
    ASSERT_TRUE(
        e1->stack_offset() && !e1->avx_reg() && !e1->literal() &&
        !e1->general_reg());

    emit.mov_stack_index_to_general_reg(1); // stack offset -> general reg
    stack.spill_stack_offset(e1);
    ASSERT_TRUE(
        e1->general_reg() && !e1->avx_reg() && !e1->literal() &&
        !e1->stack_offset());

    emit.mov_stack_index_to_stack_offset(1); // general reg -> stack offset
    spill = stack.spill_general_reg(e1);
    ASSERT_EQ(spill, nullptr);
    ASSERT_TRUE(
        e1->stack_offset() && !e1->avx_reg() && !e1->literal() &&
        !e1->general_reg());

    e1.reset();

    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    auto stack_memory = test_stack_memory();
    entry(&*ctx, stack_memory.get());

    ASSERT_EQ(ret.status, runtime::StatusCode::Success);
    ASSERT_EQ(load_le<uint256_t>(ret.offset), 2);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 1);
}

TEST(Emitter, discharge_deferred_comparison)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from(
        {PUSH0, PUSH0, LT, DUP1, DUP1, PUSH0, SWAP1, POP, LT, RETURN});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    Stack const &stack = emit.get_stack();
    emit.push(2);
    mov_literal_to_location_type(emit, 0, Emitter::LocationType::StackOffset);
    emit.push(1);
    ASSERT_FALSE(stack.has_deferred_comparison());
    emit.lt();
    ASSERT_TRUE(stack.has_deferred_comparison_at(0));
    emit.dup(1);
    ASSERT_TRUE(stack.has_deferred_comparison_at(0));
    ASSERT_TRUE(stack.has_deferred_comparison_at(1));
    emit.dup(1);
    ASSERT_TRUE(stack.has_deferred_comparison_at(0));
    ASSERT_TRUE(stack.has_deferred_comparison_at(1));
    ASSERT_TRUE(stack.has_deferred_comparison_at(2));
    emit.push(3);
    ASSERT_TRUE(stack.has_deferred_comparison_at(0));
    ASSERT_TRUE(stack.has_deferred_comparison_at(1));
    ASSERT_TRUE(stack.has_deferred_comparison_at(2));
    ASSERT_FALSE(stack.has_deferred_comparison_at(3));
    emit.swap(1);
    ASSERT_TRUE(stack.has_deferred_comparison_at(0));
    ASSERT_TRUE(stack.has_deferred_comparison_at(1));
    ASSERT_FALSE(stack.has_deferred_comparison_at(2));
    ASSERT_TRUE(stack.has_deferred_comparison_at(3));
    emit.pop();
    emit.lt();
    ASSERT_FALSE(stack.has_deferred_comparison_at(0));
    ASSERT_TRUE(stack.has_deferred_comparison_at(1));
    emit.return_();
    ASSERT_FALSE(stack.has_deferred_comparison());

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    auto stack_memory = test_stack_memory();
    entry(&*ctx, stack_memory.get());

    ASSERT_EQ(ret.status, runtime::StatusCode::Success);
    ASSERT_EQ(load_le<uint256_t>(ret.offset), 0);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 1);
}

TEST(Emitter, discharge_negated_deferred_comparison)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from(
        {PUSH0,
         PUSH0,
         LT,
         DUP1,
         ISZERO,
         SWAP1,
         DUP1,
         ISZERO,
         SWAP2,
         ISZERO,
         SWAP2,
         LT,
         SWAP1,
         ISZERO,
         ISZERO,
         ISZERO,
         RETURN});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    Stack const &stack = emit.get_stack();
    emit.push(2);
    mov_literal_to_location_type(emit, 0, Emitter::LocationType::StackOffset);
    emit.push(1);
    ASSERT_FALSE(stack.has_deferred_comparison());
    emit.lt();
    ASSERT_TRUE(stack.has_deferred_comparison_at(0)); // 1
    emit.dup(1);
    ASSERT_TRUE(stack.has_deferred_comparison_at(0)); // 1
    ASSERT_TRUE(stack.has_deferred_comparison_at(1)); // 1
    emit.iszero();
    ASSERT_TRUE(stack.has_deferred_comparison_at(0)); // 1
    ASSERT_TRUE(stack.has_deferred_comparison_at(1)); // 0
    emit.swap(1);
    ASSERT_TRUE(stack.has_deferred_comparison_at(0)); // 0
    ASSERT_TRUE(stack.has_deferred_comparison_at(1)); // 1
    emit.dup(1);
    ASSERT_TRUE(stack.has_deferred_comparison_at(0)); // 0
    ASSERT_TRUE(stack.has_deferred_comparison_at(1)); // 1
    ASSERT_TRUE(stack.has_deferred_comparison_at(2)); // 1
    emit.iszero();
    ASSERT_TRUE(stack.has_deferred_comparison_at(0)); // 0
    ASSERT_TRUE(stack.has_deferred_comparison_at(1)); // 1
    ASSERT_TRUE(stack.has_deferred_comparison_at(2)); // 0
    emit.swap(2);
    ASSERT_TRUE(stack.has_deferred_comparison_at(0)); // 0
    ASSERT_TRUE(stack.has_deferred_comparison_at(1)); // 1
    ASSERT_TRUE(stack.has_deferred_comparison_at(2)); // 0
    emit.iszero();
    ASSERT_TRUE(stack.has_deferred_comparison_at(0)); // 0
    ASSERT_TRUE(stack.has_deferred_comparison_at(1)); // 1
    ASSERT_TRUE(stack.has_deferred_comparison_at(2)); // 1
    emit.swap(2);
    ASSERT_TRUE(stack.has_deferred_comparison_at(0)); // 1
    ASSERT_TRUE(stack.has_deferred_comparison_at(1)); // 1
    ASSERT_TRUE(stack.has_deferred_comparison_at(2)); // 0
    emit.lt();
    ASSERT_FALSE(stack.has_deferred_comparison_at(0)); // 1
    ASSERT_TRUE(stack.has_deferred_comparison_at(1)); // 1
    emit.swap(1);
    ASSERT_TRUE(stack.has_deferred_comparison_at(0)); // 1
    ASSERT_FALSE(stack.has_deferred_comparison_at(1)); // 1
    emit.iszero();
    ASSERT_FALSE(stack.has_deferred_comparison_at(0)); // 1
    ASSERT_TRUE(stack.has_deferred_comparison_at(1)); // 0
    emit.iszero();
    ASSERT_FALSE(stack.has_deferred_comparison_at(0)); // 1
    ASSERT_TRUE(stack.has_deferred_comparison_at(1)); // 1
    emit.iszero();
    ASSERT_FALSE(stack.has_deferred_comparison_at(0)); // 1
    ASSERT_TRUE(stack.has_deferred_comparison_at(1)); // 0
    emit.return_();
    ASSERT_FALSE(stack.has_deferred_comparison());

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    auto stack_memory = test_stack_memory();
    entry(&*ctx, stack_memory.get());

    ASSERT_EQ(ret.status, runtime::StatusCode::Success);
    ASSERT_EQ(load_le<uint256_t>(ret.offset), 0);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 1);
}

TEST(Emitter, lt)
{
    asmjit::JitRuntime rt;
    pure_bin_instr_test(rt, LT, &Emitter::lt, 5, 6, 1);
    pure_bin_instr_test(rt, LT, &Emitter::lt, 6, 5, 0);
    pure_bin_instr_test(rt, LT, &Emitter::lt, -1, -1, 0);
    pure_bin_instr_test(
        rt, LT, &Emitter::lt, {0, 0, -1, -1}, {0, 0, -1, -1}, 0);
    pure_bin_instr_test(
        rt,
        LT,
        &Emitter::lt,
        std::numeric_limits<uint256_t>::max(),
        std::numeric_limits<uint256_t>::max() - 1,
        0);
    pure_bin_instr_test(
        rt,
        LT,
        &Emitter::lt,
        std::numeric_limits<uint256_t>::max() - 1,
        std::numeric_limits<uint256_t>::max(),
        1);
    pure_bin_instr_test(rt, LT, &Emitter::lt, {0, 0, 1, 0}, {0, 0, 0, 1}, 1);
    pure_bin_instr_test(rt, LT, &Emitter::lt, {0, 0, 0, 1}, {0, 0, 1, 0}, 0);
}

TEST(Emitter, lt_same)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, DUP1, LT});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(0);
    emit.dup(1);
    mov_literal_to_location_type(emit, 0, Emitter::LocationType::AvxReg);
    auto e0 = emit.get_stack().get(0);
    auto e1 = emit.get_stack().get(1);
    ASSERT_EQ(e0, e1);
    emit.lt();
    ASSERT_EQ(emit.get_stack().get(0)->literal()->value, uint256_t{0});
}

TEST(Emitter, gt)
{
    asmjit::JitRuntime rt;
    pure_bin_instr_test(rt, GT, &Emitter::gt, 5, 6, 0);
    pure_bin_instr_test(rt, GT, &Emitter::gt, 6, 5, 1);
    pure_bin_instr_test(rt, GT, &Emitter::gt, -1, -1, 0);
    pure_bin_instr_test(
        rt, GT, &Emitter::gt, {0, 0, -1, -1}, {0, 0, -1, -1}, 0);
    pure_bin_instr_test(
        rt,
        GT,
        &Emitter::gt,
        std::numeric_limits<uint256_t>::max(),
        std::numeric_limits<uint256_t>::max() - 1,
        1);
    pure_bin_instr_test(
        rt,
        GT,
        &Emitter::gt,
        std::numeric_limits<uint256_t>::max() - 1,
        std::numeric_limits<uint256_t>::max(),
        0);
    pure_bin_instr_test(rt, LT, &Emitter::gt, {0, 0, 1, 0}, {0, 0, 0, 1}, 0);
    pure_bin_instr_test(rt, LT, &Emitter::gt, {0, 0, 0, 1}, {0, 0, 1, 0}, 1);
}

TEST(Emitter, gt_same)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, DUP1, GT});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(0);
    emit.dup(1);
    mov_literal_to_location_type(emit, 0, Emitter::LocationType::AvxReg);
    auto e0 = emit.get_stack().get(0);
    auto e1 = emit.get_stack().get(1);
    ASSERT_EQ(e0, e1);
    emit.gt();
    ASSERT_EQ(emit.get_stack().get(0)->literal()->value, uint256_t{0});
}

TEST(Emitter, slt)
{
    asmjit::JitRuntime rt;
    pure_bin_instr_test(rt, SLT, &Emitter::slt, 5, 6, 1);
    pure_bin_instr_test(rt, SLT, &Emitter::slt, 6, 5, 0);
    pure_bin_instr_test(rt, SLT, &Emitter::slt, -1, -1, 0);
    pure_bin_instr_test(
        rt, SLT, &Emitter::slt, {0, 0, -1, -1}, {0, 0, -1, -1}, 0);
    pure_bin_instr_test(
        rt,
        SLT,
        &Emitter::slt,
        std::numeric_limits<uint256_t>::max(),
        std::numeric_limits<uint256_t>::max() - 1,
        0);
    pure_bin_instr_test(
        rt,
        SLT,
        &Emitter::slt,
        std::numeric_limits<uint256_t>::max() - 1,
        std::numeric_limits<uint256_t>::max(),
        1);
    pure_bin_instr_test(
        rt,
        SLT,
        &Emitter::slt,
        std::numeric_limits<uint256_t>::max() >> 1,
        0,
        0);
    pure_bin_instr_test(
        rt,
        SLT,
        &Emitter::slt,
        0,
        std::numeric_limits<uint256_t>::max() >> 1,
        1);
    pure_bin_instr_test(rt, SLT, &Emitter::slt, uint256_t{1} << 255, 0, 1);
    pure_bin_instr_test(rt, SLT, &Emitter::slt, 0, uint256_t{1} << 255, 0);
    pure_bin_instr_test(rt, SLT, &Emitter::slt, {0, 0, 1, 0}, {0, 0, 0, 1}, 1);
    pure_bin_instr_test(rt, SLT, &Emitter::slt, {0, 0, 0, 1}, {0, 0, 1, 0}, 0);
}

TEST(Emitter, slt_same)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, DUP1, SLT});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(0);
    emit.dup(1);
    mov_literal_to_location_type(emit, 0, Emitter::LocationType::AvxReg);
    auto e0 = emit.get_stack().get(0);
    auto e1 = emit.get_stack().get(1);
    ASSERT_EQ(e0, e1);
    emit.slt();
    ASSERT_EQ(emit.get_stack().get(0)->literal()->value, uint256_t{0});
}

TEST(Emitter, sgt)
{
    asmjit::JitRuntime rt;
    pure_bin_instr_test(rt, SGT, &Emitter::sgt, 5, 6, 0);
    pure_bin_instr_test(rt, SGT, &Emitter::sgt, 6, 5, 1);
    pure_bin_instr_test(rt, SGT, &Emitter::sgt, -1, -1, 0);
    pure_bin_instr_test(
        rt, SGT, &Emitter::sgt, {0, 0, -1, -1}, {0, 0, -1, -1}, 0);
    pure_bin_instr_test(
        rt,
        SGT,
        &Emitter::sgt,
        std::numeric_limits<uint256_t>::max(),
        std::numeric_limits<uint256_t>::max() - 1,
        1);
    pure_bin_instr_test(
        rt,
        SGT,
        &Emitter::sgt,
        std::numeric_limits<uint256_t>::max() - 1,
        std::numeric_limits<uint256_t>::max(),
        0);
    pure_bin_instr_test(
        rt,
        SGT,
        &Emitter::sgt,
        std::numeric_limits<uint256_t>::max() >> 1,
        0,
        1);
    pure_bin_instr_test(
        rt,
        SGT,
        &Emitter::sgt,
        0,
        std::numeric_limits<uint256_t>::max() >> 1,
        0);
    pure_bin_instr_test(rt, SGT, &Emitter::sgt, uint256_t{1} << 255, 0, 0);
    pure_bin_instr_test(rt, SGT, &Emitter::sgt, 0, uint256_t{1} << 255, 1);
    pure_bin_instr_test(rt, SGT, &Emitter::sgt, {0, 0, 1, 0}, {0, 0, 0, 1}, 0);
    pure_bin_instr_test(rt, SGT, &Emitter::sgt, {0, 0, 0, 1}, {0, 0, 1, 0}, 1);
}

TEST(Emitter, sgt_same)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, DUP1, SGT});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(0);
    emit.dup(1);
    mov_literal_to_location_type(emit, 0, Emitter::LocationType::AvxReg);
    auto e0 = emit.get_stack().get(0);
    auto e1 = emit.get_stack().get(1);
    ASSERT_EQ(e0, e1);
    emit.sgt();
    ASSERT_EQ(emit.get_stack().get(0)->literal()->value, uint256_t{0});
}

TEST(Emitter, sub)
{
    asmjit::JitRuntime rt;
    pure_bin_instr_test(
        rt, SUB, &Emitter::sub, 5, 6, std::numeric_limits<uint256_t>::max());
    pure_bin_instr_test(rt, SUB, &Emitter::sub, -1, -1, 0);
    pure_bin_instr_test(
        rt,
        SUB,
        &Emitter::sub,
        std::numeric_limits<uint256_t>::max(),
        std::numeric_limits<uint256_t>::max() - 1,
        1);
    pure_bin_instr_test(
        rt,
        SUB,
        &Emitter::sub,
        std::numeric_limits<uint256_t>::max() - 1,
        std::numeric_limits<uint256_t>::max(),
        std::numeric_limits<uint256_t>::max());
}

TEST(Emitter, sub_with_elim_operation)
{
    asmjit::JitRuntime rt;
    uint256_t const x{uint64_t{1} << 63, 3 << 1, 7 << 10, 15 << 20};
    uint256_t y{0};
    pure_bin_instr_test(rt, SUB, &Emitter::sub, x, y, x - y);
    pure_bin_instr_test(rt, SUB, &Emitter::sub, y, x, y - x);
    y[3] = 10;
    pure_bin_instr_test(rt, SUB, &Emitter::sub, x, y, x - y);
    pure_bin_instr_test(rt, SUB, &Emitter::sub, y, x, y - x);
    y[3] = 0;
    y[2] = uint64_t{1} << 63;
    pure_bin_instr_test(rt, SUB, &Emitter::sub, x, y, x - y);
    pure_bin_instr_test(rt, SUB, &Emitter::sub, y, x, y - x);
    y[2] = 0;
    y[1] = std::numeric_limits<uint64_t>::max();
    pure_bin_instr_test(rt, SUB, &Emitter::sub, x, y, x - y);
    pure_bin_instr_test(rt, SUB, &Emitter::sub, y, x, y - x);
}

TEST(Emitter, sub_identity)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, PUSH0, SUB});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(0);
    emit.push(10);
    mov_literal_to_location_type(emit, 1, Emitter::LocationType::GeneralReg);
    auto e = emit.get_stack().get(1);
    emit.sub();
    ASSERT_EQ(emit.get_stack().get(0), e);
}

TEST(Emitter, add)
{
    asmjit::JitRuntime rt;
    pure_bin_instr_test(rt, ADD, &Emitter::add, 5, 6, 11);
    pure_bin_instr_test(
        rt,
        ADD,
        &Emitter::add,
        -1,
        -1,
        uint256_t{0, 1, 0, 0} + uint256_t{0, 1, 0, 0} - 2);
    pure_bin_instr_test(
        rt,
        ADD,
        &Emitter::add,
        std::numeric_limits<uint256_t>::max(),
        std::numeric_limits<uint256_t>::max() - 1,
        std::numeric_limits<uint256_t>::max() - 2);
    pure_bin_instr_test(
        rt,
        ADD,
        &Emitter::add,
        std::numeric_limits<uint256_t>::max() - 1,
        std::numeric_limits<uint256_t>::max(),
        std::numeric_limits<uint256_t>::max() - 2);
}

TEST(Emitter, add_with_elim_operation)
{
    asmjit::JitRuntime rt;
    uint256_t const x{uint64_t{1} << 63, 3 << 1, 7 << 10, 15 << 20};
    uint256_t y{0};
    pure_bin_instr_test(rt, ADD, &Emitter::add, x, y, x + y);
    pure_bin_instr_test(rt, ADD, &Emitter::add, y, x, x + y);
    y[3] = 10;
    pure_bin_instr_test(rt, ADD, &Emitter::add, x, y, x + y);
    pure_bin_instr_test(rt, ADD, &Emitter::add, y, x, x + y);
    y[3] = 0;
    y[2] = uint64_t{1} << 63;
    pure_bin_instr_test(rt, ADD, &Emitter::add, x, y, x + y);
    pure_bin_instr_test(rt, ADD, &Emitter::add, y, x, x + y);
    y[2] = 0;
    y[1] = std::numeric_limits<uint64_t>::max();
    pure_bin_instr_test(rt, ADD, &Emitter::add, x, y, x + y);
    pure_bin_instr_test(rt, ADD, &Emitter::add, y, x, x + y);
}

TEST(Emitter, add_identity_right)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, PUSH0, ADD});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(0);
    emit.push(10);
    mov_literal_to_location_type(emit, 1, Emitter::LocationType::GeneralReg);
    auto e = emit.get_stack().get(1);
    emit.add();
    ASSERT_EQ(emit.get_stack().get(0), e);
}

TEST(Emitter, add_identity_left)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, PUSH0, ADD});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(10);
    emit.push(0);
    mov_literal_to_location_type(emit, 0, Emitter::LocationType::GeneralReg);
    auto e = emit.get_stack().get(0);
    emit.add();
    ASSERT_EQ(emit.get_stack().get(0), e);
}

TEST(Emitter, mul)
{
    uint256_t bit256{0, 0, 0, static_cast<uint64_t>(1) << 63};
    uint256_t bit64{static_cast<uint64_t>(1) << 63};
    uint256_t clear_lhs{2, 3, 4, 5};
    uint256_t clear0{
        0x8765432187654321, 0x1234567812345678, 0x8765432187654321, 0x11};
    uint256_t clear1{0, 0xffffffff80000000, 0x8765432187654321, 0x11};
    uint256_t clear2{0x1234567812345678, 0, 0x80, 0x11};
    uint256_t clear3{0x0000000080000000, 0x1000000000000000, 0, 0x11};
    uint256_t clear4{0xffffffff80000000, 0x8765432187654321, 0x11, 0};
    uint256_t clear12{0, 0, 0x0000000080000000, 0x1234567812345678};
    uint256_t clear23{0x8765432187654321, 0, 0, 0xffffffff80000000};
    uint256_t clear34{0x80, 0x1234567812345678, 0, 0};
    uint256_t clear123{0, 0, 0, 0xffffffff80000000};
    uint256_t clear234{0x8765432187654321, 0, 0, 0};
    std::vector<std::pair<uint256_t, uint256_t>> const pre_inputs{
        {0, 0},
        {0, bit256},
        {bit256, 0},
        {1, 1},
        {1, bit256},
        {bit256, 1},
        {bit64, bit256},
        {bit256, bit64},
        {5, 6},
        {5, bit64},
        {bit64, 5},
        {clear_lhs, clear0},
        {clear_lhs, clear1},
        {clear_lhs, clear2},
        {clear_lhs, clear3},
        {clear_lhs, clear4},
        {clear_lhs, clear12},
        {clear_lhs, clear23},
        {clear_lhs, clear34},
        {clear_lhs, clear123},
        {clear_lhs, clear234}};

    std::vector<std::pair<uint256_t, uint256_t>> inputs;
    for (auto const &[x, y] : pre_inputs) {
        inputs.emplace_back(x, y);
        inputs.emplace_back(-x, y);
        inputs.emplace_back(x, -y);
        inputs.emplace_back(-x, -y);
    }

    asmjit::JitRuntime rt;
    for (auto const &[a, b] : inputs) {
        auto const expected = a * b;
        pure_bin_instr_test(
            rt,
            PUSH0,
            [&](Emitter &em) { em.mul(std::numeric_limits<int32_t>::max()); },
            a,
            b,
            expected);
    }
}

TEST(Emitter, udiv)
{
    uint256_t bit256{0, 0, 0, static_cast<uint64_t>(1) << 63};
    uint256_t bit255{0, 0, 0, static_cast<uint64_t>(1) << 62};
    std::vector<std::pair<uint256_t, uint256_t>> const inputs{
        {0, 0},
        {0, bit256},
        {bit256, 0},
        {1, 1},
        {1, bit256},
        {bit256, 1},
        {bit256, bit255},
        {bit255, bit256},
        {bit256 + 2, bit255 + 1},
        {bit255 + 2, bit256 + 1}};
    asmjit::JitRuntime rt;
    for (auto const &[a, b] : inputs) {
        auto const expected = b == 0 ? 0 : a / b;
        pure_bin_instr_test(
            rt,
            PUSH0,
            [&](Emitter &em) { em.udiv(std::numeric_limits<int32_t>::max()); },
            a,
            b,
            expected);
    }
}

TEST(Emitter, sdiv)
{
    uint256_t bit256{0, 0, 0, static_cast<uint64_t>(1) << 63};
    uint256_t bit255{0, 0, 0, static_cast<uint64_t>(1) << 62};
    uint256_t bit64{static_cast<uint64_t>(1) << 63};
    uint256_t bit65{0, 1, 0, 0};
    uint256_t bit193{0, 0, 0, 1};
    uint256_t const bit63{static_cast<uint64_t>(1) << 62};
    std::vector<std::pair<uint256_t, uint256_t>> const inputs{
        {0, 0},
        {0, bit256},
        {bit256, 0},
        {1, 1},
        {1, bit256},
        {bit256, 1},
        {bit256, bit255},
        {bit255, bit256},
        {bit255, bit255},
        {-bit255, bit255},
        {bit255, -bit255},
        {-bit255, -bit255},
        {bit256, bit256},
        {bit256 + 1, bit256},
        {bit256, bit256 + 1},
        {bit256, bit64},
        {bit256 + 16, bit64},
        {bit256, -bit64},
        {bit256 + 16, -bit64},
        {bit256, bit65},
        {bit256 + 16, bit65},
        {bit256, -bit65},
        {bit256 + 16, -bit65},
        {-bit256, bit193},
        {-(bit256 + 16), bit193},
        {-bit256, -bit193},
        {-(bit256 + 16), -bit193},
        {bit64 * 3, bit64},
        {bit64 * 3, -bit64},
        {bit64 * 3 + bit63, bit64},
        {bit64 * 3 + bit63, -bit64},
        {-(bit64 * 3), bit64},
        {-(bit64 * 3), -bit64},
        {-(bit64 * 3 + bit63), bit64},
        {-(bit64 * 3 + bit63), -bit64}};
    asmjit::JitRuntime rt;
    for (auto const &[a, b] : inputs) {
        auto const expected = b == 0 ? 0 : sdivrem(a, b).quot;
        pure_bin_instr_test(
            rt,
            PUSH0,
            [&](Emitter &em) { em.sdiv(std::numeric_limits<int32_t>::max()); },
            a,
            b,
            expected);
    }
}

TEST(Emitter, umod)
{
    uint256_t bit256{0, 0, 0, static_cast<uint64_t>(1) << 63};
    uint256_t bit64{static_cast<uint64_t>(1) << 63};
    std::vector<std::pair<uint256_t, uint256_t>> const inputs{
        {0, 0},
        {bit64, 0},
        {0, bit64},
        {1, 1},
        {bit64, 1},
        {1, bit64},
        {bit64 - 2, bit64},
        {bit64, bit64 - 2},
        {bit256, bit64},
        {bit64, bit256},
        {bit256 + 1, bit64},
        {bit64, bit256 + 1}};
    asmjit::JitRuntime rt;
    for (auto const &[a, b] : inputs) {
        auto const expected = b == 0 ? 0 : a % b;
        pure_bin_instr_test(
            rt,
            PUSH0,
            [&](Emitter &em) { em.umod(std::numeric_limits<int32_t>::max()); },
            a,
            b,
            expected);
    }
}

TEST(Emitter, smod)
{
    uint256_t bit256{0, 0, 0, static_cast<uint64_t>(1) << 63};
    uint256_t bit255{0, 0, 0, static_cast<uint64_t>(1) << 62};
    uint256_t bit64{static_cast<uint64_t>(1) << 63};
    std::vector<std::pair<uint256_t, uint256_t>> const inputs{
        {0, 0},
        {bit64, 0},
        {0, bit64},

        {1, 1},
        {bit64, 1},
        {1, bit64},

        {bit64, 5},
        {-bit64, 5},
        {5, bit64},
        {5, -bit64},

        {bit64 - 2, bit64},
        {-(bit64 - 2), bit64},
        {bit64 - 2, -bit64},
        {-(bit64 - 2), -bit64},
        {bit64, bit64 - 2},
        {-bit64, bit64 - 2},
        {bit64, -(bit64 - 2)},
        {-bit64, -(bit64 - 2)},

        {bit256, bit64},
        {bit256, -bit64},
        {bit256 + 16, bit64},
        {bit256 + 16, -bit64},
        {bit64, bit256},
        {-bit64, bit256},

        {bit255, bit64},
        {-bit255, bit64},
        {bit255, -bit64},
        {-bit255, -bit64},
        {bit64, bit255},
        {-bit64, bit255},
        {bit64, -bit255},
        {-bit64, -bit255},

        {bit256 + 1, bit64},
        {bit64, bit256 + 1},
        {bit256 + 1, -bit64},
        {-bit64, bit256 + 1}};

    asmjit::JitRuntime rt;
    for (auto const &[a, b] : inputs) {
        auto const expected = b == 0 ? 0 : sdivrem(a, b).rem;
        pure_bin_instr_test(
            rt,
            PUSH0,
            [&](Emitter &em) { em.smod(std::numeric_limits<int32_t>::max()); },
            a,
            b,
            expected);
    }
}

TEST(Emitter, addmod_opt)
{
    asmjit::JitRuntime rt;
    {
        // Constant folding tests.
        std::vector<std::tuple<uint256_t, uint256_t, uint256_t>> inputs{
            {0, 0, 0},
            {1, 1, 0},
            {2, 4, 1},
            {2, 3, 4},
            {{0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF}, 1, 2},
            {43194, 13481, 1024},
            {0xFFFFFFFFF, 0x1, 512},
            {std::numeric_limits<uint256_t>::max(), 1, 10},
            {std::numeric_limits<uint256_t>::max() - 1,
             std::numeric_limits<uint256_t>::max() - 1,
             std::numeric_limits<uint256_t>::max()},
            {{0xffffffffffffffff,
              0xFFFFFFFFFFFFFFFF,
              0xFFFFFFFFFFFFFFFF,
              0xFFFFFFFFFFFFFFFE},
             {0xFFFFFFFFFFFFFFFF,
              0xFFFFFFFFFFFFFFFF,
              0xFFFFFFFFFFFFFFFF,
              0xFFFFFFFFFFFFFFFE},
             {0xFFFFFFFFFFFFFFFF,
              0xFFFFFFFFFFFFFFFF,
              0xFFFFFFFFFFFFFFFF,
              0xFFFFFFFFFFFFFFFF}}};
        for (auto &[a, b, m] : inputs) {
            auto expected = m == 0 ? 0 : addmod(a, b, m);
            pure_bin_instr_test(
                rt,
                PUSH0,
                [&](Emitter &em) {
                    em.pop();
                    em.pop();
                    em.push(m);
                    em.push(b);
                    em.push(a);
                    ASSERT_TRUE(em.addmod_opt());
                },
                0,
                0,
                expected);
        }
    }

    {
        // Known powers of two tests
        std::vector<std::tuple<uint256_t, uint256_t, uint256_t>> inputs{
            {0, 0, 0},
            {1, 1, 0},
            {2, 4, 1},
            {2, 3, 4},
            {1, 1, pow2(8)},
            {std::numeric_limits<uint8_t>::max(), 1, pow2(8)},
            {std::numeric_limits<uint16_t>::max(), 1, pow2(16)},
            {std::numeric_limits<uint32_t>::max(), 1, pow2(32)},
            {std::numeric_limits<uint32_t>::max(),
             std::numeric_limits<uint32_t>::max(),
             pow2(32)},
            {std::numeric_limits<uint64_t>::max(), 3, pow2(63)},
            {std::numeric_limits<uint64_t>::max(), 1, pow2(64)},
            {std::numeric_limits<uint32_t>::max(),
             std::numeric_limits<uint8_t>::max(),
             pow2(62)},
            {std::numeric_limits<uint64_t>::max(), 1, 16},
            {std::numeric_limits<uint64_t>::max(), 1, pow2(8)},
            {std::numeric_limits<uint64_t>::max(),
             std::numeric_limits<uint32_t>::max(),
             pow2(72)},
            {std::numeric_limits<uint8_t>::max(), 1, pow2(128)},
            {std::numeric_limits<uint8_t>::max(), 1, pow2(192)},
            {{0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF}, 1, 2},
            {43194, 13481, 1024},
            {0xFFFFFFFFF, 0x1, 512},
            {std::numeric_limits<uint256_t>::max(), 1, 8},
            {std::numeric_limits<uint256_t>::max() -
                 (std::numeric_limits<uint256_t>::max() / 2),
             std::numeric_limits<uint64_t>::max(),
             pow2(60)},
            {0, std::numeric_limits<uint256_t>::max(), 2},
            {std::numeric_limits<uint256_t>::max(), 0, 2}};
        for (auto &[a, b, m] : inputs) {
            auto expected = m == 0 ? 0 : addmod(a, b, m);
            pure_bin_instr_test(
                rt,
                PUSH0,
                [&](Emitter &em) {
                    em.push(m);
                    em.swap(2);
                    em.swap(1);
                    ASSERT_TRUE(em.addmod_opt());
                },
                a,
                b,
                expected);
        }
    }
}

TEST(Emitter, addmod_opt_with_elim_operation)
{
    uint256_t const x{
        (uint64_t{1} << 63) | 2, 3 << 1, (7 << 10) | 1, (15 << 20) | 7};
    std::vector<std::pair<uint256_t, uint256_t>> const inputs{
        {x, 0},
        {x, {0, 0, 0, (1 << 20) | 2}},
        {x, {0, 0, (2 << 10) | 3, 0}},
        {x, {0, std::numeric_limits<uint64_t>::max(), 0, 0}}};
    std::vector<int> shifts = {0, 1, 2, 3};
    for (int i = 4; i < 252; i += 4) {
        shifts.push_back(i);
    }
    for (int i = 252; i < 256; ++i) {
        shifts.push_back(i);
    }
    asmjit::JitRuntime rt;
    for (int const shift : shifts) {
        uint256_t m = uint256_t{1} << shift;
        for (auto [a, b] : inputs) {
            auto expected = m == 0 ? 0 : addmod(a, b, m);
            pure_bin_instr_test(
                rt,
                PUSH0,
                [&](Emitter &em) {
                    em.push(m);
                    em.swap(2);
                    em.swap(1);
                    ASSERT_TRUE(em.addmod_opt());
                },
                a,
                b,
                expected);
        }
    }
}

TEST(Emitter, addmod_nonopt)
{
    asmjit::JitRuntime rt;
    {
        pure_bin_instr_test(
            rt,
            PUSH0,
            [&](Emitter &em) {
                em.push(3);
                mov_literal_to_location_type(
                    em,
                    em.get_stack().top_index(),
                    Emitter::LocationType::GeneralReg);
                em.swap(2);
                em.swap(1);
                // The modulus is in a register
                ASSERT_FALSE(em.addmod_opt());
                em.call_runtime(10, true, runtime::addmod);
            },
            4,
            3,
            1);
    }

    {
        pure_bin_instr_test(
            rt,
            PUSH0,
            [&](Emitter &em) {
                em.push(2);
                mov_literal_to_location_type(
                    em,
                    em.get_stack().top_index(),
                    Emitter::LocationType::GeneralReg);
                em.swap(2);
                em.swap(1);
                // The modulus is not a literal
                ASSERT_FALSE(em.addmod_opt());
                em.call_runtime(10, true, runtime::addmod);
            },
            4,
            3,
            1);
    }
}

TEST(Emitter, mulmod)
{
    uint256_t const clear0{
        0x8765432100000001,
        0x0000000001000000,
        0xffffffff80000000,
        0xffffffff87654321};
    uint256_t const clear1{0, clear0[0], clear0[1], clear0[2]};
    uint256_t const clear2{clear0[3], 0, clear0[0], clear0[1]};
    uint256_t const clear3{clear0[2], clear0[3], 0, clear0[0]};
    uint256_t const clear4{clear0[1], clear0[2], clear0[3], 0};
    uint256_t const clear12{0, 0, clear0[0], clear0[1]};
    uint256_t const clear23{clear0[2], 0, 0, clear0[3]};
    uint256_t const clear34{clear0[0], clear0[1], 0, 0};
    uint256_t const clear14{0, clear0[2], clear0[3], 0};
    uint256_t const clear123{0, 0, 0, clear0[0]};
    uint256_t const clear234{clear0[1], 0, 0, 0};
    uint256_t const clear134{0, clear0[2], 0, 0};
    uint256_t const clear124{0, 0, clear0[3], 0};
    uint256_t const x{0x0000000100000000, 2, 3, 4};

    std::vector<std::pair<uint256_t, uint256_t>> const pre_inputs{
        {clear0, x},
        {x, clear1},
        {clear2, x},
        {x, clear3},
        {clear4, x},
        {x, clear12},
        {clear23, x},
        {x, clear34},
        {clear14, x},
        {x, clear123},
        {clear234, x},
        {x, clear134},
        {clear124, x}};

    std::vector<std::pair<uint256_t, uint256_t>> inputs;
    for (auto const &[x, y] : pre_inputs) {
        inputs.emplace_back(x, y);
        inputs.emplace_back(-x, y);
        inputs.emplace_back(x, -y);
        inputs.emplace_back(-x, -y);
    }

    std::vector<int> shifts = {0, 1, 2, 3};
    for (int i = 4; i < 252; i += 4) {
        shifts.push_back(i);
    }
    for (int i = 252; i < 256; ++i) {
        shifts.push_back(i);
    }

    asmjit::JitRuntime rt;
    for (auto const &s : shifts) {
        for (auto &[a, b] : inputs) {
            uint256_t m = uint256_t{1} << s;
            auto expected = m == 0 ? 0 : mulmod(a, b, m);
            pure_bin_instr_test(
                rt,
                PUSH0,
                [&](Emitter &em) {
                    em.push(m);
                    em.swap(2);
                    em.swap(1);
                    em.mulmod(1000);
                },
                a,
                b,
                expected);
            pure_bin_instr_test(
                rt,
                PUSH0,
                [&](Emitter &em) {
                    em.swap(1);
                    em.push(m);
                    em.swap(2);
                    em.swap(1);
                    em.mulmod(1000);
                },
                a,
                b,
                expected);
        }
    }

    std::vector<uint256_t> const non_shift_mods = {
        uint256_t{31}, clear0, clear234, -uint256_t{31}, -clear0, -clear234};
    for (auto const &m : non_shift_mods) {
        for (auto &[a, b] : inputs) {
            auto expected = m == 0 ? 0 : mulmod(a, b, m);
            pure_bin_instr_test(
                rt,
                PUSH0,
                [&](Emitter &em) {
                    em.push(m);
                    em.swap(2);
                    em.swap(1);
                    em.mulmod(1000);
                },
                a,
                b,
                expected);
            pure_bin_instr_test(
                rt,
                PUSH0,
                [&](Emitter &em) {
                    em.swap(1);
                    em.push(m);
                    em.swap(2);
                    em.swap(1);
                    em.mulmod(1000);
                },
                a,
                b,
                expected);
        }
    }
}

TEST(Emitter, exp)
{
    asmjit::JitRuntime rt;

    {
        // Test exponential_constant_fold_counter_ against the limit.
        // We do so by creating a long sequence of EXP instructions with
        // exponent > 512 and base with popcount != 1, which hits the slow
        // constant folding path that is limited to 500 evaluations.
        std::vector<std::uint8_t> bytes;
        constexpr auto rep_count = 750;
        for (int i = 0; i < rep_count; ++i) {
            bytes.push_back(PUSH0);
            bytes.push_back(PUSH0);
            bytes.push_back(EXP);
            bytes.push_back(POP);
        }
        bytes.push_back(PUSH0);
        bytes.push_back(PUSH0);
        bytes.push_back(RETURN);
        auto ir = basic_blocks::BasicBlocksIR::unsafe_from(std::span{bytes});
        TestEmitter emit{rt, ir.codesize};
        (void)emit.begin_new_block(ir.blocks()[0]);

        for (int i = 0; i < rep_count; ++i) {
            emit.push(513); // some exponent over 512
            emit.push(13); // base (with popcount != 1)
            emit.exp<EvmTraits<EvmRevision::LatestStable>>(
                std::numeric_limits<int32_t>::max());
            emit.pop();
            ASSERT_EQ(
                emit.exponential_constant_fold_counter(),
                i + 1 >= 500 ? 500 : i + 1);
        }

        emit.push(0);
        emit.push(0);
        emit.return_();
        entrypoint_t entry = emit.finish_contract(rt);
        TxContext tx_context{};
        auto ctx = test_context(&tx_context);
        auto const &ret = ctx->result;

        auto stack_memory = test_stack_memory();
        entry(&*ctx, stack_memory.get());

        ASSERT_EQ(
            emit.exponential_constant_fold_counter(),
            500); // Make sure we've hit the limit.
        ASSERT_EQ(ret.status, runtime::StatusCode::Success);
    }

    std::vector<uint256_t> bases = {0, 1, 2, 3, 4};
    for (size_t i = 8; i < 256; i += 8) {
        uint256_t x{uint256_t{1} << i};
        bases.push_back(x - 1);
        bases.push_back(x);
        bases.push_back(x + 1);
    }
    {
        uint256_t x{uint256_t{1} << 255};
        bases.push_back(x - 1);
        bases.push_back(x);
        bases.push_back(x + 1);
    }
    bases.push_back(std::numeric_limits<uint256_t>::max());

    std::vector<uint256_t> exps = {0, 1, 2, 3, 511, 512, 513};
    for (size_t i = 15; i < 256; i += 16) {
        uint256_t x{uint256_t{1} << i};
        exps.push_back(x - 1);
        exps.push_back(x);
        exps.push_back(x + 1);
    }
    exps.push_back(std::numeric_limits<uint256_t>::max());

    for (auto const &b : bases) {
        for (auto const &e : exps) {
            pure_bin_instr_test(
                rt,
                EXP,
                [&](Emitter &em) {
                    (em.exp<EvmTraits<EvmRevision::LatestStable>>(
                        std::numeric_limits<int32_t>::max()));
                },
                {b},
                {e},
                exp({b}, {e}));
            dynamic_gas_test(
                rt,
                EXP,
                [&](Emitter &em) {
                    (em.exp<EvmTraits<EvmRevision::LatestStable>>(
                        std::numeric_limits<int32_t>::max()));
                },
                {b},
                {e},
                runtime::exp_dynamic_gas_cost_multiplier<
                    EvmTraits<EvmRevision::LatestStable>>() *
                    count_significant_bytes(e));
        }
    }
}

TEST(Emitter, and_)
{
    asmjit::JitRuntime rt;
    pure_bin_instr_test(rt, AND, &Emitter::and_, 1, 3, 1);
    pure_bin_instr_test(rt, AND, &Emitter::and_, 2, 1, 0);
    pure_bin_instr_test(
        rt,
        AND,
        &Emitter::and_,
        std::numeric_limits<uint256_t>::max(),
        std::numeric_limits<uint256_t>::max() - 1,
        std::numeric_limits<uint256_t>::max() - 1);
}

TEST(Emitter, and_with_elim_operation)
{
    asmjit::JitRuntime rt;
    uint256_t const x{uint64_t{1} << 63, 3 << 1, 7 << 10, 15 << 20};
    uint256_t y{std::numeric_limits<uint256_t>::max()};
    pure_bin_instr_test(rt, AND, &Emitter::and_, x, y, x & y);
    pure_bin_instr_test(rt, AND, &Emitter::and_, y, x, y & x);
    y[3] = 1 << 20;
    pure_bin_instr_test(rt, AND, &Emitter::and_, x, y, x & y);
    pure_bin_instr_test(rt, AND, &Emitter::and_, y, x, y & x);
    y[1] = 2 << 1;
    pure_bin_instr_test(rt, AND, &Emitter::and_, x, y, x & y);
    pure_bin_instr_test(rt, AND, &Emitter::and_, y, x, y & x);
    y[0] = (uint64_t{1} << 63) | 1;
    pure_bin_instr_test(rt, AND, &Emitter::and_, x, y, x & y);
    pure_bin_instr_test(rt, AND, &Emitter::and_, y, x, y & x);
}

TEST(Emitter, and_identity_left)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, PUSH0, AND});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(10);
    emit.push(std::numeric_limits<uint256_t>::max());
    mov_literal_to_location_type(emit, 0, Emitter::LocationType::AvxReg);
    auto e = emit.get_stack().get(0);
    emit.and_();
    ASSERT_EQ(emit.get_stack().get(0), e);
}

TEST(Emitter, and_identity_right)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, PUSH0, AND});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(std::numeric_limits<uint256_t>::max());
    emit.push(10);
    mov_literal_to_location_type(emit, 1, Emitter::LocationType::AvxReg);
    auto e = emit.get_stack().get(1);
    emit.and_();
    ASSERT_EQ(emit.get_stack().get(0), e);
}

TEST(Emitter, or_)
{
    asmjit::JitRuntime rt;
    pure_bin_instr_test(rt, OR, &Emitter::or_, 1, 3, 3);
    pure_bin_instr_test(rt, OR, &Emitter::or_, 2, 1, 3);
    pure_bin_instr_test(
        rt,
        OR,
        &Emitter::or_,
        std::numeric_limits<uint256_t>::max(),
        std::numeric_limits<uint256_t>::max() - 1,
        std::numeric_limits<uint256_t>::max());
}

TEST(Emitter, or_with_elim_operation)
{
    asmjit::JitRuntime rt;
    uint256_t const x{uint64_t{1} << 63, 3 << 1, 7 << 10, 15 << 20};
    uint256_t y{0};
    pure_bin_instr_test(rt, OR, &Emitter::or_, x, y, x | y);
    pure_bin_instr_test(rt, OR, &Emitter::or_, y, x, y | x);
    y[3] = 10;
    pure_bin_instr_test(rt, OR, &Emitter::or_, x, y, x | y);
    pure_bin_instr_test(rt, OR, &Emitter::or_, y, x, y | x);
    y[1] = std::numeric_limits<uint64_t>::max();
    pure_bin_instr_test(rt, OR, &Emitter::or_, x, y, x | y);
    pure_bin_instr_test(rt, OR, &Emitter::or_, y, x, y | x);
    y[2] = uint64_t{1} << 63;
    pure_bin_instr_test(rt, OR, &Emitter::or_, x, y, x | y);
    pure_bin_instr_test(rt, OR, &Emitter::or_, y, x, y | x);
}

TEST(Emitter, or_identity_left)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, PUSH0, OR});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(10);
    emit.push(0);
    mov_literal_to_location_type(emit, 0, Emitter::LocationType::AvxReg);
    auto e = emit.get_stack().get(0);
    emit.or_();
    ASSERT_EQ(emit.get_stack().get(0), e);
}

TEST(Emitter, or_identity_right)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, PUSH0, AND});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(0);
    emit.push(10);
    mov_literal_to_location_type(emit, 1, Emitter::LocationType::AvxReg);
    auto e = emit.get_stack().get(1);
    emit.or_();
    ASSERT_EQ(emit.get_stack().get(0), e);
}

TEST(Emitter, xor_)
{
    asmjit::JitRuntime rt;
    pure_bin_instr_test(rt, XOR, &Emitter::xor_, 1, 3, 2);
    pure_bin_instr_test(rt, XOR, &Emitter::xor_, 3, 1, 2);
    pure_bin_instr_test(rt, XOR, &Emitter::xor_, 2, 1, 3);
    pure_bin_instr_test(rt, XOR, &Emitter::xor_, 1, 2, 3);
    pure_bin_instr_test(
        rt, XOR, &Emitter::xor_, {0, 1, 1, 0}, {0, 0, 1, 0}, {0, 1, 0, 0});
    pure_bin_instr_test(
        rt, XOR, &Emitter::xor_, {0, 0, 1, 0}, {0, 1, 1, 0}, {0, 1, 0, 0});
    pure_bin_instr_test(
        rt,
        XOR,
        &Emitter::xor_,
        std::numeric_limits<uint256_t>::max(),
        std::numeric_limits<uint256_t>::max() - 1,
        1);
    pure_bin_instr_test(
        rt,
        XOR,
        &Emitter::xor_,
        std::numeric_limits<uint256_t>::max() - 1,
        std::numeric_limits<uint256_t>::max(),
        1);
    pure_bin_instr_test(
        rt,
        XOR,
        &Emitter::xor_,
        std::numeric_limits<uint256_t>::max(),
        0,
        std::numeric_limits<uint256_t>::max());
    pure_bin_instr_test(
        rt,
        XOR,
        &Emitter::xor_,
        0,
        std::numeric_limits<uint256_t>::max(),
        std::numeric_limits<uint256_t>::max());
}

TEST(Emitter, xor_same)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, DUP1, XOR});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(0);
    emit.dup(1);
    mov_literal_to_location_type(emit, 0, Emitter::LocationType::AvxReg);
    auto e0 = emit.get_stack().get(0);
    auto e1 = emit.get_stack().get(1);
    ASSERT_EQ(e0, e1);
    emit.xor_();
    ASSERT_EQ(emit.get_stack().get(0)->literal()->value, uint256_t{0});
}

TEST(Emitter, eq)
{
    asmjit::JitRuntime rt;
    pure_bin_instr_test(rt, EQ, &Emitter::eq, 0, 0, 1);
    pure_bin_instr_test(rt, EQ, &Emitter::eq, 1, 1, 1);
    pure_bin_instr_test(rt, EQ, &Emitter::eq, 1, 0, 0);
    pure_bin_instr_test(rt, EQ, &Emitter::eq, 0, 1, 0);
    pure_bin_instr_test(rt, EQ, &Emitter::eq, {0, 1}, 0, 0);
    pure_bin_instr_test(rt, EQ, &Emitter::eq, 0, {0, 1}, 0);
    pure_bin_instr_test(rt, EQ, &Emitter::eq, {1, 1}, {0, 1}, 0);
    pure_bin_instr_test(rt, EQ, &Emitter::eq, {0, 1}, {1, 1}, 0);
    pure_bin_instr_test(rt, EQ, &Emitter::eq, {0, 0, 1, 0}, {0, 0, 1, 0}, 1);
    pure_bin_instr_test(rt, EQ, &Emitter::eq, {0, 0, 1, 0}, {0, 0, 3, 0}, 0);
    pure_bin_instr_test(rt, EQ, &Emitter::eq, {0, 0, 3, 0}, {0, 0, 1, 0}, 0);
    pure_bin_instr_test(
        rt,
        EQ,
        &Emitter::eq,
        std::numeric_limits<uint256_t>::max(),
        std::numeric_limits<uint256_t>::max() - 1,
        0);
    pure_bin_instr_test(
        rt,
        EQ,
        &Emitter::eq,
        std::numeric_limits<uint256_t>::max() - 1,
        std::numeric_limits<uint256_t>::max(),
        0);
    pure_bin_instr_test(
        rt,
        EQ,
        &Emitter::eq,
        std::numeric_limits<uint256_t>::max(),
        std::numeric_limits<uint256_t>::max(),
        1);
}

TEST(Emitter, eq_same)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, DUP1, EQ});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(0);
    emit.dup(1);
    mov_literal_to_location_type(emit, 0, Emitter::LocationType::AvxReg);
    auto e0 = emit.get_stack().get(0);
    auto e1 = emit.get_stack().get(1);
    ASSERT_EQ(e0, e1);
    emit.eq();
    ASSERT_EQ(emit.get_stack().get(0)->literal()->value, uint256_t{1});
}

TEST(Emitter, byte)
{
    asmjit::JitRuntime rt;
    pure_bin_instr_test(rt, BYTE, &Emitter::byte, 31, 1, 1);
    pure_bin_instr_test(
        rt,
        BYTE,
        &Emitter::byte,
        0,
        {0x3333333333333333,
         0x2222222222222222,
         0x1111111111111111,
         0x8877665544332211},
        0x88);
    pure_bin_instr_test(
        rt, BYTE, &Emitter::byte, 8, {0, 0, 0x8877665544332211, 0}, 0x88);
    pure_bin_instr_test(
        rt, BYTE, &Emitter::byte, 17, {0, 0x8877665544332211, 0, 0}, 0x77);
    pure_bin_instr_test(
        rt, BYTE, &Emitter::byte, 26, {0x8877665544332211, 0, 0, 0}, 0x66);
    pure_bin_instr_test(
        rt, BYTE, &Emitter::byte, 4, {0, 0, 0, 0x8877665544332211}, 0x44);
    pure_bin_instr_test(rt, BYTE, &Emitter::byte, 32, {-1, -1, -1, -1}, 0);
    pure_bin_instr_test(
        rt,
        BYTE,
        &Emitter::byte,
        std::numeric_limits<uint256_t>::max(),
        {-1, -1, -1, -1},
        0);
    uint256_t value{
        0x0807060504030201,
        0x100f0e0d0c0b0a09,
        0x8887868584838281,
        0x908f8e8d8c8b8a89};
    for (uint64_t i = 0; i <= 32; i += 1) {
        uint256_t indices[5] = {
            i,
            i | (uint256_t{1} << 65),
            i | (uint256_t{1} << 128),
            i | (uint256_t{1} << 224),
            i | (uint256_t{1} << 255)};
        for (auto const &i : indices) {
            pure_bin_instr_test(
                rt, BYTE, &Emitter::byte, i, value, byte(i, value));
        }
    }
}

TEST(Emitter, signextend)
{
    asmjit::JitRuntime rt;
    pure_bin_instr_test(
        rt, SIGNEXTEND, &Emitter::signextend, 0, 255, {-1, -1, -1, -1});
    pure_bin_instr_test(
        rt,
        SIGNEXTEND,
        &Emitter::signextend,
        1,
        0x8000,
        {-1 & ~0x7fff, -1, -1, -1});
    pure_bin_instr_test(
        rt, SIGNEXTEND, &Emitter::signextend, 1, 0x7000, 0x7000);
    pure_bin_instr_test(
        rt,
        SIGNEXTEND,
        &Emitter::signextend,
        25,
        {0, 0, 0, 0xff00},
        {0, 0, 0, ~0xff});
    pure_bin_instr_test(
        rt,
        SIGNEXTEND,
        &Emitter::signextend,
        25,
        {0, 0, 0, 0x7f00},
        {0, 0, 0, 0x7f00});
    pure_bin_instr_test(
        rt, SIGNEXTEND, &Emitter::signextend, 31, {0, 0, 0, -1}, {0, 0, 0, -1});
    pure_bin_instr_test(
        rt, SIGNEXTEND, &Emitter::signextend, 32, {0, 0, 0, -1}, {0, 0, 0, -1});

    uint256_t bits = {
        0x5756555453525150,
        0x5f5e5d5c5b5a5958,
        0xa7a6a5a4a3a2a1a0,
        0xafaeadacabaaa9a8};
    for (size_t i = 0; i <= 32; i++) {
        pure_bin_instr_test(
            rt, SIGNEXTEND, &Emitter::signextend, i, bits, signextend(i, bits));
        pure_bin_instr_test(
            rt,
            SIGNEXTEND,
            &Emitter::signextend,
            i,
            ~bits,
            signextend(i, ~bits));
    }
}

TEST(Emitter, shl)
{
    asmjit::JitRuntime rt;
    pure_bin_instr_test(rt, SHL, &Emitter::shl, 3, 1, 1 << 3);
    pure_bin_instr_test(
        rt,
        SHL,
        &Emitter::shl,
        255,
        1,
        {0, 0, 0, static_cast<uint64_t>(1) << 63});
    pure_bin_instr_test(
        rt,
        SHL,
        &Emitter::shl,
        63,
        ~static_cast<uint64_t>(0),
        {static_cast<uint64_t>(1) << 63,
         ~(static_cast<uint64_t>(1) << 63),
         0,
         0});
    pure_bin_instr_test(
        rt,
        SHL,
        &Emitter::shl,
        127,
        std::numeric_limits<uint256_t>::max(),
        {0,
         static_cast<uint64_t>(1) << 63,
         ~static_cast<uint64_t>(0),
         ~static_cast<uint64_t>(0)});
    pure_bin_instr_test(
        rt, SHL, &Emitter::shl, 256, std::numeric_limits<uint256_t>::max(), 0);
    pure_bin_instr_test(
        rt, SHL, &Emitter::shl, 257, std::numeric_limits<uint256_t>::max(), 0);

    uint256_t value{
        0x0807060504030201,
        0x100f0e0d0c0b0a09,
        0x8887868584838281,
        0x908f8e8d8c8b8a89};
    for (uint64_t i = 0; i <= 260; ++i) {
        uint256_t shifts[5] = {
            i,
            i | (uint256_t{1} << 65),
            i | (uint256_t{1} << 128),
            i | (uint256_t{1} << 224),
            i | (uint256_t{1} << 255)};
        for (auto const &s : shifts) {
            pure_bin_instr_test(rt, SHL, &Emitter::shl, s, value, value << s);
        }
    }
}

TEST(Emitter, shl_identity)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, PUSH0, SHL});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(2);
    emit.push(0);
    mov_literal_to_location_type(emit, 0, Emitter::LocationType::GeneralReg);
    auto e = emit.get_stack().get(0);
    emit.shl();
    ASSERT_EQ(emit.get_stack().get(0), e);
}

TEST(Emitter, shl_0)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, PUSH0, SHL});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(0);
    emit.push(2);
    mov_literal_to_location_type(emit, 1, Emitter::LocationType::GeneralReg);
    auto e = emit.get_stack().get(0);
    emit.shl();
    ASSERT_EQ(emit.get_stack().get(0), e);
}

TEST(Emitter, shr)
{
    asmjit::JitRuntime rt;
    pure_bin_instr_test(rt, SHR, &Emitter::shr, 1, 2, 1);
    pure_bin_instr_test(
        rt,
        SHR,
        &Emitter::shr,
        63,
        {0, -1, 0, 0},
        {~static_cast<uint64_t>(0) - 1, 1, 0, 0});
    pure_bin_instr_test(
        rt,
        SHR,
        &Emitter::shr,
        127,
        std::numeric_limits<uint256_t>::max(),
        {~static_cast<uint64_t>(0), ~static_cast<uint64_t>(0), 1, 0});
    pure_bin_instr_test(
        rt, SHR, &Emitter::shr, 256, std::numeric_limits<uint256_t>::max(), 0);
    pure_bin_instr_test(
        rt, SHR, &Emitter::shr, 257, std::numeric_limits<uint256_t>::max(), 0);

    uint256_t value{
        0x0807060504030201,
        0x100f0e0d0c0b0a09,
        0x8887868584838281,
        0x908f8e8d8c8b8a89};
    for (uint64_t i = 0; i <= 260; ++i) {
        uint256_t shifts[5] = {
            i,
            i | (uint256_t{1} << 65),
            i | (uint256_t{1} << 128),
            i | (uint256_t{1} << 224),
            i | (uint256_t{1} << 255)};
        for (auto const &s : shifts) {
            pure_bin_instr_test(rt, SHR, &Emitter::shr, s, value, value >> s);
        }
    }
}

TEST(Emitter, shr_identity)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, PUSH0, SHR});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(2);
    emit.push(0);
    mov_literal_to_location_type(emit, 0, Emitter::LocationType::GeneralReg);
    auto e = emit.get_stack().get(0);
    emit.shr();
    ASSERT_EQ(emit.get_stack().get(0), e);
}

TEST(Emitter, shr_0)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, PUSH0, SHR});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(0);
    emit.push(2);
    mov_literal_to_location_type(emit, 1, Emitter::LocationType::GeneralReg);
    auto e = emit.get_stack().get(0);
    emit.shr();
    ASSERT_EQ(emit.get_stack().get(0), e);
}

TEST(Emitter, sar)
{
    asmjit::JitRuntime rt;
    pure_bin_instr_test(rt, SAR, &Emitter::sar, 1, 2, 1);
    pure_bin_instr_test(
        rt,
        SAR,
        &Emitter::sar,
        63,
        {0, -1, 0, 0},
        {~static_cast<uint64_t>(0) - 1, 1, 0, 0});
    pure_bin_instr_test(
        rt,
        SAR,
        &Emitter::sar,
        63,
        {0, -1, 0, -1},
        {~static_cast<uint64_t>(0) - 1,
         1,
         ~static_cast<uint64_t>(0) - 1,
         ~static_cast<uint64_t>(0)});
    pure_bin_instr_test(
        rt,
        SAR,
        &Emitter::sar,
        127,
        std::numeric_limits<uint256_t>::max(),
        std::numeric_limits<uint256_t>::max());
    pure_bin_instr_test(
        rt,
        SAR,
        &Emitter::sar,
        256,
        std::numeric_limits<uint256_t>::max(),
        std::numeric_limits<uint256_t>::max());
    pure_bin_instr_test(
        rt,
        SAR,
        &Emitter::sar,
        257,
        std::numeric_limits<uint256_t>::max(),
        std::numeric_limits<uint256_t>::max());
    pure_bin_instr_test(
        rt,
        SAR,
        &Emitter::sar,
        256,
        {0, 0, 0, ~(static_cast<uint64_t>(1) << 63)},
        0);
    pure_bin_instr_test(
        rt,
        SAR,
        &Emitter::sar,
        257,
        {0, 0, 0, ~(static_cast<uint64_t>(1) << 63)},
        0);

    uint256_t value{
        0x0807060504030201,
        0x100f0e0d0c0b0a09,
        0x8887868584838281,
        0x908f8e8d8c8b8a89};
    for (uint64_t i = 0; i <= 260; ++i) {
        uint256_t shifts[5] = {
            i,
            i | (uint256_t{1} << 65),
            i | (uint256_t{1} << 128),
            i | (uint256_t{1} << 224),
            i | (uint256_t{1} << 255)};
        for (auto const &s : shifts) {
            pure_bin_instr_test(
                rt, SAR, &Emitter::sar, s, value, sar(s, value));
            pure_bin_instr_test(
                rt, SAR, &Emitter::sar, s, ~value, sar(s, ~value));
        }
    }
}

TEST(Emitter, sar_identity)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, PUSH0, SAR});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(2);
    emit.push(0);
    mov_literal_to_location_type(emit, 0, Emitter::LocationType::GeneralReg);
    auto e = emit.get_stack().get(0);
    emit.sar();
    ASSERT_EQ(emit.get_stack().get(0), e);
}

TEST(Emitter, sar_0)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, PUSH0, SAR});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(0);
    emit.push(2);
    mov_literal_to_location_type(emit, 1, Emitter::LocationType::GeneralReg);
    auto e = emit.get_stack().get(0);
    emit.sar();
    ASSERT_EQ(emit.get_stack().get(0), e);
}

TEST(Emitter, sar_max)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, PUSH0, SAR});
    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(std::numeric_limits<uint256_t>::max());
    emit.push(2);
    mov_literal_to_location_type(emit, 1, Emitter::LocationType::GeneralReg);
    auto e = emit.get_stack().get(0);
    emit.sar();
    ASSERT_EQ(emit.get_stack().get(0), e);
}

TEST(Emitter, shift_literal_by_non_literal_without_free_general_reg)
{
    asmjit::JitRuntime rt;
    uint256_t const value{
        0x0807060504030201,
        0x100f0e0d0c0b0a09,
        0x8887868584838281,
        0x908f8e8d8c8b8a89};

    auto const test = [&](EvmOpCode const opcode,
                          PureEmitterInstrPtr const instr,
                          uint256_t const &shift,
                          uint256_t const &expected) {
        auto ir = basic_blocks::BasicBlocksIR::unsafe_from(
            {PUSH0, PUSH0, PUSH0, PUSH0, PUSH0, opcode, PUSH0, RETURN});
        TestEmitter emit{rt, ir.codesize};
        (void)emit.begin_new_block(ir.blocks()[0]);
        for (int32_t i = 0; i < 3; ++i) {
            emit.push(i);
            mov_literal_to_location_type(
                emit, i, Emitter::LocationType::GeneralReg);
        }
        ASSERT_FALSE(emit.get_stack().has_free_general_reg());
        emit.push(value);
        emit.push(shift);
        mov_literal_to_location_type(emit, 4, Emitter::LocationType::AvxReg);
        (emit.*instr)();
        emit.push(0);
        emit.return_();

        entrypoint_t entry = emit.finish_contract(rt);
        TxContext tx_context{};
        auto ctx = test_context(&tx_context);
        auto const &ret = ctx->result;
        auto stack_memory = test_stack_memory();
        entry(&*ctx, stack_memory.get());

        ASSERT_EQ(ret.status, runtime::StatusCode::Success);
        ASSERT_EQ(load_le<uint256_t>(ret.size), expected);
    };

    for (uint64_t const s : {0u, 1u, 63u, 129u, 255u, 256u}) {
        test(SHL, &Emitter::shl, s, value << s);
        test(SHR, &Emitter::shr, s, value >> s);
        test(SAR, &Emitter::sar, s, sar(s, value));
    }
}

namespace
{
    // Checks that rbx, which holds the context pointer, is written only by
    // the prologue and the epilogue.
    void expect_rbx_written_only_on_entry_and_exit(std::string const &path)
    {
        static std::regex const rbx_dst{
            R"(^\s*([a-z0-9]+)\s+(rbx|ebx|bx|bl)\b([^;]*))"};
        std::ifstream in{path};
        ASSERT_TRUE(in.is_open()) << path;
        std::vector<std::string> writes;
        size_t pushes = 0;
        for (std::string line; std::getline(in, line);) {
            std::smatch m;
            if (!std::regex_search(line, m, rbx_dst)) {
                continue;
            }
            if (m[1] == "push") {
                ++pushes;
                continue;
            }
            auto rest = m[3].str();
            rest.erase(rest.find_last_not_of(" \t") + 1);
            writes.push_back(
                std::format("{} {}{}", m[1].str(), m[2].str(), rest));
        }
        EXPECT_EQ(pushes, 1) << path;
        EXPECT_EQ(writes, (std::vector<std::string>{"mov rbx, rdi", "pop rbx"}))
            << path;
    }

    // Runs `body` with every general register holding a live value. `body`
    // leaves the stack as `live..., result` and returns the number of live
    // values, which are added to the result to check that they survived.
    struct WithoutFreeGeneralRegResult
    {
        uint256_t value;
        int64_t gas_used;
    };

    WithoutFreeGeneralRegResult run_without_free_general_reg(
        asmjit::JitRuntime &rt,
        std::function<int32_t(TestEmitter &)> const &body)
    {
        auto ir = basic_blocks::BasicBlocksIR::unsafe_from(
            {PUSH0, PUSH0, PUSH0, PUSH0, PUSH0, PUSH0, PUSH0, PUSH0, RETURN});
        auto const log_path =
            std::filesystem::temp_directory_path() /
            std::format(
                "monad_vm_rbx_test_{}_{}.s", ::getpid(), test_emitter_ix++);
        auto const log_path_str = log_path.string();
        CompilerConfig config{};
        config.asm_log_path = log_path_str.c_str();

        uint256_t value{};
        int64_t gas_used{};
        {
            TestEmitter emit{rt, ir.codesize, config};
            (void)emit.begin_new_block(ir.blocks()[0]);
            auto const live_count = body(emit);
            for (int32_t i = 0; i < live_count; ++i) {
                emit.add();
            }
            emit.push(0);
            emit.return_();
            entrypoint_t entry = emit.finish_contract(rt);

            TxContext tx_context{};
            int64_t const gas_remaining = (uint64_t{1} << 63) - 1;
            auto ctx = test_context(&tx_context, gas_remaining);
            auto stack_memory = test_stack_memory();
            entry(&*ctx, stack_memory.get());

            EXPECT_EQ(ctx->result.status, runtime::StatusCode::Success);
            value = load_le<uint256_t>(ctx->result.size);
            gas_used = gas_remaining - ctx->gas_remaining;
        }
        expect_rbx_written_only_on_entry_and_exit(log_path_str);
        std::filesystem::remove(log_path);
        return {value, gas_used};
    }

    uint256_t const live_values[3] = {
        {0x0102030405060708,
         0x1112131415161718,
         0x2122232425262728,
         0x3132333435363738},
        {0x4142434445464748,
         0x5152535455565758,
         0x6162636465666768,
         0x7172737475767778},
        {0x8182838485868788,
         0x9192939495969798,
         0xa1a2a3a4a5a6a7a8,
         0xb1b2b3b4b5b6b7b8}};

    // Pushes `n` live values, each in a general register.
    void push_live_general_regs(TestEmitter &emit, int32_t const n)
    {
        for (int32_t i = 0; i < n; ++i) {
            emit.push(live_values[i]);
            mov_literal_to_location_type(
                emit,
                emit.get_stack().top_index(),
                Emitter::LocationType::GeneralReg);
        }
    }

    uint256_t live_sum(int32_t const n)
    {
        uint256_t sum{};
        for (int32_t i = 0; i < n; ++i) {
            sum += live_values[i];
        }
        return sum;
    }

    void push_at(
        TestEmitter &emit, uint256_t const &x, Emitter::LocationType const loc)
    {
        emit.push(x);
        if (loc != Emitter::LocationType::Literal) {
            mov_literal_to_location_type(
                emit, emit.get_stack().top_index(), loc);
        }
    }
}

TEST(Emitter, signextend_general_reg_without_free_general_reg)
{
    asmjit::JitRuntime rt;
    uint256_t const src{
        0x8786858483828180,
        0x8f8e8d8c8b8a8988,
        0x9796959493929190,
        0x9f9e9d9c9b9a9998};
    for (uint64_t const ix : {0u, 9u, 17u, 30u, 31u, 40u}) {
        auto const r = run_without_free_general_reg(rt, [&](auto &emit) {
            push_live_general_regs(emit, 2);
            push_at(emit, src, Emitter::LocationType::GeneralReg);
            EXPECT_FALSE(emit.get_stack().has_free_general_reg());
            push_at(emit, ix, Emitter::LocationType::AvxReg);
            emit.signextend();
            return 2;
        });
        EXPECT_EQ(r.value, signextend(ix, src) + live_sum(2)) << ix;
    }
}

TEST(Emitter, signextend_literal_without_free_general_reg)
{
    asmjit::JitRuntime rt;
    uint256_t const src{
        0x0706050403020100,
        0x8f8e8d8c8b8a8988,
        0x1716151413121110,
        0x9f9e9d9c9b9a9998};
    for (uint64_t const ix : {0u, 9u, 17u, 30u, 31u, 40u}) {
        auto const r = run_without_free_general_reg(rt, [&](auto &emit) {
            push_live_general_regs(emit, 3);
            EXPECT_FALSE(emit.get_stack().has_free_general_reg());
            push_at(emit, src, Emitter::LocationType::Literal);
            push_at(emit, ix, Emitter::LocationType::AvxReg);
            emit.signextend();
            return 3;
        });
        EXPECT_EQ(r.value, signextend(ix, src) + live_sum(3)) << ix;
    }
}

TEST(Emitter, shift_without_free_general_reg)
{
    asmjit::JitRuntime rt;
    uint256_t const value{
        0x0807060504030201,
        0x100f0e0d0c0b0a09,
        0x8887868584838281,
        0x908f8e8d8c8b8a89};
    using ShiftInstr = void (Emitter::*)();
    auto const test = [&](ShiftInstr const instr,
                          Emitter::LocationType const value_loc,
                          uint64_t const s,
                          uint256_t const &expected) {
        // A literal value leaves all three general registers to live
        // values. A value in a general register takes one of them.
        int32_t const live_count =
            value_loc == Emitter::LocationType::Literal ? 3 : 2;
        auto const r = run_without_free_general_reg(rt, [&](auto &emit) {
            push_live_general_regs(emit, live_count);
            push_at(emit, value, value_loc);
            EXPECT_FALSE(emit.get_stack().has_free_general_reg());
            push_at(emit, s, Emitter::LocationType::AvxReg);
            (emit.*instr)();
            return live_count;
        });
        EXPECT_EQ(r.value, expected + live_sum(live_count))
            << Emitter::location_type_to_string(value_loc) << " " << s;
    };
    for (auto const loc :
         {Emitter::LocationType::Literal, Emitter::LocationType::GeneralReg}) {
        for (uint64_t const s : {0u, 1u, 63u, 64u, 129u, 200u, 255u, 256u}) {
            test(&Emitter::shl, loc, s, value << s);
            test(&Emitter::shr, loc, s, value >> s);
            test(&Emitter::sar, loc, s, sar(s, value));
        }
    }
}

TEST(Emitter, exp_byte_width_without_free_general_reg)
{
    asmjit::JitRuntime rt;
    using traits = EvmTraits<EvmRevision::LatestStable>;
    for (uint256_t const exponent :
         {uint256_t{1},
          uint256_t{0x100},
          uint256_t{0, 1},
          uint256_t{0, 0, 0x8000},
          uint256_t{0, 0, 0, 1},
          std::numeric_limits<uint256_t>::max()}) {
        auto const r = run_without_free_general_reg(rt, [&](auto &emit) {
            push_live_general_regs(emit, 2);
            push_at(emit, exponent, Emitter::LocationType::GeneralReg);
            EXPECT_FALSE(emit.get_stack().has_free_general_reg());
            push_at(emit, 1, Emitter::LocationType::Literal);
            emit.template exp<traits>(std::numeric_limits<int32_t>::max());
            return 2;
        });
        EXPECT_EQ(r.value, 1 + live_sum(2)) << std::format("{}", exponent);
        EXPECT_EQ(
            r.gas_used,
            50 * static_cast<int64_t>(count_significant_bytes(exponent)))
            << std::format("{}", exponent);
    }
}

TEST(Emitter, mulmod_by_general_reg_without_free_general_reg)
{
    asmjit::JitRuntime rt;
    uint256_t const a{
        0x123456789abcdef1,
        0x23456789abcdef12,
        0x3456789abcdef123,
        0x456789abcdef1234};
    uint256_t const b{
        0xfedcba9876543210,
        0xedcba9876543210f,
        0xdcba9876543210fe,
        0xcba9876543210fed};
    uint256_t const modulus = uint256_t{1} << 128;
    uint256_t const expected = ((a * b) & (modulus - 1)) + a + b + live_sum(1);

    // `live_values[0]`, `a` and `b` take all three general registers. Moving
    // them to general registers in each order puts the rdx register in each
    // of the roles: the destination (which takes the register of the live
    // value), `a` and `b`.
    std::array<int32_t, 3> order{0, 1, 2};
    do {
        auto const r = run_without_free_general_reg(rt, [&](auto &emit) {
            emit.push(live_values[0]);
            emit.push(a);
            emit.push(b);
            for (auto const i : order) {
                mov_literal_to_location_type(
                    emit, i, Emitter::LocationType::GeneralReg);
            }
            EXPECT_FALSE(emit.get_stack().has_free_general_reg());
            emit.push(modulus);
            emit.dup(2);
            emit.dup(4);
            emit.mulmod(std::numeric_limits<int32_t>::max());
            return 3;
        });
        EXPECT_EQ(r.value, expected) << order[0] << order[1] << order[2];
    }
    while (std::ranges::next_permutation(order).found);
}

TEST(Emitter, clz)
{
    asmjit::JitRuntime rt;

    // Test zero case
    pure_una_instr_test<EvmTraits<EvmRevision::Osaka>>(
        rt, CLZ, &Emitter::clz, 0, 256);

    // Test all leading zeros
    for (uint64_t i = 0; i < 256; ++i) {
        // 1 hot bit at different positions
        uint256_t value{uint256_t{1} << (255 - i)};
        pure_una_instr_test<EvmTraits<EvmRevision::Osaka>>(
            rt, CLZ, &Emitter::clz, value, countl_zero(value));

        // All ones except leading zeros
        value = ~uint256_t{0} >> i;
        pure_una_instr_test<EvmTraits<EvmRevision::Osaka>>(
            rt, CLZ, &Emitter::clz, value, countl_zero(value));

        // Test with some random bits set after the leading one
        value = value | (uint256_t{0xDEADBEEF} << (i * 4));
        pure_una_instr_test<EvmTraits<EvmRevision::Osaka>>(
            rt, CLZ, &Emitter::clz, value, countl_zero(value));
    }
}

TEST(Emitter, clz_without_free_regs)
{
    asmjit::JitRuntime rt;

    auto const test = [&](Emitter::LocationType loc, uint256_t const &value) {
        std::vector<uint8_t> bytecode(
            1 + GENERAL_REG_COUNT + AVX_REG_COUNT, PUSH0);
        for (auto const op : {CLZ, PUSH0, RETURN}) {
            bytecode.push_back(op);
        }
        auto ir = basic_blocks::BasicBlocksIR::unsafe_from<
            EvmTraits<EvmRevision::Osaka>>(std::move(bytecode));
        TestEmitter emit{rt, ir.codesize};
        (void)emit.begin_new_block(ir.blocks()[0]);

        // The input takes the first register of its kind, which is the first
        // candidate for spilling.
        emit.push(value);
        mov_literal_to_location_type(emit, 0, loc);
        int32_t const general_reg_count =
            GENERAL_REG_COUNT - (loc == Emitter::LocationType::GeneralReg);
        int32_t const avx_reg_count =
            AVX_REG_COUNT - (loc == Emitter::LocationType::AvxReg);
        int32_t i = 1;
        for (; i <= general_reg_count; ++i) {
            emit.push(i);
            mov_literal_to_location_type(
                emit, i, Emitter::LocationType::GeneralReg);
        }
        for (; i <= general_reg_count + avx_reg_count; ++i) {
            emit.push(i);
            mov_literal_to_location_type(
                emit, i, Emitter::LocationType::AvxReg);
        }
        ASSERT_FALSE(emit.get_stack().has_free_general_reg());
        ASSERT_FALSE(emit.get_stack().has_free_avx_reg());
        emit.swap(static_cast<uint8_t>(i - 1));

        auto const input = emit.get_stack().get(i - 1);
        emit.clz();
        if (loc == Emitter::LocationType::AvxReg) {
            ASSERT_TRUE(input->avx_reg().has_value());
        }
        emit.push(0);
        emit.return_();

        entrypoint_t entry = emit.finish_contract(rt);
        TxContext tx_context{};
        auto ctx = test_context(&tx_context);
        auto const &ret = ctx->result;
        auto stack_memory = test_stack_memory();
        entry(&*ctx, stack_memory.get());

        ASSERT_EQ(ret.status, runtime::StatusCode::Success);
        ASSERT_EQ(load_le<uint256_t>(ret.size), countl_zero(value));
    };

    for (auto const loc :
         {Emitter::LocationType::StackOffset,
          Emitter::LocationType::GeneralReg,
          Emitter::LocationType::AvxReg}) {
        for (auto const n : {0u, 100u, 256u}) {
            test(loc, std::numeric_limits<uint256_t>::max() >> n);
        }
    }
}

TEST(Emitter, clz_with_deferred_comparison)
{
    auto ir =
        basic_blocks::BasicBlocksIR::unsafe_from<EvmTraits<EvmRevision::Osaka>>(
            {PUSH0, PUSH0, PUSH0, LT, SWAP1, CLZ, RETURN});
    asmjit::JitRuntime rt;

    for (auto const loc : all_locations) {
        for (auto const &[a, b] : {std::pair{1, 2}, std::pair{2, 1}}) {
            TestEmitter emit{rt, ir.codesize};
            (void)emit.begin_new_block(ir.blocks()[0]);
            emit.push(std::numeric_limits<uint256_t>::max());
            mov_literal_to_location_type(emit, 0, loc);
            emit.push(b);
            mov_literal_to_location_type(
                emit, 1, Emitter::LocationType::StackOffset);
            emit.push(a);
            emit.lt();
            emit.swap(1);
            ASSERT_TRUE(emit.get_stack().has_deferred_comparison_at(0));
            emit.clz();
            emit.return_();

            entrypoint_t entry = emit.finish_contract(rt);
            TxContext tx_context{};
            auto ctx = test_context(&tx_context);
            auto const &ret = ctx->result;
            auto stack_memory = test_stack_memory();
            entry(&*ctx, stack_memory.get());

            ASSERT_EQ(ret.status, runtime::StatusCode::Success);
            ASSERT_EQ(load_le<uint256_t>(ret.offset), 0);
            ASSERT_EQ(load_le<uint256_t>(ret.size), a < b);
        }
    }
}

TEST(Emitter, call_runtime_pure)
{
    asmjit::JitRuntime rt;
    pure_bin_instr_test(
        rt, DIV, [](Emitter &emit) { emit.udiv(0); }, 1000, 4, 250);
}

TEST(Emitter, call_runtime_impl)
{
    asmjit::JitRuntime rt;
    pure_bin_instr_test(
        rt,
        EXP,
        [](Emitter &emit) {
            emit.exp<EvmTraits<constants::EARLIEST_SUPPORTED_EVM_FORK>>(0);
        },
        10,
        20,
        100000000000000000000_u256);
}

TEST(Emitter, call_runtime_12_arg_fun)
{
    static_assert(Emitter::MAX_RUNTIME_ARGS == 12);
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from(
        {PUSH0,
         PUSH0,
         PUSH0,
         PUSH0,
         PUSH0,
         PUSH0,
         PUSH0,
         PUSH0,
         PUSH0,
         PUSH0,
         CALL,
         RETURN});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    for (int32_t i = 0; i < 10; ++i) {
        emit.push(i);
        mov_literal_to_location_type(emit, i, Emitter::LocationType::AvxReg);
    }
    emit.call_runtime(10, true, runtime_test_12_arg_fun);
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context, 10);
    auto const &ret = ctx->result;

    auto stack_memory = test_stack_memory();
    entry(&*ctx, stack_memory.get());

    ASSERT_EQ(load_le<uint256_t>(ret.offset), 5);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 0);
}

TEST(Emitter, call_runtime_11_arg_fun)
{
    static_assert(Emitter::MAX_RUNTIME_ARGS == 12);
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from(
        {PUSH0,
         PUSH0,
         PUSH0,
         PUSH0,
         PUSH0,
         PUSH0,
         PUSH0,
         PUSH0,
         PUSH0,
         CALL,
         RETURN});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    for (int32_t i = 0; i < 9; ++i) {
        emit.push(i);
        mov_literal_to_location_type(emit, i, Emitter::LocationType::AvxReg);
    }
    emit.call_runtime(9, true, runtime_test_11_arg_fun);
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context, 10);
    auto const &ret = ctx->result;

    auto stack_memory = test_stack_memory();
    entry(&*ctx, stack_memory.get());

    ASSERT_EQ(load_le<uint256_t>(ret.offset), 5);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 0);
}

TEST(Emitter, runtime_exit)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from(
        {PUSH0, PUSH0, PUSH0, EXP, RETURN});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(0);
    emit.push(300);
    emit.push(10);
    emit.call_runtime(
        9, true, runtime::exp<EvmTraits<EvmRevision::LatestStable>>);
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context, 99);
    auto const &ret = ctx->result;

    auto stack_memory = test_stack_memory();
    entry(&*ctx, stack_memory.get());

    ASSERT_EQ(ret.status, runtime::StatusCode::OutOfGas);
}

TEST(Emitter, address)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({ADDRESS, ADDRESS});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.address();
    emit.address();
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    for (uint8_t i = 0; i < 20; ++i) {
        ctx->env.recipient.bytes[19 - i] = i + 1;
    }
    uint256_t result;
    uint8_t *result_bytes = as_bytes(result);
    for (uint8_t i = 0; i < 20; ++i) {
        result_bytes[i] = i + 1;
    }

    entry(&*ctx, nullptr);

    ASSERT_EQ(load_le<uint256_t>(ret.offset), result);
    ASSERT_EQ(load_le<uint256_t>(ret.size), result);
}

TEST(Emitter, origin)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({ORIGIN, ORIGIN});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.origin();
    emit.origin();
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    tx_context.tx_origin.bytes[18] = 2;

    entry(&*ctx, nullptr);

    ASSERT_EQ(load_le<uint256_t>(ret.offset), 0x200);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 0x200);
}

TEST(Emitter, gasprice)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({GASPRICE, GASPRICE});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.gasprice();
    emit.gasprice();
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    tx_context.tx_gas_price.bytes[30] = 3;

    entry(&*ctx, nullptr);

    ASSERT_EQ(load_le<uint256_t>(ret.offset), 0x300);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 0x300);
}

TEST(Emitter, gaslimit)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({GASLIMIT, GASLIMIT});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.gaslimit();
    emit.gaslimit();
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    tx_context.block_gas_limit = 4;

    entry(&*ctx, nullptr);

    ASSERT_EQ(load_le<uint256_t>(ret.offset), 4);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 4);
}

TEST(Emitter, coinbase)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({COINBASE, COINBASE});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.coinbase();
    emit.coinbase();
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    tx_context.block_coinbase.bytes[18] = 5;

    entry(&*ctx, nullptr);

    ASSERT_EQ(load_le<uint256_t>(ret.offset), 0x500);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 0x500);
}

TEST(Emitter, timestamp)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({TIMESTAMP, TIMESTAMP});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.timestamp();
    emit.timestamp();
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    tx_context.block_timestamp = 6;

    entry(&*ctx, nullptr);

    ASSERT_EQ(load_le<uint256_t>(ret.offset), 6);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 6);
}

TEST(Emitter, number)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({NUMBER, NUMBER});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.number();
    emit.number();
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    tx_context.block_number = 7;

    entry(&*ctx, nullptr);

    ASSERT_EQ(load_le<uint256_t>(ret.offset), 7);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 7);
}

TEST(Emitter, prevrandao)
{
    auto ir =
        basic_blocks::BasicBlocksIR::unsafe_from({DIFFICULTY, DIFFICULTY});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.prevrandao();
    emit.prevrandao();
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    tx_context.block_prev_randao.bytes[30] = 8;

    entry(&*ctx, nullptr);

    ASSERT_EQ(load_le<uint256_t>(ret.offset), 0x800);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 0x800);
}

TEST(Emitter, chainid)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({CHAINID, CHAINID});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.chainid();
    emit.chainid();
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    tx_context.chain_id.bytes[30] = 9;

    entry(&*ctx, nullptr);

    ASSERT_EQ(load_le<uint256_t>(ret.offset), 0x900);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 0x900);
}

TEST(Emitter, basefee)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({BASEFEE, BASEFEE});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.basefee();
    emit.basefee();
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    tx_context.block_base_fee.bytes[30] = 0xa;

    entry(&*ctx, nullptr);

    ASSERT_EQ(load_le<uint256_t>(ret.offset), 0xa00);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 0xa00);
}

TEST(Emitter, blobbasefee)
{
    auto ir =
        basic_blocks::BasicBlocksIR::unsafe_from({BLOBBASEFEE, BLOBBASEFEE});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.blobbasefee();
    emit.blobbasefee();
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    tx_context.blob_base_fee.bytes[30] = 0xb;

    entry(&*ctx, nullptr);

    ASSERT_EQ(load_le<uint256_t>(ret.offset), 0xb00);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 0xb00);
}

TEST(Emitter, slotnum)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from(
        {SLOTNUM, SLOTNUM},
        basic_blocks::ChainMarker<EvmTraits<EvmRevision::Amsterdam>>{});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.slotnum();
    emit.slotnum();
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    tx_context.block_round = 8;

    entry(&*ctx, nullptr);

    ASSERT_EQ(load_le<uint256_t>(ret.offset), 8);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 8);
}

TEST(Emitter, caller)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({CALLER, CALLER});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.caller();
    emit.caller();
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    for (uint8_t i = 0; i < 20; ++i) {
        ctx->env.sender.bytes[19 - i] = i + 1;
    }
    uint256_t result;
    uint8_t *result_bytes = as_bytes(result);
    for (uint8_t i = 0; i < 20; ++i) {
        result_bytes[i] = i + 1;
    }

    entry(&*ctx, nullptr);

    ASSERT_EQ(load_le<uint256_t>(ret.offset), result);
    ASSERT_EQ(load_le<uint256_t>(ret.size), result);
}

TEST(Emitter, calldatasize)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from(
        {CALLDATASIZE, CALLDATASIZE, RETURN});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.calldatasize();
    emit.calldatasize();
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;
    ctx->env.input_data_size = 5;

    entry(&*ctx, nullptr);

    ASSERT_EQ(load_le<uint256_t>(ret.offset), 5);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 5);
}

TEST(Emitter, returndatasize)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from(
        {RETURNDATASIZE, RETURNDATASIZE, RETURN});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.returndatasize();
    emit.returndatasize();
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;
    ctx->env.return_data_size = 6;

    entry(&*ctx, nullptr);

    ASSERT_EQ(load_le<uint256_t>(ret.offset), 6);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 6);
}

TEST(Emitter, msize)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({MSIZE, MSIZE, RETURN});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.msize();
    emit.msize();
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;
    ctx->memory.size = 0xffffffff;

    entry(&*ctx, nullptr);

    ASSERT_EQ(load_le<uint256_t>(ret.offset), 0xffffffff);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 0xffffffff);

    // Override back to 0 to prevent memory invariant violation
    ctx->memory.size = 0;
}

template <runtime::Memory::Version memory_version>
static void memory_instructions_test_impl()
{
    auto run_mstore_mstore8_mload = [](basic_blocks::BasicBlocksIR const &ir,
                                       unsigned used_reg_count,
                                       bool dup,
                                       bool m8,
                                       Emitter::LocationType store_loc1,
                                       Emitter::LocationType store_loc2,
                                       Emitter::LocationType load_loc) {
        asmjit::JitRuntime rt;
        TestEmitter emit{rt, ir.codesize};
        (void)emit.begin_new_block(ir.blocks()[0]);

        int32_t top_ix = -1;

        for (unsigned i = 0; i < used_reg_count; ++i) {
            ++top_ix;
            emit.push(0);
            mov_literal_to_location_type(
                emit, top_ix, Emitter::LocationType::GeneralReg);
        }

        ++top_ix;
        emit.push(uint256_t{1, 2, 3, 4});
        mov_literal_to_location_type(emit, top_ix, store_loc1);

        ++top_ix;
        emit.push(0);
        mov_literal_to_location_type(emit, top_ix, store_loc2);

        if (dup) {
            ++top_ix;
            emit.dup(2);
            ++top_ix;
            emit.dup(2);
        }

        top_ix -= 2;
        if (m8) {
            emit.mstore8<memory_version>();
        }
        else {
            emit.mstore<memory_version>();
        }

        for (unsigned i = 0; i < used_reg_count; ++i) {
            ++top_ix;
            emit.push(0);
            mov_literal_to_location_type(
                emit, top_ix, Emitter::LocationType::GeneralReg);
        }

        ++top_ix;
        emit.push(0);
        mov_literal_to_location_type(emit, top_ix, load_loc);

        if (dup) {
            emit.dup(1);
        }

        emit.mload<memory_version>();

        emit.dup(1);
        emit.return_();

        entrypoint_t entry = emit.finish_contract(rt);
        TxContext tx_context{};
        auto ctx = test_context(&tx_context);
        auto const &ret = ctx->result;

        auto stack_memory = test_stack_memory();
        entry(&*ctx, stack_memory.get());

        if (m8) {
            ASSERT_EQ(
                load_le<uint256_t>(ret.offset),
                uint256_t(0, 0, 0, uint64_t{1} << 56));
            ASSERT_EQ(
                load_le<uint256_t>(ret.size),
                uint256_t(0, 0, 0, uint64_t{1} << 56));
        }
        else {
            ASSERT_EQ(load_le<uint256_t>(ret.offset), uint256_t(1, 2, 3, 4));
            ASSERT_EQ(load_le<uint256_t>(ret.size), uint256_t(1, 2, 3, 4));
        }
    };

    for (int i = 0; i < 16; ++i) {
        std::vector<uint8_t> bytecode;
        if (i & 4) {
            // with dup
            bytecode = {
                PUSH0,
                PUSH0,
                PUSH0,
                PUSH1,
                1,
                PUSH0,
                DUP2,
                DUP2,
                MSTORE,
                PUSH0,
                PUSH0,
                PUSH0,
                PUSH0,
                DUP1,
                MLOAD,
                DUP1,
                RETURN};
        }
        else {
            // without dup
            bytecode = {
                PUSH0,
                PUSH0,
                PUSH0,
                PUSH1,
                1,
                PUSH0,
                MSTORE,
                PUSH0,
                PUSH0,
                PUSH0,
                PUSH0,
                MLOAD,
                DUP1,
                RETURN};
        }
        auto ir = basic_blocks::BasicBlocksIR::unsafe_from(bytecode);

        for (auto sloc1 : all_locations) {
            for (auto sloc2 : all_locations) {
                for (auto lloc : all_locations) {
                    run_mstore_mstore8_mload(
                        ir, i & 3, i & 4, i & 8, sloc1, sloc2, lloc);
                }
            }
        }
    }
}

TEST(Emitter, MemoryInstructions)
{
    memory_instructions_test_impl<runtime::Memory::Version::V1>();
    memory_instructions_test_impl<runtime::Memory::Version::MIP3>();
}

template <runtime::Memory::Version memory_version>
static void mstore_upper_bound_test_impl()
{
    std::vector<uint8_t> bytecode{PUSH0, PUSH0, MSTORE};

    auto const upper_bound = [] {
        switch (memory_version) {
        case runtime::Memory::Version::V1:
            return (uint256_t{1} << runtime::Memory::offset_bits) - 1;
        case runtime::Memory::Version::MIP3:
            return uint256_t{8 * 1024 * 1024 - 32};
        }
    }();

    auto ir = basic_blocks::BasicBlocksIR::unsafe_from(bytecode);

    for (auto loc : all_locations) {
        asmjit::JitRuntime rt;
        TestEmitter emit{rt, ir.codesize};
        (void)emit.begin_new_block(ir.blocks().at(0));

        emit.push(0);
        emit.push(upper_bound);
        mov_literal_to_location_type(emit, 1, loc);

        emit.mstore<memory_version>();
        emit.stop();

        entrypoint_t entry = emit.finish_contract(rt);
        TxContext tx_context{};
        auto ctx = test_context(&tx_context);
        auto const &ret = ctx->result;
        auto stack_memory = test_stack_memory();
        entry(&*ctx, stack_memory.get());

        ASSERT_EQ(ret.status, runtime::StatusCode::Success);
    }

    for (auto loc : all_locations) {
        asmjit::JitRuntime rt;
        TestEmitter emit{rt, ir.codesize};
        (void)emit.begin_new_block(ir.blocks().at(0));

        emit.push(0);
        emit.push(upper_bound + 1);
        mov_literal_to_location_type(emit, 1, loc);

        emit.mstore<memory_version>();
        emit.stop();

        entrypoint_t entry = emit.finish_contract(rt);
        TxContext tx_context{};
        auto ctx = test_context(&tx_context);
        auto const &ret = ctx->result;
        auto stack_memory = test_stack_memory();
        entry(&*ctx, stack_memory.get());

        ASSERT_TRUE(
            ret.status == runtime::StatusCode::Error ||
            ret.status == runtime::StatusCode::OutOfGas);
    }
}

TEST(Emitter, mstore_upper_bound)
{
    mstore_upper_bound_test_impl<runtime::Memory::Version::V1>();
    mstore_upper_bound_test_impl<runtime::Memory::Version::MIP3>();
}

template <runtime::Memory::Version memory_version>
static void mload_upper_bound_test_impl()
{
    std::vector<uint8_t> bytecode{PUSH0, MLOAD};

    auto const upper_bound = [] {
        switch (memory_version) {
        case runtime::Memory::Version::V1:
            return (uint256_t{1} << runtime::Memory::offset_bits) - 1;
        case runtime::Memory::Version::MIP3:
            return uint256_t{8 * 1024 * 1024 - 32};
        }
    }();

    auto ir = basic_blocks::BasicBlocksIR::unsafe_from(bytecode);

    for (auto loc : all_locations) {
        asmjit::JitRuntime rt;
        TestEmitter emit{rt, ir.codesize};
        (void)emit.begin_new_block(ir.blocks().at(0));

        emit.push(upper_bound);
        mov_literal_to_location_type(emit, 0, loc);

        emit.mload<memory_version>();
        emit.stop();

        entrypoint_t entry = emit.finish_contract(rt);
        TxContext tx_context{};
        auto ctx = test_context(&tx_context);
        auto const &ret = ctx->result;
        auto stack_memory = test_stack_memory();
        entry(&*ctx, stack_memory.get());

        ASSERT_EQ(ret.status, runtime::StatusCode::Success);
    }

    for (auto loc : all_locations) {
        asmjit::JitRuntime rt;
        TestEmitter emit{rt, ir.codesize};
        (void)emit.begin_new_block(ir.blocks().at(0));

        emit.push(upper_bound + 1);
        mov_literal_to_location_type(emit, 0, loc);

        emit.mload<memory_version>();
        emit.stop();

        entrypoint_t entry = emit.finish_contract(rt);
        TxContext tx_context{};
        auto ctx = test_context(&tx_context);
        auto const &ret = ctx->result;
        auto stack_memory = test_stack_memory();
        entry(&*ctx, stack_memory.get());

        ASSERT_TRUE(
            ret.status == runtime::StatusCode::Error ||
            ret.status == runtime::StatusCode::OutOfGas);
    }
}

TEST(Emitter, mload_upper_bound)
{
    mload_upper_bound_test_impl<runtime::Memory::Version::V1>();
    mload_upper_bound_test_impl<runtime::Memory::Version::MIP3>();
}

template <runtime::Memory::Version memory_version>
static void memory_repeated_offset_test_impl()
{
    std::vector<uint8_t> bytecode{
        PUSH1,  31,    PUSH1, 1,     DUP2,  MSTORE8, PUSH1, 2,       DUP2,
        MSTORE, PUSH0, PUSH0, PUSH0, PUSH1, 3,       DUP5,  MSTORE8, POP,
        POP,    POP,   DUP1,  MLOAD, MSIZE, SWAP1,   RETURN};
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from(bytecode);

    for (auto loc : all_locations) {
        asmjit::JitRuntime rt;
        TestEmitter emit{rt, ir.codesize};
        (void)emit.begin_new_block(ir.blocks().at(0));

        emit.push(31);
        mov_literal_to_location_type(emit, 0, loc);
        emit.push(1);
        emit.dup(2);
        emit.mstore8<memory_version>();
        emit.push(2);
        emit.dup(2);
        emit.mstore<memory_version>();
        for (int32_t i = 1; i <= 3; ++i) {
            emit.push(0);
            mov_literal_to_location_type(
                emit, i, Emitter::LocationType::GeneralReg);
        }
        emit.push(3);
        mov_literal_to_location_type(
            emit, 4, Emitter::LocationType::StackOffset);
        emit.dup(5);
        emit.mstore8<memory_version>();
        emit.pop();
        emit.pop();
        emit.pop();
        emit.dup(1);
        emit.mload<memory_version>();
        emit.msize();
        emit.swap(1);
        emit.return_();

        entrypoint_t entry = emit.finish_contract(rt);
        TxContext tx_context{};
        auto ctx = test_context(&tx_context);
        auto const &ret = ctx->result;
        auto stack_memory = test_stack_memory();
        entry(&*ctx, stack_memory.get());

        ASSERT_EQ(ret.status, runtime::StatusCode::Success);
        ASSERT_EQ(load_le<uint256_t>(ret.offset), (uint256_t{3} << 248) | 2);
        ASSERT_EQ(load_le<uint256_t>(ret.size), 64);
    }
}

TEST(Emitter, MemoryRepeatedOffset)
{
    memory_repeated_offset_test_impl<runtime::Memory::Version::V1>();
    memory_repeated_offset_test_impl<runtime::Memory::Version::MIP3>();
}

template <runtime::Memory::Version memory_version>
static void memory_repeated_literal_offset_test_impl()
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from(
        {PUSH1,    1,     PUSH1, 64,       MSTORE, PUSH1, 2,     PUSH1, 32,
         MSTORE,   PUSH1, 64,    MLOAD,    PUSH1,  96,    MLOAD, ADD,   MSIZE,
         PUSH1,    27,    JUMP,  JUMPDEST, PUSH2,  1,     0,     MLOAD, STOP,
         JUMPDEST, PUSH1, 160,   MLOAD,    POP,    RETURN});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    for (auto const &[k, _] : ir.jump_dests()) {
        emit.add_jump_dest(k);
    }
    (void)emit.begin_new_block(ir.blocks().at(0));
    emit.push(1);
    emit.push(64);
    emit.mstore<memory_version>();
    emit.push(2);
    emit.push(32);
    emit.mstore<memory_version>();
    emit.push(64);
    emit.mload<memory_version>();
    emit.push(96);
    emit.mload<memory_version>();
    emit.add();
    emit.msize();
    emit.push(27);
    emit.jump();
    (void)emit.begin_new_block(ir.blocks().at(1));
    emit.push(256);
    emit.mload<memory_version>();
    emit.stop();
    (void)emit.begin_new_block(ir.blocks().at(2));
    emit.push(160);
    emit.mload<memory_version>();
    emit.pop();
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;
    auto stack_memory = test_stack_memory();
    entry(&*ctx, stack_memory.get());

    ASSERT_EQ(ret.status, runtime::StatusCode::Success);
    ASSERT_EQ(load_le<uint256_t>(ret.offset), 128);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 1);
    ASSERT_EQ(ctx->memory.size, 192);
}

template <runtime::Memory::Version memory_version>
static void memory_literal_offset_kept_fallthrough_test_impl()
{
    static constexpr std::array<uint8_t, 3> offsets{32, 32, 80};
    std::vector<uint8_t> bytecode{PUSH1, 64, MLOAD, POP, PUSH0, PUSH0, JUMPI};
    for (auto const off : offsets) {
        bytecode.insert(bytecode.end(), {PUSH1, off, MLOAD, POP});
    }
    bytecode.push_back(STOP);
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from(bytecode);

    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks().at(0));
    emit.push(64);
    emit.mload<memory_version>();
    emit.pop();
    emit.push(0);
    emit.push(0);
    emit.jumpi(ir.blocks().at(1));
    (void)emit.begin_new_block(ir.blocks().at(1));
    std::vector<size_t> sizes{emit.estimate_size()};
    for (auto const off : offsets) {
        emit.push(off);
        emit.mload<memory_version>();
        emit.pop();
        sizes.push_back(emit.estimate_size());
    }
    emit.stop();

    ASSERT_EQ(sizes[1] - sizes[0], sizes[2] - sizes[1]);
    ASSERT_GT(sizes[3] - sizes[2], sizes[2] - sizes[1]);
}

TEST(Emitter, MemoryRepeatedLiteralOffset)
{
    memory_repeated_literal_offset_test_impl<runtime::Memory::Version::V1>();
    memory_repeated_literal_offset_test_impl<runtime::Memory::Version::MIP3>();
    memory_literal_offset_kept_fallthrough_test_impl<
        runtime::Memory::Version::V1>();
    memory_literal_offset_kept_fallthrough_test_impl<
        runtime::Memory::Version::MIP3>();
}

TEST(Emitter, calldataload)
{
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    uint8_t calldata[33];
    for (uint8_t i = 0; i < sizeof(calldata); ++i) {
        calldata[i] = i + 1;
    }
    ctx->env.input_data = calldata;
    ctx->env.input_data_size = sizeof(calldata);

    for (auto loc : all_locations) {
        for (uint8_t used_regs = 0; used_regs <= 3; ++used_regs) {
            for (uint8_t offset = 0; offset <= sizeof(calldata); ++offset) {
                std::vector<uint8_t> bytecode;
                for (uint8_t i = 0; i < used_regs; ++i) {
                    bytecode.push_back(PUSH0);
                }
                bytecode.push_back(PUSH0);
                bytecode.push_back(DUP1);
                bytecode.push_back(CALLDATALOAD);
                bytecode.push_back(PUSH0);
                bytecode.push_back(CALLDATALOAD);
                bytecode.push_back(RETURN);

                auto const ir =
                    basic_blocks::BasicBlocksIR::unsafe_from(bytecode);

                asmjit::JitRuntime rt;
                TestEmitter emit{rt, ir.codesize};
                (void)emit.begin_new_block(ir.blocks()[0]);

                int32_t top_ix = -1;
                for (uint8_t i = 0; i < used_regs; ++i) {
                    ++top_ix;
                    emit.push(0);
                    mov_literal_to_location_type(
                        emit, top_ix, Emitter::LocationType::GeneralReg);
                }

                ++top_ix;
                emit.push(offset);
                ++top_ix;
                emit.dup(1);
                mov_literal_to_location_type(emit, top_ix, loc);
                emit.calldataload();

                ++top_ix;
                emit.push(offset);
                mov_literal_to_location_type(emit, top_ix, loc);
                emit.calldataload();
                emit.return_();

                entrypoint_t entry = emit.finish_contract(rt);
                auto const &ret = ctx->result;

                auto stack_memory = test_stack_memory();
                entry(&*ctx, stack_memory.get());

                uint256_t expected;
                std::memcpy(
                    as_bytes(expected),
                    calldata + offset,
                    std::min(sizeof(expected), sizeof(calldata) - offset));

                ASSERT_EQ(load_be<uint256_t>(ret.offset), expected);
                ASSERT_EQ(load_be<uint256_t>(ret.size), expected);
            }
        }
    }
}

TEST(Emitter, calldataload_not_bounded_by_bits)
{
    std::vector<uint8_t> bytecode{PUSH0, CALLDATALOAD, DUP1, RETURN};

    auto ir = basic_blocks::BasicBlocksIR::unsafe_from(bytecode);

    static constexpr uint32_t input_data_size = (uint64_t{1} << 32) - 1;
    std::unique_ptr<uint8_t[]> input_data{new uint8_t[input_data_size]};
    input_data[input_data_size - 1] = 0xff;

    for (auto loc : all_locations) {
        asmjit::JitRuntime rt;
        TestEmitter emit{rt, ir.codesize};
        (void)emit.begin_new_block(ir.blocks().at(0));

        emit.push(input_data_size - 1);
        mov_literal_to_location_type(emit, 0, loc);

        emit.calldataload();
        emit.dup(1);
        emit.return_();

        entrypoint_t entry = emit.finish_contract(rt);
        TxContext tx_context{};
        auto ctx = test_context(&tx_context);
        ctx->env.input_data = input_data.get();
        ctx->env.input_data_size = input_data_size;
        auto const &ret = ctx->result;
        auto stack_memory = test_stack_memory();
        entry(&*ctx, stack_memory.get());

        ASSERT_EQ(ret.status, runtime::StatusCode::Success);
        ASSERT_EQ(load_le<uint256_t>(ret.offset), uint256_t{0xff} << 248);
        ASSERT_EQ(load_le<uint256_t>(ret.size), uint256_t{0xff} << 248);
    }

    for (auto loc : all_locations) {
        asmjit::JitRuntime rt;
        TestEmitter emit{rt, ir.codesize};
        (void)emit.begin_new_block(ir.blocks().at(0));

        emit.push(input_data_size);
        mov_literal_to_location_type(emit, 0, loc);

        emit.calldataload();
        emit.dup(1);
        emit.return_();

        entrypoint_t entry = emit.finish_contract(rt);
        TxContext tx_context{};
        auto ctx = test_context(&tx_context);
        ctx->env.input_data = input_data.get();
        ctx->env.input_data_size = input_data_size;
        auto const &ret = ctx->result;
        auto stack_memory = test_stack_memory();
        entry(&*ctx, stack_memory.get());

        ASSERT_EQ(ret.status, runtime::StatusCode::Success);
        ASSERT_EQ(load_le<uint256_t>(ret.offset), 0);
        ASSERT_EQ(load_le<uint256_t>(ret.size), 0);
    }

    for (auto loc : all_locations) {
        asmjit::JitRuntime rt;
        TestEmitter emit{rt, ir.codesize};
        (void)emit.begin_new_block(ir.blocks().at(0));

        emit.push(uint256_t{input_data_size} + 1);
        mov_literal_to_location_type(emit, 0, loc);

        emit.calldataload();
        emit.dup(1);
        emit.return_();

        entrypoint_t entry = emit.finish_contract(rt);
        TxContext tx_context{};
        auto ctx = test_context(&tx_context);
        ctx->env.input_data = input_data.get();
        ctx->env.input_data_size = input_data_size;
        auto const &ret = ctx->result;
        auto stack_memory = test_stack_memory();
        entry(&*ctx, stack_memory.get());

        ASSERT_EQ(ret.status, runtime::StatusCode::Success);
        ASSERT_EQ(load_le<uint256_t>(ret.offset), 0);
        ASSERT_EQ(load_le<uint256_t>(ret.size), 0);
    }
}

TEST(Emitter, gas)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({GAS, GAS, RETURN});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.gas(2);
    emit.gas(2);
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context, 10);
    auto const &ret = ctx->result;

    entry(&*ctx, nullptr);

    ASSERT_EQ(load_le<uint256_t>(ret.offset), 12);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 12);
}

TEST(Emitter, callvalue)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({CALLVALUE, CALLVALUE});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.callvalue();
    emit.callvalue();
    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;

    for (uint8_t i = 0; i < 32; ++i) {
        ctx->env.value.bytes[31 - i] = i + 1;
    }
    uint256_t result;
    uint8_t *result_bytes = as_bytes(result);
    for (uint8_t i = 0; i < 32; ++i) {
        result_bytes[i] = i + 1;
    }

    entry(&*ctx, nullptr);

    ASSERT_EQ(load_le<uint256_t>(ret.offset), result);
    ASSERT_EQ(load_le<uint256_t>(ret.size), result);
}

TEST(Emitter, iszero)
{
    asmjit::JitRuntime rt;
    pure_una_instr_test(rt, ISZERO, &Emitter::iszero, 0, 1);
    pure_una_instr_test(rt, ISZERO, &Emitter::iszero, 1, 0);
    pure_una_instr_test(rt, ISZERO, &Emitter::iszero, -1, 0);
    pure_una_instr_test(
        rt, ISZERO, &Emitter::iszero, std::numeric_limits<uint256_t>::max(), 0);
}

TEST(Emitter, not_)
{
    asmjit::JitRuntime rt;
    pure_una_instr_test(
        rt, NOT, &Emitter::not_, 0, std::numeric_limits<uint256_t>::max());
    pure_una_instr_test(
        rt, NOT, &Emitter::not_, 1, std::numeric_limits<uint256_t>::max() - 1);
    pure_una_instr_test(rt, NOT, &Emitter::not_, -1, {0, -1, -1, -1});
    pure_una_instr_test(
        rt, NOT, &Emitter::not_, std::numeric_limits<uint256_t>::max(), 0);
}

TEST(Emitter, jump)
{
    for (auto loc1 : all_locations) {
        for (auto loc2 : all_locations) {
            for (auto loc_dest : all_locations) {
                jump_test(loc1, loc2, loc_dest, false);
                jump_test(loc1, loc2, loc_dest, true);
            }
        }
    }
}

TEST(Emitter, jump_bad_jumpdest)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, JUMP});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(0);
    emit.jump();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;
    auto stack_memory = test_stack_memory();
    entry(&*ctx, stack_memory.get());

    ASSERT_EQ(ret.status, runtime::StatusCode::Error);
}

TEST(Emitter, jump_unbound_jumpdest)
{
    auto ir =
        basic_blocks::BasicBlocksIR::unsafe_from({PUSH1, 3, JUMP, JUMPDEST});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    emit.add_jump_dest(3);
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(3);
    emit.jump();

    try {
        emit.finish_contract(rt);
        FAIL();
    }
    catch (Emitter::Error const &e) {
        EXPECT_STREQ(e.what(), "x86 emitter error: UnresolvedFixups");
    }
    EXPECT_EQ(rt.allocator().statistics().allocation_count(), 0u);
}

TEST(Emitter, jumpi)
{
    asmjit::JitRuntime rt;
    for (auto loc1 : all_locations) {
        for (auto loc2 : all_locations) {
            for (auto loc_cond : all_locations) {
                for (auto loc_dest : all_locations) {
                    for (int8_t i = 0; i < 32; ++i) {
                        jumpi_test(
                            rt,
                            loc1,
                            loc2,
                            loc_cond,
                            loc_dest,
                            i & 1,
                            i & 2,
                            i & 4,
                            i & 8,
                            i & 16);
                    }
                }
            }
        }
    }
}

TEST(Emitter, jumpi_bad_jumpdest)
{
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from({PUSH0, PUSH0, JUMPI});

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);
    emit.push(1);
    emit.push(1);
    emit.jumpi(ir.blocks().at(1));

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;
    auto stack_memory = test_stack_memory();
    entry(&*ctx, stack_memory.get());

    ASSERT_EQ(ret.status, runtime::StatusCode::Error);
}

TEST(Emitter, block_epilogue)
{
    for (auto loc1 : all_locations) {
        if (loc1 == Emitter::LocationType::Literal) {
            continue;
        }
        for (auto loc2 : all_locations) {
            if (loc2 == Emitter::LocationType::Literal) {
                continue;
            }
            for (auto loc3 : all_locations) {
                for (auto loc4 : all_locations) {
                    for (auto loc5 : all_locations) {
                        block_epilogue_test(loc1, loc2, loc3, loc4, loc5);
                    }
                }
            }
        }
    }
}

TEST(Emitter, SpillGeneralRegister)
{
    std::vector<uint8_t> bytecode;
    for (size_t i = 0; i <= GENERAL_REG_COUNT; ++i) {
        bytecode.push_back(ADDRESS);
    }
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from(bytecode);

    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);

    Stack &stack = emit.get_stack();

    for (int32_t i = 0; i < GENERAL_REG_COUNT; ++i) {
        emit.address();
        ASSERT_TRUE(stack.get(i)->general_reg().has_value());
    }

    emit.address();
    ASSERT_TRUE(stack.get(GENERAL_REG_COUNT)->general_reg().has_value());

    size_t reg_count = 0;
    for (int32_t i = 0; i <= GENERAL_REG_COUNT; ++i) {
        reg_count += stack.get(i)->general_reg().has_value();
        if (!stack.get(i)->general_reg().has_value()) {
            ASSERT_TRUE(stack.get(i)->stack_offset().has_value());
        }
    }
    ASSERT_EQ(reg_count, GENERAL_REG_COUNT);
}

TEST(Emitter, SpillAvxRegister)
{
    std::vector<uint8_t> bytecode;
    for (size_t i = 0; i <= 3 + AVX_REG_COUNT; ++i) {
        bytecode.push_back(CALLVALUE);
    }
    auto ir = basic_blocks::BasicBlocksIR::unsafe_from(bytecode);

    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);

    Stack &stack = emit.get_stack();

    for (int i = 0; i < 3; ++i) {
        emit.callvalue();
        ASSERT_TRUE(stack.get(i)->general_reg().has_value());
        ASSERT_FALSE(stack.get(i)->avx_reg().has_value());
    }
    for (int32_t i = 3; i < 3 + AVX_REG_COUNT; ++i) {
        emit.callvalue();
        ASSERT_TRUE(stack.get(i)->avx_reg().has_value());
    }

    emit.callvalue();
    ASSERT_TRUE(stack.get(AVX_REG_COUNT)->avx_reg().has_value());

    size_t avx_count = 0;
    for (int32_t i = 3; i <= 3 + AVX_REG_COUNT; ++i) {
        avx_count += stack.get(i)->avx_reg().has_value();
        if (!stack.get(i)->avx_reg().has_value()) {
            ASSERT_TRUE(stack.get(i)->stack_offset().has_value());
        }
    }
    ASSERT_EQ(avx_count, AVX_REG_COUNT);
}

TEST(Emitter, QuadraticCompileTimeRegression)
{
    std::vector<uint8_t> bytecode;
    for (int i = 0; i < 1000; ++i) {
        bytecode.push_back(CODESIZE);
    }
    for (int i = 0; i < 500; ++i) {
        bytecode.push_back(CALLVALUE);
        bytecode.push_back(CALLVALUE);
        bytecode.push_back(JUMPI);
    }

    auto ir = basic_blocks::BasicBlocksIR::unsafe_from(bytecode);

    asmjit::JitRuntime const rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks().at(0));

    for (int i = 0; i < 1000; ++i) {
        emit.codesize();
    }
    for (size_t i = 0; i < 500; ++i) {
        emit.callvalue();
        emit.callvalue();
        emit.jumpi(ir.blocks().at(i + 1));
        (void)emit.begin_new_block(ir.blocks().at(i + 1));
    }
    emit.stop();

    ASSERT_LT(emit.estimate_size(), 256 * 1024);
}

TEST(Emitter, SpillInMovGeneralRegToAvxRegRegression)
{
    std::vector<uint8_t> bytecode;
    for (size_t i = 0; i < 17; ++i) {
        bytecode.push_back(PUSH0);
    }

    auto ir = basic_blocks::BasicBlocksIR::unsafe_from(bytecode);

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks().at(0));

    Stack &stack = emit.get_stack();

    for (int32_t i = 0; i < 16; ++i) {
        emit.push(i);
        ASSERT_TRUE(stack.has_free_avx_reg());
        mov_literal_to_location_type(emit, i, Emitter::LocationType::AvxReg);
    }
    ASSERT_FALSE(stack.has_free_avx_reg());

    emit.push(16);
    mov_literal_to_location_type(emit, 16, Emitter::LocationType::GeneralReg);
    emit.mov_stack_index_to_avx_reg(16);
    (void)stack.spill_general_reg(stack.get(16));

    emit.return_();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;
    auto stack_memory = test_stack_memory();
    entry(&*ctx, stack_memory.get());

    ASSERT_EQ(ret.status, runtime::StatusCode::Success);
    ASSERT_EQ(load_le<uint256_t>(ret.offset), 16);
    ASSERT_EQ(load_le<uint256_t>(ret.size), 15);
}

TEST(Emitter, ReleaseSrcAndDestRegression)
{
    std::vector<uint8_t> bytecode{ADDRESS, DUP1, AND, STOP};

    auto ir = basic_blocks::BasicBlocksIR::unsafe_from(bytecode);

    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks().at(0));

    Stack &stack = emit.get_stack();

    emit.address();
    emit.mov_stack_index_to_avx_reg(0);
    (void)stack.spill_general_reg(stack.get(0));
    ASSERT_FALSE(stack.get(0)->literal().has_value());
    ASSERT_FALSE(stack.get(0)->stack_offset().has_value());
    ASSERT_FALSE(stack.get(0)->general_reg().has_value());
    ASSERT_TRUE(stack.get(0)->avx_reg().has_value());

    emit.dup(1);
    emit.and_();
    emit.stop();

    entrypoint_t entry = emit.finish_contract(rt);
    TxContext tx_context{};
    auto ctx = test_context(&tx_context);
    auto const &ret = ctx->result;
    auto stack_memory = test_stack_memory();
    entry(&*ctx, stack_memory.get());

    ASSERT_EQ(ret.status, runtime::StatusCode::Success);
}

TEST(Emitter, AsmLogLabelsEachInstruction)
{
    auto const path = std::filesystem::temp_directory_path() /
                      "monad_vm_asm_log_labels_each_instruction.s";
    std::vector<uint8_t> const bytecode{
        CALLVALUE,
        PUSH1,
        0x0e,
        JUMPI,
        CALLVALUE,
        CALLVALUE,
        MSTORE,
        CALLVALUE,
        CALLDATALOAD,
        CALLVALUE,
        SLOAD,
        CALLVALUE,
        CALLVALUE,
        JUMP,
        JUMPDEST,
        STOP};
    auto const ir = basic_blocks::BasicBlocksIR::unsafe_from(bytecode);

    CompilerConfig config{};
    config.asm_log_path = path.c_str();
    (void)compile_basic_blocks<EvmTraits<EvmRevision::LatestStable>>(
        std::make_shared<asmjit::JitRuntime>(), ir, config);

    std::ifstream log{path};
    std::vector<std::string> labels;
    for (std::string line; std::getline(log, line);) {
        if (line.starts_with("//")) {
            labels.push_back(line);
        }
    }
    std::filesystem::remove(path);

    std::vector<std::string> const expected{
        "//   0x00:",
        "// stack bound check",
        "// gas decrement",
        "//       0x00: CALLVALUE",
        "//       0x01: PUSH1 0xe",
        "//     0x03: JumpI 1",
        "//   0x04:",
        "// stack bound check",
        "// gas decrement",
        "//       0x04: CALLVALUE",
        "//       0x05: CALLVALUE",
        "//       0x06: MSTORE",
        "// offset bound check",
        "// memory expansion check",
        "//       0x07: CALLVALUE",
        "//       0x08: CALLDATALOAD",
        "// offset bound check",
        "//       0x09: CALLVALUE",
        "//       0x0a: SLOAD",
        "// runtime call",
        "//       0x0b: CALLVALUE",
        "//       0x0c: CALLVALUE",
        "//     0x0d: Jump",
        "// write to final stack offsets",
        "// adjust by stack delta",
        "// jump table lookup",
        "//   0x0e:",
        "// gas decrement",
        "//     0x0f: Stop",
        "// calldataload bounded loads"};
    EXPECT_EQ(labels, expected);
}

TEST(Emitter, WriteGeneralRegWordsToFinalStackOffsets)
{
    uint256_t const x{1, 2, 3, 4};
    for (bool const spilled : {false, true}) {
        for (bool const avx_full : {false, true}) {
            int32_t const n = avx_full ? AVX_REG_COUNT - 1 : 0;
            std::vector<uint8_t> bytecode(static_cast<size_t>(n) + 1, PUSH0);
            bytecode.insert(bytecode.end(), {DUP1, JUMPDEST, RETURN});
            auto ir = basic_blocks::BasicBlocksIR::unsafe_from(bytecode);

            asmjit::JitRuntime rt;
            TestEmitter emit{rt, ir.codesize};
            (void)emit.begin_new_block(ir.blocks().at(0));

            Stack &stack = emit.get_stack();

            for (int32_t i = 0; i < n; ++i) {
                emit.push(i);
                mov_literal_to_location_type(
                    emit, i, Emitter::LocationType::AvxReg);
            }
            emit.push(x);
            mov_literal_to_location_type(
                emit, n, Emitter::LocationType::GeneralReg);
            if (spilled) {
                emit.mov_stack_index_to_stack_offset(n);
                (void)stack.spill_general_reg(stack.get(n));
                ASSERT_EQ(
                    stack.get(n)->stack_offset()->moved_from, PrevLoc::GprReg);
            }
            emit.dup(1);
            emit.fallthrough();

            (void)emit.begin_new_block(ir.blocks().at(1));
            emit.return_();

            entrypoint_t entry = emit.finish_contract(rt);
            TxContext tx_context{};
            auto ctx = test_context(&tx_context);
            auto const &ret = ctx->result;
            auto stack_memory = test_stack_memory();
            entry(&*ctx, stack_memory.get());

            ASSERT_EQ(ret.status, runtime::StatusCode::Success);
            ASSERT_EQ(load_le<uint256_t>(ret.offset), x);
            ASSERT_EQ(load_le<uint256_t>(ret.size), x);
        }
    }
}

namespace
{
    basic_blocks::BasicBlocksIR make_push_block_ir(unsigned const depth)
    {
        std::vector<uint8_t> code;
        code.reserve(2 * depth);
        for (unsigned i = 0; i < depth; ++i) {
            code.push_back(static_cast<uint8_t>(PUSH1));
            code.push_back(0);
        }
        return basic_blocks::BasicBlocksIR::unsafe_from(code);
    }

    uint256_t literal_at(Stack &stack, int32_t const index)
    {
        auto const e = stack.get(index);
        EXPECT_TRUE(e->literal().has_value());
        return e->literal().value().value;
    }
}

// literal_at takes an absolute index (0 is the bottom); exchange(n, m) swaps
// the items n+1 and m+1 from the top.

TEST(Emitter, exchange_swaps_second_and_third)
{
    auto ir = make_push_block_ir(3);
    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);

    emit.push(0x33);
    emit.push(0x22);
    emit.push(0x11);

    Stack &stack = emit.get_stack();
    emit.exchange(1, 2);

    EXPECT_EQ(literal_at(stack, 0), 0x22);
    EXPECT_EQ(literal_at(stack, 1), 0x33);
    EXPECT_EQ(literal_at(stack, 2), 0x11);

    (void)emit.finish_contract(rt);
}

TEST(Emitter, exchange_swaps_deep_pair_and_leaves_others)
{
    auto ir = make_push_block_ir(6);
    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);

    emit.push(0x66);
    emit.push(0x55);
    emit.push(0x44);
    emit.push(0x33);
    emit.push(0x22);
    emit.push(0x11);

    Stack &stack = emit.get_stack();
    ASSERT_EQ(literal_at(stack, 3), 0x33);
    ASSERT_EQ(literal_at(stack, 1), 0x55);

    emit.exchange(2, 4);

    EXPECT_EQ(literal_at(stack, 3), 0x55);
    EXPECT_EQ(literal_at(stack, 1), 0x33);
    EXPECT_EQ(literal_at(stack, 0), 0x66);
    EXPECT_EQ(literal_at(stack, 2), 0x44);
    EXPECT_EQ(literal_at(stack, 4), 0x22);
    EXPECT_EQ(literal_at(stack, 5), 0x11);

    (void)emit.finish_contract(rt);
}

TEST(Emitter, exchange_across_location_types)
{
    for (auto const loc_third : all_locations) {
        for (auto const loc_second : all_locations) {
            auto ir = make_push_block_ir(3);
            asmjit::JitRuntime rt;
            TestEmitter emit{rt, ir.codesize};
            (void)emit.begin_new_block(ir.blocks()[0]);

            emit.push(0x33);
            emit.push(0x22);
            emit.push(0x11);

            Stack &stack = emit.get_stack();
            // The stack retains ownership, so these raw pointers stay valid.
            auto const *third = stack.get(0).get();
            auto const *second = stack.get(1).get();

            mov_literal_to_location_type(emit, 0, loc_third);
            mov_literal_to_location_type(emit, 1, loc_second);

            emit.exchange(1, 2);

            EXPECT_EQ(stack.get(0).get(), second)
                << "3rd@" << Emitter::location_type_to_string(loc_third)
                << " 2nd@" << Emitter::location_type_to_string(loc_second);
            EXPECT_EQ(stack.get(1).get(), third)
                << "3rd@" << Emitter::location_type_to_string(loc_third)
                << " 2nd@" << Emitter::location_type_to_string(loc_second);

            (void)emit.finish_contract(rt);
        }
    }
}

TEST(Emitter, exchange_aliased_duplicated_element)
{
    auto ir = make_push_block_ir(4);
    asmjit::JitRuntime rt;
    TestEmitter emit{rt, ir.codesize};
    (void)emit.begin_new_block(ir.blocks()[0]);

    Stack &stack = emit.get_stack();

    emit.push(0x30);
    emit.push(0x20);
    emit.dup(1);
    emit.push(0x99);

    auto shared = stack.get(1);
    ASSERT_EQ(stack.get(1).get(), stack.get(2).get());
    ASSERT_EQ(shared->stack_indices().size(), 2u);

    emit.exchange(1, 2);

    ASSERT_EQ(stack.get(1).get(), stack.get(2).get());
    ASSERT_EQ(stack.get(1).get(), shared.get());
    ASSERT_EQ(shared->stack_indices().size(), 2u);
    ASSERT_TRUE(shared->literal().has_value());
    ASSERT_EQ(shared->literal().value().value, 0x20);
    EXPECT_EQ(literal_at(stack, 3), 0x99);
    EXPECT_EQ(literal_at(stack, 0), 0x30);
    shared.reset();

    (void)emit.finish_contract(rt);
}
