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

#include <category/core/assert.h>
#include <category/vm/compiler/ir/x86/verifier.hpp>
#include <category/vm/runtime/types.hpp>

#include <Zycore/Status.h>
#include <Zycore/Types.h>
#include <Zydis/Decoder.h>
#include <Zydis/DecoderTypes.h>
#include <Zydis/Formatter.h>
#include <Zydis/Mnemonic.h>
#include <Zydis/Register.h>
#include <Zydis/SharedTypes.h>
#include <Zydis/Utils.h>

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <format>
#include <iterator>
#include <limits>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace monad::vm::compiler::native
{
    namespace
    {
        // Instructions shown before a failure.
        constexpr size_t window_size = 8;

        struct Decoded
        {
            ZydisDecodedInstruction instruction;
            std::array<ZydisDecodedOperand, ZYDIS_MAX_OPERAND_COUNT> operands;
        };

        ZydisDecoder make_decoder()
        {
            ZydisDecoder decoder;
            ZyanStatus const status = ZydisDecoderInit(
                &decoder, ZYDIS_MACHINE_MODE_LONG_64, ZYDIS_STACK_WIDTH_64);
            MONAD_ASSERT(ZYAN_SUCCESS(status));
            return decoder;
        }

        ZyanStatus decode(
            ZydisDecoder const &decoder, std::span<uint8_t const> const code,
            size_t const offset, Decoded &out)
        {
            return ZydisDecoderDecodeFull(
                &decoder,
                code.data() + offset,
                code.size() - offset,
                &out.instruction,
                out.operands.data());
        }

        // The block that `offset` is in, if any.
        std::optional<size_t>
        block_index(VerifierInput const &input, size_t const offset)
        {
            if (offset >= input.blocks_end) {
                return std::nullopt;
            }
            auto const block = std::upper_bound(
                input.blocks.begin(),
                input.blocks.end(),
                offset,
                [](size_t const off, VerifierBlock const &b) {
                    return off < b.native_offset;
                });
            if (block == input.blocks.begin()) {
                return std::nullopt;
            }
            return static_cast<size_t>(std::prev(block) - input.blocks.begin());
        }

        size_t block_end(VerifierInput const &input, size_t const index)
        {
            if (index + 1 < input.blocks.size()) {
                return std::min<size_t>(
                    input.blocks[index + 1].native_offset, input.blocks_end);
            }
            return input.blocks_end;
        }

        std::string
        describe_location(VerifierInput const &input, size_t const offset)
        {
            if (offset >= input.blocks_end) {
                return "after the last block";
            }
            auto const block = block_index(input, offset);
            if (!block) {
                return "before the first block";
            }
            return std::format(
                "EVM block 0x{:x}", input.blocks[*block].evm_offset);
        }

        // Appends one line of the disassembly window.
        void append_line(
            std::string &report, ZydisDecoder const &decoder,
            ZydisFormatter const &formatter,
            std::span<uint8_t const> const code, size_t const offset,
            char const marker)
        {
            Decoded d;
            bool const ok = ZYAN_SUCCESS(decode(decoder, code, offset, d));
            size_t const length =
                ok ? d.instruction.length
                   : std::min(
                         code.size() - offset,
                         size_t{ZYDIS_MAX_INSTRUCTION_LENGTH});
            std::string bytes;
            for (size_t i = 0; i < length; ++i) {
                bytes += std::format("{:02x} ", code[offset + i]);
            }
            std::array<char, 256> text{};
            if (ok) {
                ZyanStatus const status = ZydisFormatterFormatInstruction(
                    &formatter,
                    &d.instruction,
                    d.operands.data(),
                    d.instruction.operand_count_visible,
                    text.data(),
                    text.size(),
                    offset,
                    nullptr);
                MONAD_ASSERT(ZYAN_SUCCESS(status));
            }
            report += std::format(
                "{} 0x{:08x}  {:<45} {}\n",
                marker,
                offset,
                bytes,
                ok ? std::string_view{text.data()} : "(undecodable)");
        }

        [[noreturn]] void fail(
            VerifierInput const &input, size_t const offset,
            std::string_view const reason)
        {
            MONAD_ASSERT(offset < input.code.size());
            ZydisDecoder const decoder = make_decoder();
            ZydisFormatter formatter;
            ZyanStatus status =
                ZydisFormatterInit(&formatter, ZYDIS_FORMATTER_STYLE_INTEL);
            MONAD_ASSERT(ZYAN_SUCCESS(status));
            status = ZydisFormatterSetProperty(
                &formatter,
                ZYDIS_FORMATTER_PROP_ADDR_PADDING_ABSOLUTE,
                ZYDIS_PADDING_DISABLED);
            MONAD_ASSERT(ZYAN_SUCCESS(status));
            status = ZydisFormatterSetProperty(
                &formatter, ZYDIS_FORMATTER_PROP_HEX_UPPERCASE, ZYAN_FALSE);
            MONAD_ASSERT(ZYAN_SUCCESS(status));

            std::array<size_t, window_size> before{};
            size_t count = 0;
            Decoded d;
            for (size_t off = 0; off < offset; off += d.instruction.length) {
                MONAD_ASSERT(ZYAN_SUCCESS(decode(decoder, input.code, off, d)));
                before[count % window_size] = off;
                ++count;
            }

            std::string report = std::format(
                "JIT verifier: native offset 0x{:x}, {}: {}\n"
                "Offsets are from the entry point; {} bytes of code\n",
                offset,
                describe_location(input, offset),
                reason,
                input.code.size());
            for (size_t i = count > window_size ? count - window_size : 0;
                 i < count;
                 ++i) {
                append_line(
                    report,
                    decoder,
                    formatter,
                    input.code,
                    before[i % window_size],
                    ' ');
            }
            append_line(report, decoder, formatter, input.code, offset, '>');
            MONAD_ABORT_PRINTF("%s", report.c_str());
        }

        // Checks the call at `offset` against the emitter's record.
        void check_call(
            VerifierInput const &input, size_t const offset, Decoded const &d,
            VerifierCall const &call)
        {
            ZydisDecodedOperand const &op = d.operands[0];
            bool const is_direct =
                op.type == ZYDIS_OPERAND_TYPE_IMMEDIATE && op.imm.is_relative;
            bool const is_table = op.type == ZYDIS_OPERAND_TYPE_MEMORY &&
                                  op.size == 64 &&
                                  op.mem.type == ZYDIS_MEMOP_TYPE_MEM &&
                                  op.mem.base == ZYDIS_REGISTER_RIP &&
                                  op.mem.index == ZYDIS_REGISTER_NONE &&
                                  op.mem.segment == ZYDIS_REGISTER_DS;
            if (d.instruction.meta.branch_type != ZYDIS_BRANCH_TYPE_NEAR ||
                (d.instruction.attributes & ZYDIS_ATTRIB_HAS_OPERANDSIZE) !=
                    0 ||
                !(is_direct || is_table)) {
                fail(
                    input,
                    offset,
                    "call is neither `call rel32` nor through the address "
                    "table");
            }

            ZyanU64 address = 0;
            ZyanStatus const status = ZydisCalcAbsoluteAddress(
                &d.instruction,
                &op,
                std::bit_cast<uint64_t>(input.code.data() + offset),
                &address);
            MONAD_ASSERT(ZYAN_SUCCESS(status));

            uint64_t target = address;
            if (is_table) {
                uint64_t const table =
                    std::bit_cast<uint64_t>(input.address_table.data());
                uint64_t const index = address - table;
                if (address < table || index % sizeof(uint64_t) != 0 ||
                    index / sizeof(uint64_t) >= input.address_table.size()) {
                    fail(
                        input,
                        offset,
                        std::format(
                            "call through 0x{:x}, outside the address table",
                            address));
                }
                target = input.address_table[index / sizeof(uint64_t)];
            }
            if (target != call.target) {
                fail(
                    input,
                    offset,
                    std::format(
                        "call target 0x{:x}, emitter recorded 0x{:x}",
                        target,
                        call.target));
            }
        }

        bool is_jcc(ZydisMnemonic const mnemonic)
        {
            switch (mnemonic) {
            case ZYDIS_MNEMONIC_JB:
            case ZYDIS_MNEMONIC_JBE:
            case ZYDIS_MNEMONIC_JL:
            case ZYDIS_MNEMONIC_JLE:
            case ZYDIS_MNEMONIC_JNB:
            case ZYDIS_MNEMONIC_JNBE:
            case ZYDIS_MNEMONIC_JNL:
            case ZYDIS_MNEMONIC_JNLE:
            case ZYDIS_MNEMONIC_JNO:
            case ZYDIS_MNEMONIC_JNP:
            case ZYDIS_MNEMONIC_JNS:
            case ZYDIS_MNEMONIC_JNZ:
            case ZYDIS_MNEMONIC_JO:
            case ZYDIS_MNEMONIC_JP:
            case ZYDIS_MNEMONIC_JS:
            case ZYDIS_MNEMONIC_JZ:
                return true;
            default:
                return false;
            }
        }

        // The offset in the code that the branch at `offset` targets.
        size_t branch_target(
            VerifierInput const &input, size_t const offset, Decoded const &d)
        {
            bool const is_jmp = d.instruction.mnemonic == ZYDIS_MNEMONIC_JMP;
            if (!(is_jmp || is_jcc(d.instruction.mnemonic)) ||
                (d.instruction.meta.branch_type != ZYDIS_BRANCH_TYPE_SHORT &&
                 d.instruction.meta.branch_type != ZYDIS_BRANCH_TYPE_NEAR) ||
                (d.instruction.attributes & ZYDIS_ATTRIB_HAS_OPERANDSIZE) !=
                    0) {
                fail(
                    input,
                    offset,
                    "branch is not `jmp` or `jcc` with a rel8 or rel32 target");
            }

            ZyanU64 address = 0;
            ZyanStatus const status = ZydisCalcAbsoluteAddress(
                &d.instruction,
                d.operands.data(),
                std::bit_cast<uint64_t>(input.code.data() + offset),
                &address);
            MONAD_ASSERT(ZYAN_SUCCESS(status));

            uint64_t const base = std::bit_cast<uint64_t>(input.code.data());
            uint64_t const target = address - base;
            if (address < base || target >= input.code.size()) {
                fail(
                    input,
                    offset,
                    std::format("branch to 0x{:x}, outside the code", address));
            }
            return static_cast<size_t>(target);
        }

        // Whether a branch at `offset` may go to `target`.
        bool is_allowed_target(
            VerifierInput const &input, size_t const offset,
            size_t const target)
        {
            if (target == input.error_label || target == input.epilogue) {
                return true;
            }
            if (target < input.blocks_end) {
                for (auto block = std::lower_bound(
                         input.blocks.begin(),
                         input.blocks.end(),
                         target,
                         [](VerifierBlock const &b, size_t const off) {
                             return b.native_offset < off;
                         });
                     block != input.blocks.end() &&
                     block->native_offset == target;
                     ++block) {
                    if (block->is_jump_dest) {
                        return true;
                    }
                }
            }

            auto const block = block_index(input, offset);
            if (!block) {
                return false;
            }
            size_t const end = block_end(input, *block);
            if (target > offset && target < end) {
                return true;
            }
            if (target == end && end < input.blocks_end) {
                return true;
            }
            auto const handler = std::lower_bound(
                input.handlers.begin(),
                input.handlers.end(),
                target,
                [](VerifierHandler const &h, size_t const off) {
                    return h.entry < off;
                });
            return handler != input.handlers.end() &&
                   handler->entry == target && handler->resume > offset &&
                   handler->resume < end;
        }

        // Whether the instruction at `offset` is `mnemonic` to the error label.
        bool branches_to_error(
            VerifierInput const &input, size_t const offset, Decoded const &d,
            ZydisMnemonic const mnemonic)
        {
            return d.instruction.mnemonic == mnemonic &&
                   d.operands[0].type == ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                   d.operands[0].imm.is_relative &&
                   branch_target(input, offset, d) == input.error_label;
        }

        // Whether `d` is `sub qword ptr [rbx + gas_remaining], gas`.
        bool is_gas_charge(Decoded const &d, int64_t const gas)
        {
            ZydisDecodedOperand const &dst = d.operands[0];
            ZydisDecodedOperand const &src = d.operands[1];
            return d.instruction.mnemonic == ZYDIS_MNEMONIC_SUB &&
                   dst.type == ZYDIS_OPERAND_TYPE_MEMORY && dst.size == 64 &&
                   dst.mem.base == ZYDIS_REGISTER_RBX &&
                   dst.mem.index == ZYDIS_REGISTER_NONE &&
                   dst.mem.segment == ZYDIS_REGISTER_DS &&
                   dst.mem.disp.value ==
                       int64_t{runtime::context_offset_gas_remaining} &&
                   src.type == ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                   src.imm.value.s == gas;
        }

        void check_gas(
            VerifierInput const &input, ZydisDecoder const &decoder,
            size_t const index)
        {
            VerifierBlock const &block = input.blocks[index];
            size_t const end = block_end(input, index);
            size_t offset = block.native_offset;
            size_t next = offset;
            Decoded d;
            auto const advance = [&] {
                if (next >= end) {
                    fail(
                        input,
                        offset,
                        std::format(
                            "block 0x{:x} ends before its gas check",
                            block.evm_offset));
                }
                offset = next;
                MONAD_ASSERT(
                    ZYAN_SUCCESS(decode(decoder, input.code, offset, d)));
                next = offset + d.instruction.length;
            };

            if (!block.static_gas) {
                advance();
                if (!branches_to_error(input, offset, d, ZYDIS_MNEMONIC_JMP)) {
                    fail(
                        input,
                        offset,
                        "block with no recorded gas does not start with `jmp` "
                        "to the error label");
                }
                return;
            }
            int64_t const gas = *block.static_gas;
            if (gas == 0) {
                return;
            }

            advance();
            while (d.instruction.mnemonic == ZYDIS_MNEMONIC_CMP &&
                   d.operands[0].type == ZYDIS_OPERAND_TYPE_MEMORY &&
                   d.operands[0].mem.base == ZYDIS_REGISTER_RSP) {
                advance();
                if (!branches_to_error(input, offset, d, ZYDIS_MNEMONIC_JB) &&
                    !branches_to_error(input, offset, d, ZYDIS_MNEMONIC_JNBE)) {
                    fail(
                        input,
                        offset,
                        "stack bound check is not followed by `jb` or `ja` to "
                        "the error label");
                }
                advance();
            }
            if (gas > std::numeric_limits<int32_t>::max() &&
                branches_to_error(input, offset, d, ZYDIS_MNEMONIC_JMP)) {
                return;
            }
            if (!is_gas_charge(d, gas)) {
                fail(
                    input,
                    offset,
                    std::format("expected the block's gas charge of {}", gas));
            }
            advance();
            if (!branches_to_error(input, offset, d, ZYDIS_MNEMONIC_JL)) {
                fail(
                    input,
                    offset,
                    "gas charge is not followed by `jl` to the error label");
            }
        }

        bool is_register(ZydisDecodedOperand const &op, ZydisRegister const reg)
        {
            return op.type == ZYDIS_OPERAND_TYPE_REGISTER &&
                   op.reg.value == reg;
        }

        std::optional<ZydisRegister> gpr64(ZydisDecodedOperand const &op)
        {
            if (op.type != ZYDIS_OPERAND_TYPE_REGISTER ||
                ZydisRegisterGetClass(op.reg.value) != ZYDIS_REGCLASS_GPR64) {
                return std::nullopt;
            }
            return op.reg.value;
        }

        // Whether `op` is `qword ptr [rbp + disp]` or `qword ptr [rsp + disp]`.
        bool is_stack_qword(ZydisDecodedOperand const &op)
        {
            return op.type == ZYDIS_OPERAND_TYPE_MEMORY && op.size == 64 &&
                   op.mem.type == ZYDIS_MEMOP_TYPE_MEM &&
                   (op.mem.base == ZYDIS_REGISTER_RBP ||
                    op.mem.base == ZYDIS_REGISTER_RSP) &&
                   op.mem.index == ZYDIS_REGISTER_NONE &&
                   op.mem.segment == ZYDIS_REGISTER_SS;
        }

        bool is_limb(
            ZydisDecodedOperand const &op, ZydisDecodedOperand const &word,
            int64_t const limb)
        {
            return is_stack_qword(op) && op.mem.base == word.mem.base &&
                   op.mem.disp.value == word.mem.disp.value + limb * 8;
        }

        // Returns the offset of the sequence's `lea`, where table errors are
        // reported.
        size_t check_indirect_jump(
            VerifierInput const &input, ZydisDecoder const &decoder,
            VerifierIndirectJump const &jump)
        {
            size_t offset = jump.start;
            size_t next = offset;
            Decoded d;
            auto const advance = [&] {
                MONAD_ASSERT(next <= jump.jump);
                offset = next;
                MONAD_ASSERT(
                    ZYAN_SUCCESS(decode(decoder, input.code, offset, d)));
                next = offset + d.instruction.length;
            };
            auto const expect = [&](bool const ok,
                                    std::string_view const what) {
                if (!ok) {
                    fail(
                        input,
                        offset,
                        std::format("jump table sequence: expected {}", what));
                }
            };
            size_t const size = input.jump_table.size();

            advance();
            bool const is_memory_form =
                d.instruction.mnemonic == ZYDIS_MNEMONIC_MOV;
            ZydisDecodedOperand word{};
            if (is_memory_form) {
                expect(
                    is_register(d.operands[0], ZYDIS_REGISTER_RCX) &&
                        is_stack_qword(d.operands[1]),
                    "`mov rcx, qword ptr [rbp + d]` or `[rsp + d]`");
                word = d.operands[1];
                advance();
            }
            std::optional<ZydisRegister> const index = gpr64(d.operands[0]);
            // `lea` overwrites `rax`, and `rsp` can't be an index.
            bool const is_index = is_memory_form
                                      ? index == ZYDIS_REGISTER_RCX
                                      : index && *index != ZYDIS_REGISTER_RAX &&
                                            *index != ZYDIS_REGISTER_RSP;
            expect(
                d.instruction.mnemonic == ZYDIS_MNEMONIC_CMP && is_index &&
                    d.operands[1].type == ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                    std::cmp_equal(d.operands[1].imm.value.s, size),
                std::format(
                    "{} with {}, the table size",
                    is_memory_form ? "`cmp rcx`"
                                   : "`cmp` of a 64-bit index register",
                    size));
            ZydisRegister const idx = *index;

            advance();
            expect(
                branches_to_error(input, offset, d, ZYDIS_MNEMONIC_JNB),
                "`jnb` to the error label");

            advance();
            if (is_memory_form) {
                std::optional<ZydisRegister> const limb = gpr64(d.operands[0]);
                expect(
                    d.instruction.mnemonic == ZYDIS_MNEMONIC_MOV && limb &&
                        *limb != ZYDIS_REGISTER_RAX &&
                        *limb != ZYDIS_REGISTER_RCX &&
                        *limb != ZYDIS_REGISTER_RSP &&
                        *limb != ZYDIS_REGISTER_RBP &&
                        is_limb(d.operands[1], word, 1),
                    "`mov` of limb 1 of the word into a free 64-bit register");
                for (int64_t i = 2; i <= 3; ++i) {
                    advance();
                    expect(
                        d.instruction.mnemonic == ZYDIS_MNEMONIC_OR &&
                            is_register(d.operands[0], *limb) &&
                            is_limb(d.operands[1], word, i),
                        std::format(
                            "`or {}` with limb {} of the word",
                            ZydisRegisterGetString(*limb),
                            i));
                }
            }
            else {
                std::optional<ZydisRegister> const a = gpr64(d.operands[0]);
                std::optional<ZydisRegister> const b = gpr64(d.operands[1]);
                auto const is_limb_register = [&](ZydisRegister const r) {
                    return r != idx && r != ZYDIS_REGISTER_RAX &&
                           r != ZYDIS_REGISTER_RSP && r != ZYDIS_REGISTER_RBP;
                };
                expect(
                    d.instruction.mnemonic == ZYDIS_MNEMONIC_OR && a && b &&
                        *a != *b && is_limb_register(*a) &&
                        is_limb_register(*b),
                    "`or` of two other 64-bit registers");
                advance();
                std::optional<ZydisRegister> const c = gpr64(d.operands[1]);
                expect(
                    d.instruction.mnemonic == ZYDIS_MNEMONIC_OR &&
                        is_register(d.operands[0], *a) && c && *c != *a &&
                        *c != *b && is_limb_register(*c),
                    std::format(
                        "`or {}` with a third 64-bit register",
                        ZydisRegisterGetString(*a)));
            }

            advance();
            expect(
                branches_to_error(input, offset, d, ZYDIS_MNEMONIC_JNZ),
                "`jnz` to the error label");

            advance();
            size_t const lea = offset;
            auto const is_table_address = [&] {
                ZydisDecodedOperand const &op = d.operands[1];
                if (op.type != ZYDIS_OPERAND_TYPE_MEMORY ||
                    op.mem.base != ZYDIS_REGISTER_RIP ||
                    op.mem.index != ZYDIS_REGISTER_NONE) {
                    return false;
                }
                ZyanU64 address = 0;
                ZyanStatus const status = ZydisCalcAbsoluteAddress(
                    &d.instruction,
                    &op,
                    std::bit_cast<uint64_t>(input.code.data() + offset),
                    &address);
                MONAD_ASSERT(ZYAN_SUCCESS(status));
                return address ==
                       std::bit_cast<uint64_t>(input.jump_table.data());
            };
            expect(
                d.instruction.mnemonic == ZYDIS_MNEMONIC_LEA &&
                    is_register(d.operands[0], ZYDIS_REGISTER_RAX) &&
                    is_table_address(),
                "`lea rax` of the jump table's address");

            advance();
            ZydisDecodedOperand const &entry = d.operands[1];
            expect(
                d.instruction.mnemonic == ZYDIS_MNEMONIC_MOVSXD &&
                    is_register(d.operands[0], ZYDIS_REGISTER_RCX) &&
                    entry.type == ZYDIS_OPERAND_TYPE_MEMORY &&
                    entry.size == 32 &&
                    entry.mem.type == ZYDIS_MEMOP_TYPE_MEM &&
                    entry.mem.base == ZYDIS_REGISTER_RAX &&
                    entry.mem.index == idx && entry.mem.scale == 4 &&
                    entry.mem.disp.value == 0 &&
                    entry.mem.segment == ZYDIS_REGISTER_DS,
                std::format(
                    "`movsxd rcx` of the entry at index {}",
                    ZydisRegisterGetString(idx)));

            advance();
            expect(
                d.instruction.mnemonic == ZYDIS_MNEMONIC_ADD &&
                    is_register(d.operands[0], ZYDIS_REGISTER_RAX) &&
                    is_register(d.operands[1], ZYDIS_REGISTER_RCX),
                "`add rax, rcx`");

            advance();
            expect(
                offset == jump.jump &&
                    d.instruction.mnemonic == ZYDIS_MNEMONIC_JMP &&
                    d.instruction.meta.branch_type == ZYDIS_BRANCH_TYPE_NEAR &&
                    (d.instruction.attributes & ZYDIS_ATTRIB_HAS_OPERANDSIZE) ==
                        0 &&
                    is_register(d.operands[0], ZYDIS_REGISTER_RAX),
                "`jmp rax` at the recorded indirect jump");
            return lea;
        }

        // `lea` is only where errors are reported.
        void check_jump_table(VerifierInput const &input, size_t const lea)
        {
            std::span<int32_t const> const table = input.jump_table;
            MONAD_ASSERT(table.size() <= std::numeric_limits<int32_t>::max());
            MONAD_ASSERT(input.error_label);
            uint64_t const code = std::bit_cast<uint64_t>(input.code.data());
            uint64_t const address = std::bit_cast<uint64_t>(table.data());
            if (address < code + input.code.size()) {
                fail(
                    input,
                    lea,
                    std::format(
                        "jump table at 0x{:x} is not after the code", address));
            }
            uint64_t const table_offset = address - code;
            MONAD_ASSERT(table_offset <= std::numeric_limits<uint32_t>::max());

            std::vector<std::optional<uint32_t>> jump_dests(table.size());
            for (VerifierBlock const &block : input.blocks) {
                if (!block.is_jump_dest) {
                    continue;
                }
                if (block.evm_offset >= table.size()) {
                    fail(
                        input,
                        lea,
                        std::format(
                            "JUMPDEST block 0x{:x} is past the end of the jump "
                            "table",
                            block.evm_offset));
                }
                if (block.native_offset >= input.blocks_end) {
                    fail(
                        input,
                        lea,
                        std::format(
                            "JUMPDEST block 0x{:x} recorded at 0x{:x}, after "
                            "the last block",
                            block.evm_offset,
                            block.native_offset));
                }
                MONAD_ASSERT_PRINTF(
                    !jump_dests[block.evm_offset],
                    "JUMPDEST block 0x%x recorded twice",
                    block.evm_offset);
                jump_dests[block.evm_offset] = block.native_offset;
            }
            for (size_t b = 0; b < table.size(); ++b) {
                int64_t const target =
                    static_cast<int64_t>(table_offset) + table[b];
                uint32_t const expected =
                    jump_dests[b].value_or(*input.error_label);
                if (target != expected) {
                    fail(
                        input,
                        lea,
                        std::format(
                            "jump table entry 0x{:x} targets {:#x}, expected "
                            "0x{:x}",
                            b,
                            target,
                            expected));
                }
            }
        }
    }

    void verify_native_code(VerifierInput const &input)
    {
        struct Branch
        {
            size_t offset;
            size_t target;
            bool is_handler_jump;
        };

        MONAD_ASSERT_PRINTF(
            input.blocks_end <= input.code.size(),
            "end of the last block recorded at 0x%x, past the end of the code",
            input.blocks_end);
        MONAD_ASSERT_PRINTF(
            std::ranges::is_sorted(
                input.blocks, {}, &VerifierBlock::native_offset),
            "block starts recorded out of order");

        ZydisDecoder const decoder = make_decoder();
        Decoded d;
        std::vector<bool> is_start(input.code.size());
        std::vector<Branch> branches;
        size_t next_call = 0;
        size_t next_handler = 0;
        size_t next_indirect = 0;
        bool falls_through = false;
        size_t last = 0;
        for (size_t offset = 0; offset < input.code.size();
             offset += d.instruction.length) {
            ZyanStatus const status = decode(decoder, input.code, offset, d);
            if (!ZYAN_SUCCESS(status)) {
                fail(
                    input,
                    offset,
                    std::format(
                        "undecodable bytes (Zydis status 0x{:x})", status));
            }
            is_start[offset] = true;
            last = offset;

            if (falls_through) {
                if (offset == input.error_label) {
                    fail(
                        input,
                        offset,
                        "error block reached by falling through");
                }
                if (next_handler < input.handlers.size() &&
                    input.handlers[next_handler].entry == offset) {
                    fail(input, offset, "handler reached by falling through");
                }
            }

            bool const recorded =
                next_call < input.calls.size() &&
                input.calls[next_call].native_offset == offset;
            if (d.instruction.mnemonic == ZYDIS_MNEMONIC_CALL) {
                if (!recorded) {
                    fail(input, offset, "call the emitter did not record");
                }
                check_call(input, offset, d, input.calls[next_call]);
                ++next_call;
            }
            else if (recorded) {
                fail(input, offset, "emitter recorded a call here");
            }
            if (next_call < input.calls.size() &&
                input.calls[next_call].native_offset <
                    offset + d.instruction.length) {
                fail(
                    input,
                    offset,
                    std::format(
                        "emitter recorded a call at 0x{:x}, inside this "
                        "instruction",
                        input.calls[next_call].native_offset));
            }

            std::optional<size_t> target;
            if (d.instruction.mnemonic != ZYDIS_MNEMONIC_CALL &&
                d.instruction.operand_count_visible > 0 &&
                d.operands[0].type == ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                d.operands[0].imm.is_relative) {
                target = branch_target(input, offset, d);
            }
            bool const is_handler_jump =
                next_handler < input.handlers.size() &&
                input.handlers[next_handler].jump == offset;
            if (is_handler_jump) {
                uint32_t const resume = input.handlers[next_handler].resume;
                if (!target || d.instruction.mnemonic != ZYDIS_MNEMONIC_JMP ||
                    *target != resume) {
                    fail(
                        input,
                        offset,
                        std::format(
                            "recorded handler jump is not `jmp` to 0x{:x}",
                            resume));
                }
                ++next_handler;
            }
            if (next_handler < input.handlers.size() &&
                input.handlers[next_handler].jump <
                    offset + d.instruction.length) {
                fail(
                    input,
                    offset,
                    std::format(
                        "emitter recorded a handler jump at 0x{:x}, inside "
                        "this instruction",
                        input.handlers[next_handler].jump));
            }
            bool const indirect_recorded =
                next_indirect < input.indirect_jumps.size() &&
                input.indirect_jumps[next_indirect].jump == offset;
            if (d.instruction.mnemonic == ZYDIS_MNEMONIC_JMP && !target) {
                if (!indirect_recorded) {
                    fail(
                        input,
                        offset,
                        "indirect jump the emitter did not record");
                }
                ++next_indirect;
            }
            else if (indirect_recorded) {
                fail(input, offset, "emitter recorded an indirect jump here");
            }
            if (next_indirect < input.indirect_jumps.size() &&
                input.indirect_jumps[next_indirect].jump <
                    offset + d.instruction.length) {
                fail(
                    input,
                    offset,
                    std::format(
                        "emitter recorded an indirect jump at 0x{:x}, inside "
                        "this instruction",
                        input.indirect_jumps[next_indirect].jump));
            }
            if (target) {
                branches.push_back(
                    {.offset = offset,
                     .target = *target,
                     .is_handler_jump = is_handler_jump});
            }

            // Alignment padding in the tail after a `jmp` or `ret` is
            // unreachable, except at an exit label.
            if (d.instruction.mnemonic != ZYDIS_MNEMONIC_NOP ||
                offset < input.blocks_end || offset == input.error_label ||
                offset == input.epilogue) {
                falls_through = d.instruction.mnemonic != ZYDIS_MNEMONIC_JMP &&
                                d.instruction.mnemonic != ZYDIS_MNEMONIC_RET;
            }
        }
        if (falls_through) {
            fail(input, last, "falls through off the end of the code");
        }
        MONAD_ASSERT_PRINTF(
            next_call == input.calls.size(),
            "emitter recorded a call at 0x%x, past the end of the code",
            input.calls[next_call].native_offset);
        MONAD_ASSERT_PRINTF(
            next_handler == input.handlers.size(),
            "emitter recorded a handler jump at 0x%x, past the end of the code",
            input.handlers[next_handler].jump);
        MONAD_ASSERT_PRINTF(
            next_indirect == input.indirect_jumps.size(),
            "emitter recorded an indirect jump at 0x%x, past the end of the "
            "code",
            input.indirect_jumps[next_indirect].jump);

        for (VerifierBlock const &block : input.blocks) {
            if (block.native_offset < input.code.size() &&
                !is_start[block.native_offset]) {
                fail(
                    input,
                    block.native_offset,
                    "block start recorded inside an instruction");
            }
        }
        if (input.blocks_end < input.code.size() &&
            !is_start[input.blocks_end]) {
            fail(
                input,
                input.blocks_end,
                "end of the last block recorded inside an instruction");
        }
        auto const check_exit = [&](std::optional<uint32_t> const recorded,
                                    char const *const name) {
            if (!recorded) {
                return;
            }
            uint32_t const label = *recorded;
            MONAD_ASSERT_PRINTF(
                label < input.code.size(),
                "emitter recorded the %s at 0x%x, past the end of the code",
                name,
                label);
            if (label < input.blocks_end) {
                fail(
                    input,
                    label,
                    std::format(
                        "{} recorded before the end of the last block", name));
            }
            if (!is_start[label]) {
                fail(
                    input,
                    label,
                    std::format("{} recorded inside an instruction", name));
            }
            for (VerifierHandler const &handler : input.handlers) {
                if (label >= handler.entry && label <= handler.jump) {
                    fail(
                        input,
                        label,
                        std::format(
                            "{} recorded inside the handler at 0x{:x}",
                            name,
                            handler.entry));
                }
            }
        };
        check_exit(input.error_label, "error label");
        check_exit(input.epilogue, "epilogue");
        size_t handlers_start = input.blocks_end;
        for (VerifierHandler const &handler : input.handlers) {
            if (handler.jump <= handler.entry) {
                fail(
                    input,
                    handler.jump,
                    std::format(
                        "handler jump recorded at or before its entry 0x{:x}",
                        handler.entry));
            }
            if (handler.entry < handlers_start) {
                fail(
                    input,
                    handler.entry,
                    "handler entry recorded before the end of the last block "
                    "or of the previous handler");
            }
            if (!is_start[handler.entry]) {
                fail(
                    input,
                    handler.entry,
                    "handler entry recorded inside an instruction");
            }
            if (!block_index(input, handler.resume)) {
                fail(
                    input,
                    handler.jump,
                    std::format(
                        "handler resumes at 0x{:x}, {}",
                        handler.resume,
                        describe_location(input, handler.resume)));
            }
            handlers_start = handler.jump + 1;
        }
        for (size_t i = 0; i < input.indirect_jumps.size(); ++i) {
            VerifierIndirectJump const &jump = input.indirect_jumps[i];
            if (jump.start >= jump.jump) {
                fail(
                    input,
                    jump.jump,
                    std::format(
                        "jump table sequence recorded at 0x{:x}, not before "
                        "its jump",
                        jump.start));
            }
            if (!is_start[jump.start]) {
                fail(
                    input,
                    jump.jump,
                    std::format(
                        "jump table sequence recorded at 0x{:x}, inside an "
                        "instruction",
                        jump.start));
            }
            if (i > 0 && jump.start <= input.indirect_jumps[i - 1].jump) {
                fail(
                    input,
                    jump.jump,
                    std::format(
                        "jump table sequence recorded at 0x{:x}, before the "
                        "previous indirect jump",
                        jump.start));
            }
            auto const block = block_index(input, jump.start);
            if (!block || block_end(input, *block) <= jump.jump) {
                fail(
                    input,
                    jump.jump,
                    std::format(
                        "jump table sequence from 0x{:x} is not inside one "
                        "block",
                        jump.start));
            }
        }
        if (!input.indirect_jumps.empty() && input.jump_table.empty()) {
            fail(
                input,
                input.indirect_jumps.front().jump,
                "indirect jump with no jump table");
        }
        MONAD_ASSERT_PRINTF(
            input.jump_table.empty() || !input.indirect_jumps.empty(),
            "jump table recorded with no indirect jumps");

        for (Branch const &branch : branches) {
            if (!is_start[branch.target]) {
                fail(
                    input,
                    branch.offset,
                    std::format(
                        "branch to 0x{:x}, inside an instruction",
                        branch.target));
            }
            if (!branch.is_handler_jump &&
                !is_allowed_target(input, branch.offset, branch.target)) {
                fail(
                    input,
                    branch.offset,
                    std::format(
                        "branch to 0x{:x} ({}) is not an allowed target",
                        branch.target,
                        describe_location(input, branch.target)));
            }
            auto const jump = std::lower_bound(
                input.indirect_jumps.begin(),
                input.indirect_jumps.end(),
                branch.target,
                [](VerifierIndirectJump const &j, size_t const off) {
                    return j.start < off;
                });
            if (jump != input.indirect_jumps.begin() &&
                branch.target <= std::prev(jump)->jump) {
                fail(
                    input,
                    branch.offset,
                    std::format(
                        "branch to 0x{:x}, inside the jump table sequence at "
                        "0x{:x}",
                        branch.target,
                        std::prev(jump)->start));
            }
        }

        std::optional<size_t> first_lea;
        for (VerifierIndirectJump const &jump : input.indirect_jumps) {
            size_t const lea = check_indirect_jump(input, decoder, jump);
            first_lea = first_lea.value_or(lea);
        }
        if (first_lea) {
            check_jump_table(input, *first_lea);
        }

        if (std::ranges::any_of(input.blocks, [](VerifierBlock const &b) {
                return b.static_gas.has_value();
            })) {
            for (size_t i = 0; i < input.blocks.size(); ++i) {
                check_gas(input, decoder, i);
            }
        }
    }
}
