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
