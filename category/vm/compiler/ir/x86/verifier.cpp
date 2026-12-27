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
#include <span>
#include <string>
#include <string_view>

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

        std::string
        describe_location(VerifierInput const &input, size_t const offset)
        {
            if (offset >= input.blocks_end) {
                return "after the last block";
            }
            auto const block = std::upper_bound(
                input.blocks.begin(),
                input.blocks.end(),
                offset,
                [](size_t const off, VerifierBlock const &b) {
                    return off < b.native_offset;
                });
            if (block == input.blocks.begin()) {
                return "before the first block";
            }
            return std::format(
                "EVM block 0x{:x}", std::prev(block)->evm_offset);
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
    }

    void verify_native_code(VerifierInput const &input)
    {
        ZydisDecoder const decoder = make_decoder();
        Decoded d;
        size_t next_call = 0;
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
        }
        MONAD_ASSERT_PRINTF(
            next_call == input.calls.size(),
            "emitter recorded a call at 0x%x, past the end of the code",
            input.calls[next_call].native_offset);
    }
}
