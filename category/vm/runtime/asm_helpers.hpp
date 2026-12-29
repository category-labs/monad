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

#pragma once

#include <algorithm>
#include <array>
#include <cstdint>
#include <utility>

// The register conventions JIT code relies on when it calls the asm helpers in
// `context.S`, `transmute.S` and `math.S`. Change a helper and its entry
// together.

namespace monad::vm::runtime
{
    // Bit `i` stands for general register `i` in x86 numbering (`rax` 0,
    // `rcx` 1, `rdx` 2, `rbx` 3, `rsp` 4, `rbp` 5, `rsi` 6, `rdi` 7, `r8` to
    // `r15`), or for vector register `i` (`ymm0` to `ymm15`).
    using RegMask = uint16_t;

    namespace reg_mask
    {
        inline constexpr RegMask rax = 1 << 0;
        inline constexpr RegMask rcx = 1 << 1;
        inline constexpr RegMask rdx = 1 << 2;
        inline constexpr RegMask rbx = 1 << 3;
        inline constexpr RegMask rsi = 1 << 6;
        inline constexpr RegMask rdi = 1 << 7;
        inline constexpr RegMask r8 = 1 << 8;
        inline constexpr RegMask r9 = 1 << 9;
        inline constexpr RegMask r10 = 1 << 10;
        inline constexpr RegMask r11 = 1 << 11;
        inline constexpr RegMask ymm15 = 1 << 15;

        // `ymm<first>` to `ymm15`.
        constexpr RegMask ymm_from(unsigned const first)
        {
            return static_cast<RegMask>(0xffffu << first);
        }
    }

    enum class AsmHelper : uint8_t
    {
        IncreaseMemoryRawV1,
        IncreaseMemoryRawMIP3,
        LoadBoundedLeRaw,
        Mul,
        Mul192,
        Count,
    };

    inline constexpr std::array asm_helpers{
        AsmHelper::IncreaseMemoryRawV1,
        AsmHelper::IncreaseMemoryRawMIP3,
        AsmHelper::LoadBoundedLeRaw,
        AsmHelper::Mul,
        AsmHelper::Mul192,
    };

    static_assert(asm_helpers.size() == std::to_underlying(AsmHelper::Count));

    // A helper may change the status flags and the registers in `scratch_gp`
    // and `scratch_vec`, and keeps every other general and `ymm` register. The
    // memory helpers' path into C++ also assumes `rsp` is 16-byte aligned at
    // the call.
    struct AsmHelperRegs
    {
        RegMask args;
        RegMask scratch_gp;
        RegMask scratch_vec;
        RegMask result_vec;

        constexpr bool operator==(AsmHelperRegs const &) const = default;
    };

    constexpr AsmHelperRegs asm_helper_regs(AsmHelper const helper)
    {
        using namespace reg_mask;
        switch (helper) {
        case AsmHelper::IncreaseMemoryRawV1:
        case AsmHelper::IncreaseMemoryRawMIP3:
            return {
                .args = rbx | rdi,
                .scratch_gp = rdi | rsi | rcx | rdx,
                .scratch_vec = ymm_from(5),
                .result_vec = 0};
        case AsmHelper::LoadBoundedLeRaw:
            return {
                .args = rdi | rsi,
                .scratch_gp = rdi | rsi | rcx | rdx,
                .scratch_vec = ymm_from(14),
                .result_vec = ymm15};
        case AsmHelper::Mul:
        case AsmHelper::Mul192:
            return {
                .args = rdi | rsi | rdx,
                .scratch_gp = rax | rcx | rdx | rsi | rdi | r8 | r9 | r10 | r11,
                .scratch_vec = 0,
                .result_vec = 0};
        case AsmHelper::Count:
            break;
        }
        std::unreachable();
    }

    static_assert(std::ranges::all_of(asm_helpers, [](AsmHelper const helper) {
        auto const regs = asm_helper_regs(helper);
        return (regs.result_vec & ~regs.scratch_vec) == 0;
    }));
}
