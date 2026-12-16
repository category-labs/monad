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

#include <zkvm/state/borrowed_varcode.hpp>

#include <category/core/byte_string.hpp>
#include <category/core/monad_exception.hpp>
#include <category/execution/ethereum/rlp/execution_witness.hpp>
#include <category/vm/code.hpp>
#include <category/vm/interpreter/intercode.hpp>
#include <category/vm/interpreter/jumpdest_scan.hpp>

#include <cstdint>
#include <memory>
#include <span>

namespace monad::zkvm
{
    namespace
    {
        // Reads a witness code in place instead of copying it. The witness
        // provides what the copy would: `code` is 8-byte aligned, followed by
        // zero padding, and outlives every Intercode. It provides no padding
        // before the code: only the AVX2 PUSH, not the guest's, reads there.
        class BorrowedIntercode : public vm::Intercode
        {
            static_assert(WITNESS_CODE_ZERO_PADDING == end_padding_size);

            // The base's own, empty buffer, which its destructor frees.
            uint8_t *const own_buffer_;

        public:
            explicit BorrowedIntercode(byte_string_view const code)
                : Intercode{std::span<uint8_t const>{}}
                , own_buffer_{padded_code_}
            {
                MONAD_ASSERT_THROW(
                    code.size() <= *vm::interpreter::code_size_t::max(),
                    "Code size exceeds maximum representable value");
                code_size_ = vm::interpreter::code_size_t::unsafe_from(
                    static_cast<uint32_t>(code.size()));
                jumpdest_map_.resize(
                    vm::interpreter::detail::jumpdest_word_count(code.size()));
                vm::interpreter::detail::find_jumpdests_scalar(
                    code.data(), code.size(), jumpdest_map_.data());
                // Last: if this constructor throws, only the base's destructor
                // runs.
                padded_code_ = const_cast<uint8_t *>(code.data());
            }

            BorrowedIntercode(BorrowedIntercode const &) = delete;
            BorrowedIntercode &operator=(BorrowedIntercode const &) = delete;

            ~BorrowedIntercode()
            {
                padded_code_ = own_buffer_;
            }
        };
    }

    vm::SharedVarcode borrowed_varcode(byte_string_view const code)
    {
        return std::make_shared<vm::Varcode>(
            std::make_shared<BorrowedIntercode const>(code));
    }
}
