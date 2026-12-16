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

#include <category/core/monad_exception.hpp>
#include <category/execution/ethereum/rlp/execution_witness.hpp>
#include <category/vm/interpreter/intercode.hpp>
#include <zkvm/state/borrowed_varcode.hpp>

#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <vector>

using monad::vm::interpreter::Intercode;

TEST(GuestIntercode, BorrowedCodeReadsLikeACopy)
{
    // A 0x5b in PUSH data, a JUMPDEST, then a truncated PUSH32.
    std::vector<uint8_t> const source{0x60, 0x5b, 0x5b, 0x7f, 0x5b, 0x5b};
    // The witness supplies 32 readable bytes before the code and zero padding.
    std::vector<uint64_t> words(16, 0);
    auto *const code = reinterpret_cast<uint8_t *>(words.data()) + 32;
    std::ranges::copy(source, code);
    Intercode const copy{source};
    {
        auto const varcode =
            monad::zkvm::borrowed_varcode({code, source.size()});
        Intercode const &borrowed = *varcode->intercode();
        EXPECT_EQ(borrowed.code(), code);
        ASSERT_EQ(borrowed.size(), copy.size());
        size_t const padded = copy.size() + monad::WITNESS_CODE_ZERO_PADDING;
        EXPECT_EQ(std::memcmp(borrowed.code(), copy.code(), padded), 0);
        for (size_t pc = 0; pc <= copy.size(); ++pc) {
            EXPECT_EQ(borrowed.is_jumpdest(pc), pc == 2) << pc;
            EXPECT_EQ(copy.is_jumpdest(pc), pc == 2) << pc;
        }
    }
    // Destruction did not free the borrowed bytes.
    EXPECT_TRUE(std::equal(source.begin(), source.end(), code));
}

TEST(GuestIntercode, OversizedBorrowedCodeThrowsWithoutFreeingIt)
{
    size_t const size = *monad::vm::interpreter::code_size_t::max() + size_t{1};
    std::vector<uint8_t> const code(size, 0);
    EXPECT_THROW(
        monad::zkvm::borrowed_varcode({code.data(), size}),
        monad::MonadException);
}
