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

// Run the production guest counter, including orc.b, against scalar reads.
#include <category/execution/ethereum/calldata_tokens.hpp>
#include <io-interface/zkvm_io.h>

#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>

#if !defined(__riscv_zbb) || __riscv_xlen != 64
    #error "This test requires the actual RV64 Zbb calldata counter"
#endif

namespace
{
    monad::CalldataTokens scalar_count(monad::byte_string_view const data)
    {
        // Volatile reads keep the reference byte-wise and independent of orc.b.
        auto const volatile *cursor = data.data();
        uint64_t zeros = 0;
        for (size_t i = 0; i < data.size(); ++i) {
            zeros += cursor[i] == 0;
        }
        return {zeros, data.size() - zeros};
    }

    bool matches(monad::byte_string_view const data)
    {
        auto const expected = scalar_count(data);
        auto const actual = monad::detail::count_calldata_tokens(data);
        return actual.zeros == expected.zeros &&
               actual.nonzeros == expected.nonzeros;
    }
}

extern "C" void monad_zkvm_execute_witness()
{
    unsigned char const *input = nullptr;
    size_t input_size = 0;
    read_input(&input, &input_size);
    uint32_t random_state = input_size == 0 ? 1 : input[0] + 1;
    uint32_t failures = 0;
    uint32_t cases = 0;
    auto const check = [&](bool const ok) {
        failures += !ok;
        ++cases;
    };

    check(matches({})); // Empty view, including a null data pointer.
    monad::Transaction tx{};
    for (size_t length :
         {size_t{0}, size_t{7}, size_t{8}, size_t{9}, size_t{65}}) {
        tx.data.resize(length);
        for (size_t i = 0; i < length; ++i) {
            tx.data[i] = i % 3 == 0 ? 0 : 0x80;
        }
        auto const actual = monad::detail::count_calldata_tokens(tx);
        auto const expected = scalar_count(monad::byte_string_view{tx.data});
        check(
            actual.zeros == expected.zeros &&
            actual.nonzeros == expected.nonzeros);
        // Also exercise the public entry point linked from transaction_gas.cpp.
        auto const public_counts = monad::tokens_in_calldata(tx);
        check(
            public_counts.zeros == expected.zeros &&
            public_counts.nonzeros == expected.nonzeros);
    }

    alignas(8) std::array<unsigned char, 1040> buffer{};
    constexpr std::array<unsigned char, 8> mixed{
        0, 1, 0x80, 0xff, 0, 0x7f, 2, 0};
    constexpr std::array<size_t, 12> longer_lengths{
        63, 64, 65, 127, 128, 129, 255, 256, 257, 1023, 1024, 1025};
    for (unsigned pattern = 0; pattern < 6; ++pattern) {
        for (size_t i = 0; i < buffer.size(); ++i) {
            random_state ^= random_state << 13;
            random_state ^= random_state >> 17;
            random_state ^= random_state << 5;
            switch (pattern) {
            case 0:
                buffer[i] = 0;
                break;
            case 1:
                buffer[i] = 0xff;
                break;
            case 2:
                buffer[i] = 0x80;
                break;
            case 3:
                buffer[i] = mixed[i % mixed.size()];
                break;
            case 4:
                buffer[i] = i % 2 == 0 ? 0 : 1;
                break;
            default:
                buffer[i] = static_cast<unsigned char>(random_state);
                break;
            }
        }
        for (size_t alignment = 0; alignment < 8; ++alignment) {
            for (size_t length = 0; length <= 33; ++length) {
                check(matches({buffer.data() + alignment, length}));
            }
            for (size_t length : longer_lengths) {
                check(matches({buffer.data() + alignment, length}));
            }
        }
    }
    // Every byte value, including bytes whose high bit is set, in each lane.
    for (unsigned value = 0; value < 256; ++value) {
        buffer.fill(0);
        for (size_t lane = 0; lane < 8; ++lane) {
            buffer[lane] = static_cast<unsigned char>(value);
            check(matches({buffer.data(), 8}));
            buffer[lane] = 0;
        }
    }
    // Report only after the complete run; an empty output cannot pass.
    unsigned char output[32]{0, 0, 0, 0, 'C', 'D', 'T', '1'};
    std::memcpy(output, &failures, sizeof(failures));
    std::memcpy(output + 8, &cases, sizeof(cases));
    write_output(output, sizeof(output));
}
