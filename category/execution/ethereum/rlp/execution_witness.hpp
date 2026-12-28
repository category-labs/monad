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

#include <category/core/address.hpp>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/result.hpp>

#include <ankerl/unordered_dense.h>

#include <cstdint>
#include <span>

MONAD_NAMESPACE_BEGIN

/// A shallowly-parsed witness bundle. Every field is a byte_string_view
/// pointing into the original witness bytes; the caller must keep that
/// buffer alive for as long as this struct is used.
///
/// Wire format (6-field RLP list):
///   [0] block_rlp                     RLP-encoded block
///   [1] nodes                         offset-format node blob (see
///                                     offset_trie.hpp) in a list envelope
///   [2] codes                         contract bytecodes laid out for use
///                                     in place (see below) in a list
///                                     envelope
///   [3] [header...]                   RLP list of ancestor block headers
///   [4] [address...]                  Parent sender+authority set
///   [5] [address...]                  Grandparent sender+authority set
///
/// Fields [4] and [5] can be left unpopulated for chains/revisions where
/// can_sender_dip_into_reserve is not active (EVM traits, pre-MONAD_FOUR).
///
/// Field [2] holds a byte p, p filler bytes that the encoder zeroes and the
/// reader skips without checking them, then for each code its length n
/// as a little-endian u64, its n bytes, and zero bytes up to the next
/// multiple of 8 at least WITNESS_CODE_ZERO_PADDING bytes past the code. The
/// encoder picks p so that every code starts at an offset of the witness that
/// is a multiple of 8: a reader that holds the witness at an 8-byte aligned
/// address can hash each code, and run it, where it lies.
struct ExecutionWitness
{
    byte_string_view block_rlp;
    byte_string_view encoded_nodes;
    byte_string_view encoded_codes;
    byte_string_view encoded_headers;
    byte_string_view encoded_parent_senders_and_authorities;
    byte_string_view encoded_grandparent_senders_and_authorities;
};

Result<ExecutionWitness>
parse_execution_witness(byte_string_view witness_bytes);

/// Zero bytes that follow every code of field [2]: 32 for a truncated PUSH32
/// and 1 for the STOP past the last instruction.
inline constexpr size_t WITNESS_CODE_ZERO_PADDING = 33;

/// Bytes a code of `code_size` bytes takes in field [2] after its length.
constexpr size_t witness_code_padded_size(size_t const code_size)
{
    return (code_size + WITNESS_CODE_ZERO_PADDING + 7) & ~size_t{7};
}

/// The code records of field [2], past its filler.
Result<byte_string_view> witness_code_records(byte_string_view encoded_codes);

/// Takes the next code off `records`: checks its length against what is left
/// and that its padding is zero, which the code's hash does not cover.
Result<byte_string_view> next_witness_code(byte_string_view &records);

byte_string encode_execution_witness(
    byte_string_view block_rlp, byte_string_view nodes,
    std::span<byte_string const> codes, std::span<byte_string const> headers,
    ankerl::unordered_dense::segmented_set<Address> const
        *const parent_senders_and_authorities = nullptr,
    ankerl::unordered_dense::segmented_set<Address> const
        *const grandparent_senders_and_authorities = nullptr);

MONAD_NAMESPACE_END
