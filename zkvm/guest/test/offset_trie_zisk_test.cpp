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

// Differential lookup checks executed by the ZisK guest.
#include <category/core/cases.hpp>
#include <category/execution/ethereum/db/offset_trie.hpp>
#include <io-interface/zkvm_io.h>

#include <optional>

using namespace monad;
using namespace monad::mpt;

namespace
{
    // Independent traversal: consume one nibble and compare leaves nibble by
    // nibble.
    NodeViewBase reference_find(OffsetTrie const &trie, NibblesView key)
    {
        NodeId id = trie.root;
        while (id != NULL_ID) {
            auto const node = trie.get_original(id);
            // Typed views are only handed out by match. Each case returns the
            // answer, or moves to the next node and returns nullopt.
            std::optional<NodeViewBase> const found = match(
                node,
                Cases{
                    [&](BranchView const branch)
                        -> std::optional<NodeViewBase> {
                        if (key.nibble_size() == 0) {
                            return trie.empty();
                        }
                        id = branch.child(key.get(0));
                        key = key.substr(1);
                        return std::nullopt;
                    },
                    [&](ExtView const ext) -> std::optional<NodeViewBase> {
                        auto const path = ext.path();
                        if (path.nibble_size() > key.nibble_size()) {
                            return trie.empty();
                        }
                        for (unsigned i = 0; i < path.nibble_size(); ++i) {
                            if (path.get(i) != key.get(i)) {
                                return trie.empty();
                            }
                        }
                        key = key.substr(path.nibble_size());
                        id = ext.child();
                        return std::nullopt;
                    },
                    [&](StorageLeafView const leaf)
                        -> std::optional<NodeViewBase> {
                        auto const path = leaf.path();
                        if (path.nibble_size() != key.nibble_size()) {
                            return trie.empty();
                        }
                        for (unsigned i = 0; i < path.nibble_size(); ++i) {
                            if (path.get(i) != key.get(i)) {
                                return trie.empty();
                            }
                        }
                        return node;
                    },
                    // The tests build no other node kind.
                    [&](auto) -> std::optional<NodeViewBase> {
                        return trie.empty();
                    }});
            if (found) {
                return *found;
            }
        }
        return trie.empty();
    }
}

extern "C" void monad_zkvm_execute_witness()
{
    uint32_t failures = 0;
    uint32_t cases = 0;
    for (unsigned const depth : {1u, 2u, 3u, 4u}) {
        for (unsigned const extension_length : {0u, 1u, 2u}) {
            byte_string blob{'M', 'Z', 'W', 1, 0, 0, 0, 0};
            alignas(8) unsigned char key_bytes[32];
            std::memset(key_bytes, 0x12, sizeof(key_bytes));
            NibblesView const key{0, 64, key_bytes};
            Nibbles leaf_path{64 - depth - extension_length};
            for (unsigned i = 0; i < leaf_path.nibble_size(); ++i) {
                leaf_path.set(i, key.get(depth + extension_length + i));
            }
            auto root = static_cast<node_id_wire_t>(blob.size());
            append_storage(blob, NibblesView{leaf_path}, bytes32_t{});
            // Change serialized padding after the writer has canonicalized it:
            // the high nibble of an odd path's first byte, after the tag, the
            // 32-byte value and the nibble count.
            if (leaf_path.nibble_size() % 2 != 0) {
                blob[static_cast<uint32_t>(root) + 34] |= 0xf0;
            }
            if (extension_length != 0) {
                node_id_wire_t const child = root;
                root = static_cast<node_id_wire_t>(blob.size());
                append_ext(blob, key.substr(depth, extension_length), child);
            }
            for (unsigned level = depth; level-- > 0;) {
                std::array<node_id_wire_t, 16> children{};
                children[key.get(level)] = root;
                root = static_cast<node_id_wire_t>(blob.size());
                append_branch(blob, children);
            }
            auto const root_offset = static_cast<uint32_t>(root);
            std::memcpy(blob.data() + 4, &root_offset, sizeof(root_offset));
            OffsetTrie const trie{blob};
            // Exact match, then one mismatch at every key position. This also
            // exercises missing high/low children and extension mismatches.
            for (unsigned mismatch = 0; mismatch <= 64; ++mismatch) {
                alignas(8) unsigned char query_bytes[32];
                std::memcpy(query_bytes, key_bytes, sizeof(key_bytes));
                if (mismatch < 64) {
                    set_nibble(
                        query_bytes, mismatch, (key.get(mismatch) + 1) % 16);
                }
                NibblesView const query{0, 64, query_bytes};
                auto const expected = reference_find(trie, query);
                auto const actual = trie.find_original(trie.root, query);
                failures += actual.bytes() != expected.bytes();
                ++cases;
            }
        }
    }
    unsigned char output[32]{0, 0, 0, 0, 'M', 'P', 'T', '1'};
    std::memcpy(output, &failures, sizeof(failures));
    std::memcpy(output + 8, &cases, sizeof(cases));
    write_output(output, sizeof(output));
}
