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

// Offset-format trie (wip_WITNESS_OFFSET_FORMAT.md): verify + views + open +
// lookup. Builds a small blob by hand (no encoder yet) and reads it back.

#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/cases.hpp>
#include <category/core/keccak.hpp>
#include <category/core/nibble.h>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/rlp/account_rlp.hpp>
#include <category/execution/ethereum/db/offset_trie.hpp>
#include <category/execution/ethereum/rlp/encode2.hpp>
#include <category/mpt/merkle/compact_encode.hpp>
#include <category/mpt/nibbles_view.hpp>

#include <gmock/gmock.h>
#include <gtest/gtest.h>

#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <initializer_list>
#include <optional>
#include <utility>
#include <vector>

using namespace monad;
using namespace monad::mpt;

namespace
{
    // Independent traversal: consume one nibble and compare leaves nibble by
    // nibble.
    NodeViewBase reference_find_storage(OffsetTrie const &trie, NibblesView key)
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

    mpt::Nibbles nibs_to_path(std::vector<uint8_t> const &nibs)
    {
        mpt::Nibbles p{nibs.size()};
        for (unsigned i = 0; i < nibs.size(); ++i) {
            p.set(i, nibs[i]);
        }
        return p;
    }

    // Builds an offset-format blob (§3/§4) for tests, post-order so every child
    // offset precedes its parent. Node bytes come from the production append_*
    // writers, so the node layout has a single source of truth; only the header
    // and the offset bookkeeping live here.
    struct BlobBuilder
    {
        byte_string buf;

        BlobBuilder()
            : buf{'M', 'Z', 'W', 0x01, 0, 0, 0, 0}
        {
        }

        uint32_t here() const
        {
            return static_cast<uint32_t>(buf.size());
        }

        uint32_t storage_leaf(std::vector<uint8_t> const &nibs, bytes32_t val)
        {
            uint32_t const off = here();
            mpt::Nibbles const path = nibs_to_path(nibs);
            append_storage(buf, mpt::NibblesView{path}, val);
            return off;
        }

        uint32_t digest(bytes32_t h)
        {
            uint32_t const off = here();
            append_digest(buf, h);
            return off;
        }

        uint32_t ext(std::vector<uint8_t> const &nibs, uint32_t const child)
        {
            uint32_t const off = here();
            mpt::Nibbles const path = nibs_to_path(nibs);
            append_ext(buf, mpt::NibblesView{path}, child);
            return off;
        }

        uint32_t branch(std::array<uint32_t, 16> const &ch)
        {
            uint32_t const off = here();
            append_branch(buf, ch);
            return off;
        }

        byte_string finalize(uint32_t const root_off)
        {
            // LE, matching read_node_id_wire (both sides assert a little-endian
            // host)
            std::memcpy(buf.data() + 4, &root_off, sizeof(root_off));
            return buf;
        }
    };

    // Typed views are only handed out by match, so read through it.
    std::optional<bytes32_t> storage_value(NodeViewBase const node)
    {
        return match(
            node,
            Cases{
                [](StorageLeafView l) -> std::optional<bytes32_t> {
                    return l.value();
                },
                [](auto) -> std::optional<bytes32_t> { return std::nullopt; }});
    }

    std::optional<bytes32_t> digest_hash(NodeViewBase const node)
    {
        return match(
            node,
            Cases{
                [](DigestView d) -> std::optional<bytes32_t> {
                    return d.hash();
                },
                [](auto) -> std::optional<bytes32_t> { return std::nullopt; }});
    }

    // Look `key` up through a view that starts `lead` nibbles into its
    // backing bytes: lead == 1 starts the cursor on a low nibble.
    std::optional<bytes32_t> find_storage(
        OffsetTrie const &store, std::vector<uint8_t> const &key,
        unsigned const lead)
    {
        mpt::Nibbles backing{key.size() + lead};
        for (unsigned i = 0; i < lead; ++i) {
            backing.set(i, 0xf);
        }
        for (unsigned i = 0; i < key.size(); ++i) {
            backing.set(lead + i, key[i]);
        }
        auto const found = store.try_find_original(
            store.root, mpt::NibblesView{backing}.substr(lead));
        EXPECT_TRUE(found.has_value());
        return found ? storage_value(*found) : std::nullopt;
    }

    // ── independent RLP oracle (allocating encode2 path) ────────────────────
    bytes32_t oracle_hash(byte_string const &rlp)
    {
        return to_bytes(keccak256(byte_string_view{rlp}));
    }

    // canonical RLP of a storage leaf: list[ compact(path,leaf), string(rlp(v))
    // ]
    byte_string
    oracle_storage_leaf(std::vector<uint8_t> const &nibs, bytes32_t v)
    {
        mpt::Nibbles const p = nibs_to_path(nibs);
        unsigned char cbuf[33]{};
        auto const compact = mpt::compact_encode(
            cbuf, mpt::NibblesView{p}, /*terminating=*/true);
        byte_string const trie_val = rlp::encode_string2(
            rlp::zeroless_view(to_byte_string_view(v.bytes)));
        return rlp::encode_list2(
            rlp::encode_string2(compact),
            rlp::encode_string2(byte_string_view{trie_val}));
    }

    // parent-facing reference of a child node's RLP
    byte_string oracle_ref(byte_string const &node_rlp)
    {
        if (node_rlp.size() < 32) {
            return node_rlp; // inline
        }
        return rlp::encode_string2(
            byte_string_view{oracle_hash(node_rlp).bytes, 32});
    }

    // canonical RLP of an account leaf:
    // list[ compact(path,leaf), string(acct) ]
    byte_string oracle_account_leaf(
        mpt::NibblesView const path, byte_string const &acct_rlp)
    {
        unsigned char cbuf[33]{};
        auto const compact =
            mpt::compact_encode(cbuf, path, /*terminating=*/true);
        return rlp::encode_list2(
            rlp::encode_string2(compact),
            rlp::encode_string2(byte_string_view{acct_rlp}));
    }

    // ── helpers for building a trie from scratch via OffsetTrie mutation
    // ────── NibblesView over a 32-byte key (64 nibbles, MSB-first).
    mpt::NibblesView key_view(bytes32_t const &k)
    {
        return mpt::NibblesView{byte_string_view{k.bytes, sizeof(k.bytes)}};
    }

    // The 64 nibbles of a 32-byte key, as the oracle helpers expect them.
    std::vector<uint8_t> key_nibbles(bytes32_t const &k)
    {
        std::vector<uint8_t> n(64);
        for (unsigned i = 0; i < 64; ++i) {
            n[i] = get_nibble(k.bytes, i);
        }
        return n;
    }

    // A 32-byte key from two marker bytes (first/last), so two keys can be made
    // to diverge at nibble 0 by choosing different high nibbles of byte 0.
    bytes32_t make_key(uint8_t const first, uint8_t const last)
    {
        bytes32_t k{};
        k.bytes[0] = first;
        k.bytes[31] = last;
        return k;
    }

    // An empty (root_off == 0) offset-trie blob to build onto.
    byte_string empty_blob()
    {
        BlobBuilder bb;
        return bb.finalize(0);
    }

    // Insert into the account trie, as PartialTrieDb::commit does: an empty
    // trie's root is NULL_ID, so the first leaf becomes the new root. Returns
    // the leaf id + path for the caller to put_acct.
    std::pair<NodeId, mpt::Nibbles>
    upsert_account(OffsetTrie &store, mpt::NibblesView const key)
    {
        auto const res = store.upsert_node(store.root, key);
        if (store.root == NULL_ID) {
            store.root = res.first;
        }
        return res;
    }
}

TEST(OffsetTrie, VerifyOpenViewsFind)
{
    bytes32_t v1{};
    v1.bytes[31] = 0x11;
    bytes32_t hdig{};
    for (auto &b : hdig.bytes) {
        b = 0xab;
    }

    BlobBuilder bb;
    uint32_t const leaf = bb.storage_leaf({0xa}, v1); // key tail = [a]
    uint32_t const dig = bb.digest(hdig);
    std::array<uint32_t, 16> ch{};
    ch[3] = leaf;
    ch[7] = dig;
    uint32_t const br = bb.branch(ch);
    byte_string const blob = bb.finalize(br);

    OffsetTrie const store{blob};
    EXPECT_EQ(static_cast<uint64_t>(store.root), br);

    // match the root branch through the view accessors
    bool const matched = match(
        store.get_current(store.root),
        Cases{
            [&](BranchView b) -> bool {
                EXPECT_EQ(static_cast<uint64_t>(b.child(3)), leaf);
                EXPECT_EQ(static_cast<uint64_t>(b.child(7)), dig);
                EXPECT_EQ(b.child(0), NULL_ID);
                EXPECT_EQ(storage_value(store.get_current(b.child(3))), v1);
                EXPECT_EQ(digest_hash(store.get_current(b.child(7))), hdig);
                return true;
            },
            [&](auto) -> bool { return false; }});
    EXPECT_TRUE(matched);

    // find the storage leaf by full key [3, a]
    mpt::Nibbles key{2};
    key.set(0, 3);
    key.set(1, 0xa);
    auto const found = store.find_original(store.root, mpt::NibblesView{key});
    EXPECT_EQ(found.tag(), LEAF_STORAGE);
    EXPECT_EQ(storage_value(found), v1);

    // absent key
    mpt::Nibbles absent{2};
    absent.set(0, 4);
    absent.set(1, 0x0);
    EXPECT_EQ(
        store.find_original(store.root, mpt::NibblesView{absent}).tag(), EMPTY);
}

TEST(OffsetTrie, TryFindOriginalReportsDigestAsUnproven)
{
    bytes32_t v1{};
    v1.bytes[31] = 0x11;
    bytes32_t hdig{};
    for (auto &b : hdig.bytes) {
        b = 0xab;
    }

    BlobBuilder bb;
    uint32_t const leaf = bb.storage_leaf({0xa}, v1); // key tail = [a]
    uint32_t const dig = bb.digest(hdig);
    std::array<uint32_t, 16> ch{};
    ch[3] = leaf;
    ch[7] = dig;
    uint32_t const br = bb.branch(ch);
    byte_string const blob = bb.finalize(br);
    OffsetTrie const store{blob};

    // present: the leaf under [3, a]
    mpt::Nibbles present{2};
    present.set(0, 3);
    present.set(1, 0xa);
    auto const found =
        store.try_find_original(store.root, mpt::NibblesView{present});
    ASSERT_TRUE(found.has_value());
    EXPECT_EQ(found->tag(), LEAF_STORAGE);
    EXPECT_EQ(storage_value(*found), v1);

    // absent: the empty child under [4] proves there is no such key
    mpt::Nibbles absent{2};
    absent.set(0, 4);
    absent.set(1, 0x0);
    auto const missing =
        store.try_find_original(store.root, mpt::NibblesView{absent});
    ASSERT_TRUE(missing.has_value());
    EXPECT_EQ(missing->tag(), EMPTY);

    // unproven: the walk under [7] hits the digest
    mpt::Nibbles hidden{2};
    hidden.set(0, 7);
    hidden.set(1, 0x0);
    EXPECT_FALSE(store.try_find_original(store.root, mpt::NibblesView{hidden})
                     .has_value());
}

TEST(OffsetTrieDeathTest, FindOriginalAbortsOnDigest)
{
    BlobBuilder bb;
    uint32_t const dig = bb.digest(bytes32_t{});
    std::array<uint32_t, 16> ch{};
    ch[7] = dig;
    uint32_t const br = bb.branch(ch);
    byte_string const blob = bb.finalize(br);
    OffsetTrie const store{blob};

    // the walk under [7] hits the digest: the witness proves nothing
    mpt::Nibbles hidden{2};
    hidden.set(0, 7);
    hidden.set(1, 0x0);
    EXPECT_DEATH(
        (void)store.find_original(store.root, mpt::NibblesView{hidden}),
        "incomplete witness");
}

// Lookups that descend through extensions, where the cursor skips a whole
// path and the next node compares against what is left of the key.
TEST(OffsetTrie, FindOriginalThroughExtensions)
{
    std::vector<uint8_t> const root_nibbles{0x1, 0x2, 0x3, 0x4};
    std::vector<uint8_t> const inner_nibbles{0x5, 0x6, 0x7, 0x8};
    auto const concat =
        [](std::initializer_list<std::vector<uint8_t>> const parts) {
            std::vector<uint8_t> out;
            for (auto const &part : parts) {
                out.insert(out.end(), part.begin(), part.end());
            }
            return out;
        };
    auto const value = [](uint8_t const last) {
        bytes32_t v{};
        v.bytes[31] = last;
        return v;
    };

    // Odd and even lengths for both extensions, so each one starts and ends
    // on either half of a key byte.
    for (size_t root_len = 1; root_len <= root_nibbles.size(); ++root_len) {
        for (size_t inner_len = 1; inner_len <= inner_nibbles.size();
             ++inner_len) {
            SCOPED_TRACE(
                testing::Message()
                << "root_len=" << root_len << " inner_len=" << inner_len);
            std::vector<uint8_t> const root_path{
                root_nibbles.begin(),
                root_nibbles.begin() + static_cast<ptrdiff_t>(root_len)};
            std::vector<uint8_t> const inner_path{
                inner_nibbles.begin(),
                inner_nibbles.begin() + static_cast<ptrdiff_t>(inner_len)};

            // root ext -> branch -> { [2]: leaf,
            //                         [9]: ext -> branch -> { [1]: leaf,
            //                                                 [e]: leaf } }
            std::vector<uint8_t> const tail_a{0xa, 0xb};
            std::vector<uint8_t> const tail_b{0xc};
            std::vector<uint8_t> const tail_c{0xd, 0xe, 0xf};
            BlobBuilder bb;
            uint32_t const leaf_a = bb.storage_leaf(tail_a, value(0xa1));
            uint32_t const leaf_b = bb.storage_leaf(tail_b, value(0xb2));
            uint32_t const leaf_c = bb.storage_leaf(tail_c, value(0xc3));
            std::array<uint32_t, 16> inner_children{};
            inner_children[0x1] = leaf_b;
            inner_children[0xe] = leaf_c;
            uint32_t const inner_ext =
                bb.ext(inner_path, bb.branch(inner_children));
            std::array<uint32_t, 16> root_children{};
            root_children[0x2] = leaf_a;
            root_children[0x9] = inner_ext;
            uint32_t const root_ext =
                bb.ext(root_path, bb.branch(root_children));
            byte_string const blob = bb.finalize(root_ext);
            OffsetTrie const store{blob};

            std::vector<std::pair<std::vector<uint8_t>, bytes32_t>> const
                present{
                    {concat({root_path, {0x2}, tail_a}), value(0xa1)},
                    {concat({root_path, {0x9}, inner_path, {0x1}, tail_b}),
                     value(0xb2)},
                    {concat({root_path, {0x9}, inner_path, {0xe}, tail_c}),
                     value(0xc3)},
                };

            for (unsigned lead = 0; lead < 2; ++lead) {
                SCOPED_TRACE(testing::Message() << "lead=" << lead);
                // A probe is found exactly when it is one of the present
                // keys.
                auto const check = [&](std::vector<uint8_t> const &probe) {
                    std::optional<bytes32_t> expected;
                    for (auto const &[key, stored] : present) {
                        if (key == probe) {
                            expected = stored;
                        }
                    }
                    EXPECT_EQ(find_storage(store, probe, lead), expected)
                        << "probe=" << testing::PrintToString(probe);
                };
                for (auto const &[key, expected] : present) {
                    EXPECT_EQ(find_storage(store, key, lead), expected);

                    // Misses: every single-nibble change, which diverges
                    // inside an extension, at a branch or in a leaf path.
                    for (size_t i = 0; i < key.size(); ++i) {
                        std::vector<uint8_t> probe = key;
                        for (uint8_t nibble = 0; nibble < 16; ++nibble) {
                            probe[i] = nibble;
                            check(probe);
                        }
                    }
                    // Keys that run out part-way down, and one that is
                    // longer than the leaf it reaches.
                    for (size_t len = 0; len < key.size(); ++len) {
                        check(
                            {key.begin(),
                             key.begin() + static_cast<ptrdiff_t>(len)});
                    }
                    check(concat({key, {0x0}}));
                }
            }
        }
    }
}

TEST(OffsetTrieDeathTest, OutOfRangeChildAborts)
{
    BlobBuilder bb;
    uint32_t const leaf = bb.storage_leaf({0xa}, bytes32_t{});
    std::array<uint32_t, 16> ch{};
    ch[3] = leaf;
    ch[7] = 999999; // out-of-range child offset
    uint32_t const br = bb.branch(ch);
    byte_string const blob = bb.finalize(br);
    // The constructor rejects the out-of-range offset before following it.
    EXPECT_DEATH((void)OffsetTrie{blob}, "");
}

// A LEAF_ACCT tag in the last byte of the blob: its storage field alone runs
// past the end, so validation has to reject the node rather than go on to read
// the nonce/balance length byte another 34 bytes out.
TEST(OffsetTrieDeathTest, TruncatedAccountLeafAborts)
{
    BlobBuilder bb;
    bb.buf.push_back(static_cast<unsigned char>(LEAF_ACCT)); // nothing follows
    byte_string const blob = bb.finalize(HEADER_LEN);
    EXPECT_DEATH((void)OffsetTrie{blob}, "");
}

TEST(OffsetTrieDeathTest, TruncatedDigestAbortsBeforeAdvancing)
{
    for (bool const has_preceding_digest : {false, true}) {
        for (size_t truncated_size = 1; truncated_size < DIGEST_NODE_LEN;
             ++truncated_size) {
            SCOPED_TRACE(has_preceding_digest);
            SCOPED_TRACE(truncated_size);
            BlobBuilder builder;
            if (has_preceding_digest) {
                builder.digest(bytes32_t{});
            }
            uint32_t const root = builder.digest(bytes32_t{});
            builder.buf.resize(root + truncated_size);
            byte_string const blob = builder.finalize(root);
            EXPECT_DEATH((void)OffsetTrie{blob}, "DIGEST_NODE_LEN");
        }
    }
}

TEST(OffsetTrie, DigestRootAtEndOfBlob)
{
    BlobBuilder builder;
    bytes32_t hash{};
    hash.bytes[31] = 1;
    uint32_t const root = builder.digest(hash);
    byte_string const blob = builder.finalize(root);
    OffsetTrie trie{blob};
    EXPECT_EQ(trie.state_root(), hash);
}

// The encoder never dedupes identical subtries, so a node reached from two
// parents is malformed. Priming clears a child's bit when a parent claims it,
// leaving the second claim to find it already clear.
TEST(OffsetTrieDeathTest, SharedChildAborts)
{
    BlobBuilder bb;
    uint32_t const leaf = bb.storage_leaf({0xa}, bytes32_t{});
    std::array<uint32_t, 16> ch{};
    ch[3] = leaf;
    ch[7] = leaf; // one leaf claimed by two branch slots
    uint32_t const br = bb.branch(ch);
    byte_string const blob = bb.finalize(br);
    EXPECT_DEATH((void)OffsetTrie{blob}, "");
}

// A node no parent references is unreachable from the root, which priming
// catches as a bit still set once the walk has consumed the whole blob.
TEST(OffsetTrieDeathTest, UnreachableNodeAborts)
{
    BlobBuilder bb;
    uint32_t const leaf = bb.storage_leaf({0xa}, bytes32_t{});
    (void)bb.storage_leaf({0xb}, bytes32_t{}); // nothing references this
    std::array<uint32_t, 16> ch{};
    ch[3] = leaf;
    uint32_t const br = bb.branch(ch);
    byte_string const blob = bb.finalize(br);
    EXPECT_DEATH((void)OffsetTrie{blob}, "");
}

// The count byte can spell 255 nibbles, but encode_path only emits a
// short-string RLP prefix
TEST(OffsetTrieDeathTest, OverlongPathAborts)
{
    BlobBuilder bb;
    // Start from the longest supported path, a whole key, so that bumping the
    // count leaves the node tiling the blob exactly: only the path length is
    // wrong, not the node's extent.
    std::vector<uint8_t> const nibs(MAX_PATH_NIBBLES, 0xa);
    uint32_t const leaf = bb.storage_leaf(nibs, bytes32_t{});
    // LEAF_STORAGE layout: tag, 32-byte value, then the path's count byte.
    bb.buf[leaf + 1 + 32] = MAX_PATH_NIBBLES + 1;
    bb.buf.push_back(0); // the extra packed byte one more nibble implies
    byte_string const blob = bb.finalize(leaf);
    EXPECT_DEATH((void)OffsetTrie{blob}, "");
}

TEST(OffsetTrie, HashSingleStorageLeaf)
{
    bytes32_t v{};
    v.bytes[31] = 0x11;
    // A leaf that is its own root must have a full bytes32_t as a path
    std::vector<uint8_t> const nibs = key_nibbles(make_key(0x12, 0x34));

    BlobBuilder bb;
    uint32_t const leaf = bb.storage_leaf(nibs, v);
    byte_string const blob = bb.finalize(leaf);

    OffsetTrie store{blob};
    EXPECT_EQ(store.state_root(), oracle_hash(oracle_storage_leaf(nibs, v)));
}

// Compare the optimized word scan with the oracle's byte-at-a-time
// zeroless_view, through the complete storage-leaf RLP encoding.
TEST(OffsetTrie, StorageLeadingZerosMatchIndependentEncoding)
{
    std::vector<uint8_t> const path = key_nibbles(make_key(0x12, 0x34));
    mpt::Nibbles const packed_path = nibs_to_path(path);
    auto const check_value = [&](bytes32_t const &value) {
        bytes32_t const expected =
            oracle_hash(oracle_storage_leaf(path, value));
        BlobBuilder builder;
        uint32_t const leaf = builder.storage_leaf(path, value);
        byte_string const blob = builder.finalize(leaf);
        OffsetTrie store{blob};
        EXPECT_EQ(store.state_root(), expected); // constructor priming
        NodeId const fresh =
            store.put_storage(NULL_ID, mpt::NibblesView{packed_path}, value);
        EXPECT_EQ(store.hash(fresh), expected); // uncached mutation path
    };

    check_value(bytes32_t{}); // all four words are zero
    for (unsigned first_byte = 0; first_byte < 32; ++first_byte) {
        SCOPED_TRACE(first_byte);
        // Every possible number of leading zero bits inside the first
        // nonzero byte: division by eight must never discard that byte.
        for (unsigned first_bit = 0; first_bit < 8; ++first_bit) {
            SCOPED_TRACE(first_bit);
            for (bool const patterned_tail : {false, true}) {
                SCOPED_TRACE(patterned_tail);
                bytes32_t value{};
                value.bytes[first_byte] =
                    static_cast<unsigned char>(1u << first_bit);
                if (patterned_tail) {
                    for (unsigned i = first_byte + 1; i < 32; ++i) {
                        value.bytes[i] =
                            static_cast<unsigned char>(i * 37 + 11);
                    }
                }
                check_value(value);
            }
        }
    }
}

TEST(OffsetTrie, HashBranchWithDigest)
{
    bytes32_t v1{};
    v1.bytes[31] = 0x11;
    bytes32_t hdig{};
    for (auto &b : hdig.bytes) {
        b = 0xab;
    }

    BlobBuilder bb;
    uint32_t const leaf = bb.storage_leaf({0xa}, v1);
    uint32_t const dig = bb.digest(hdig);
    std::array<uint32_t, 16> ch{};
    ch[3] = leaf;
    ch[7] = dig;
    uint32_t const br = bb.branch(ch);
    byte_string const blob = bb.finalize(br);

    OffsetTrie store{blob};

    // oracle: 16 child refs + empty value, wrapped as a list, then keccak
    byte_string body;
    for (unsigned i = 0; i < 16; ++i) {
        if (i == 3) {
            body += oracle_ref(oracle_storage_leaf({0xa}, v1));
        }
        else if (i == 7) {
            body += rlp::encode_string2(byte_string_view{hdig.bytes, 32});
        }
        else {
            body += rlp::EMPTY_STRING; // 0x80
        }
    }
    body += rlp::EMPTY_STRING; // empty branch value
    bytes32_t const want = oracle_hash(rlp::encode_list2(body));

    EXPECT_EQ(store.state_root(), want);
}

// Digests the producer emits back to back land at consecutive offsets, so
// encode_rlp copies the whole run into the parent's RLP in one go rather than
// one child_ref at a time. The three hashes differ, so a run copied in the
// wrong order cannot pass.
TEST(OffsetTrie, HashBranchWithAdjacentDigests)
{
    bytes32_t v1{};
    v1.bytes[31] = 0x11;
    std::array<bytes32_t, 3> hdig{};
    for (unsigned k = 0; k < 3; ++k) {
        for (auto &b : hdig[k].bytes) {
            b = static_cast<unsigned char>(0xa0 + k);
        }
    }

    BlobBuilder bb;
    uint32_t const leaf = bb.storage_leaf({0xa}, v1);
    std::array<uint32_t, 16> ch{};
    ch[3] = leaf;
    for (unsigned k = 0; k < 3; ++k) {
        ch[5 + k] = bb.digest(hdig[k]);
    }
    uint32_t const br = bb.branch(ch);
    byte_string const blob = bb.finalize(br);

    OffsetTrie store{blob};

    // oracle: 16 child refs + empty value, wrapped as a list, then keccak
    byte_string body;
    for (unsigned i = 0; i < 16; ++i) {
        if (i == 3) {
            body += oracle_ref(oracle_storage_leaf({0xa}, v1));
        }
        else if (i >= 5 && i <= 7) {
            body +=
                rlp::encode_string2(byte_string_view{hdig[i - 5].bytes, 32});
        }
        else {
            body += rlp::EMPTY_STRING; // 0x80
        }
    }
    body += rlp::EMPTY_STRING; // empty branch value
    bytes32_t const want = oracle_hash(rlp::encode_list2(body));

    EXPECT_EQ(store.state_root(), want);
}

// Exercise both priming and recomputation: state_root() alone would reuse
// the root hash computed by the constructor and miss the non-priming path.
TEST(OffsetTrie, DigestRunBoundariesMatchIndependentEncoding)
{
    // D = digest, L = ordinary storage leaf, . = absent child.
    // The first digest starts at HEADER_LEN, below HASH_RLP_LEN: subtracting
    // the expected preceding offset wraps, but must still copy one digest.
    for (char const *const layout :
         {"D...............", // single digest at the array boundary
          "...............D", // single digest at the other boundary
          "DDD.............", // run reaches child zero
          ".............DDD", // run reaches child fifteen
          "DD.DD...........", // absent child interrupts a run
          "DDLDD...........", // ordinary child interrupts a run
          "DDDDDDDDDDDDDDDD"}) {
        SCOPED_TRACE(layout);
        BlobBuilder builder;
        std::array<uint32_t, 16> children{};
        std::array<byte_string, 16> references;
        bytes32_t value{};
        value.bytes[31] = 0x11;
        for (unsigned i = 0; i < children.size(); ++i) {
            if (layout[i] == 'D') {
                bytes32_t digest{};
                // Distinct bytes detect skipped, reversed or duplicated refs.
                std::memset(digest.bytes, static_cast<int>(i + 1), 32);
                children[i] = builder.digest(digest);
                references[i] = rlp::encode_string2({digest.bytes, 32});
            }
            else if (layout[i] == 'L') {
                children[i] = builder.storage_leaf({0xa}, value);
                references[i] = oracle_ref(oracle_storage_leaf({0xa}, value));
            }
            else {
                references[i] = rlp::EMPTY_STRING;
            }
        }
        uint32_t const root = builder.branch(children);
        byte_string const blob = builder.finalize(root);
        byte_string body;
        for (auto const &reference : references) {
            body += reference;
        }
        body += rlp::EMPTY_STRING;
        bytes32_t const expected = oracle_hash(rlp::encode_list2(body));

        OffsetTrie store{blob};
        EXPECT_EQ(store.state_root(), expected); // priming_pass = true

        std::array<node_id_wire_t, 16> wire_children{};
        for (unsigned i = 0; i < children.size(); ++i) {
            wire_children[i] = children[i];
        }
        NodeId const uncached = store.put_branch(NULL_ID, wire_children);
        EXPECT_EQ(store.hash(uncached), expected); // priming_pass = false
    }
}

// ── mutation: build the trie from scratch via upsert/erase, check state_root
// against the independent RLP oracle ────────────────────────────────────────

TEST(OffsetTrie, UpsertSingleAccount)
{
    byte_string const blob = empty_blob();
    OffsetTrie store{blob};

    bytes32_t const key = make_key(0x12, 0x34);
    Account acct{};
    acct.balance = 5;
    acct.nonce = 7;

    auto const [leaf, path] = upsert_account(store, key_view(key));
    store.put_acct(leaf, mpt::NibblesView{path}, acct, NULL_ID);

    // sole node: a leaf holding the full key
    byte_string const arlp = rlp::encode_account(acct, NULL_ROOT);
    EXPECT_EQ(
        store.state_root(),
        oracle_hash(oracle_account_leaf(key_view(key), arlp)));
}

TEST(OffsetTrie, UpsertTwoAccountsThenErase)
{
    byte_string const blob = empty_blob();
    OffsetTrie store{blob};

    bytes32_t const ka = make_key(0x0a, 0x11); // nibble 0 = 0x0
    bytes32_t const kb = make_key(0xb0, 0x22); // nibble 0 = 0xb (diverge at 0)
    Account aa{};
    aa.balance = 1;
    Account ab{};
    ab.balance = 2;

    auto const insert = [&](bytes32_t const &k, Account const &a) {
        auto const [leaf, path] = upsert_account(store, key_view(k));
        store.put_acct(leaf, mpt::NibblesView{path}, a, NULL_ID);
    };
    insert(ka, aa);
    insert(kb, ab);

    // oracle: a branch with the two accounts as children (each a leaf over the
    // remaining 63 nibbles), no branch value.
    byte_string const arlp = rlp::encode_account(aa, NULL_ROOT);
    byte_string const brlp = rlp::encode_account(ab, NULL_ROOT);
    byte_string body;
    for (unsigned i = 0; i < 16; ++i) {
        if (i == 0x0) {
            body +=
                oracle_ref(oracle_account_leaf(key_view(ka).substr(1), arlp));
        }
        else if (i == 0xb) {
            body +=
                oracle_ref(oracle_account_leaf(key_view(kb).substr(1), brlp));
        }
        else {
            body += rlp::EMPTY_STRING;
        }
    }
    body += rlp::EMPTY_STRING; // empty branch value
    EXPECT_EQ(store.state_root(), oracle_hash(rlp::encode_list2(body)));

    // erase ka -> the branch collapses back to a single leaf over the full kb
    store.erase_node(store.root, key_view(ka));
    EXPECT_EQ(
        store.state_root(),
        oracle_hash(oracle_account_leaf(key_view(kb), brlp)));
}

TEST(OffsetTrie, UpsertAccountWithStorage)
{
    byte_string const blob = empty_blob();
    OffsetTrie store{blob};

    bytes32_t const akey = make_key(0x12, 0x34);
    bytes32_t const skey = make_key(0x56, 0x78);
    bytes32_t sval{};
    sval.bytes[31] = 0x99;
    Account acct{};
    acct.balance = 3;

    auto const [leaf, apath] = upsert_account(store, key_view(akey));
    auto const [storage, spath] = store.upsert_node(NULL_ID, key_view(skey));
    store.put_storage(storage, mpt::NibblesView{spath}, sval);
    bytes32_t const sroot = store.hash(storage);
    // No root is handed over: the leaf must derive `sroot` from `storage`.
    store.put_acct(leaf, mpt::NibblesView{apath}, acct, storage);

    // storage sub-root is a single storage leaf over the full slot key
    bytes32_t const oracle_sroot =
        oracle_hash(oracle_storage_leaf(key_nibbles(skey), sval));
    EXPECT_EQ(sroot, oracle_sroot);

    byte_string const arlp = rlp::encode_account(acct, oracle_sroot);
    EXPECT_EQ(
        store.state_root(),
        oracle_hash(oracle_account_leaf(key_view(akey), arlp)));
}

// Compare lookups with an independent nibble-by-nibble traversal.
TEST(OffsetTrie, FindOriginalMatchesScalarTraversal)
{
    for (unsigned const depth : {1u, 2u, 3u, 4u}) {
        for (unsigned const extension_length : {0u, 1u, 2u}) {
            SCOPED_TRACE(
                ::testing::Message()
                << "depth=" << depth
                << " extension_length=" << extension_length);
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
            // The high padding nibble of an odd path's first byte is not part
            // of the authenticated path. The byte follows the tag, the 32-byte
            // value and the nibble count.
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
            // One mismatch at every position, then an exact match.
            // Branch mismatches cover missing high- and low-nibble children.
            for (unsigned mismatch = 0; mismatch <= 64; ++mismatch) {
                SCOPED_TRACE(mismatch);
                alignas(8) unsigned char query_bytes[32];
                std::memcpy(query_bytes, key_bytes, sizeof(key_bytes));
                if (mismatch < 64) {
                    set_nibble(
                        query_bytes,
                        mismatch,
                        static_cast<unsigned char>(
                            (key.get(mismatch) + 1) % 16));
                }
                NibblesView const query{0, 64, query_bytes};
                auto const expected = reference_find_storage(trie, query);
                auto const actual = trie.find_original(trie.root, query);
                EXPECT_EQ(actual.bytes(), expected.bytes());
                EXPECT_EQ(actual.tag(), mismatch == 64 ? LEAF_STORAGE : EMPTY);
            }
        }
    }
}

TEST(OffsetTrie, UpsertExactMatchAtOddDepth)
{
    byte_string const blob = empty_blob();
    OffsetTrie trie{blob};
    bytes32_t const first_key = make_key(0x12, 0x34);
    bytes32_t const other_key = make_key(0x32, 0x34);
    auto const insert = [&](bytes32_t const &key, Account const &account) {
        auto const [leaf, path] = upsert_account(trie, key_view(key));
        trie.put_acct(leaf, NibblesView{path}, account, NULL_ID);
        return leaf;
    };
    Account first_account{};
    first_account.balance = 5;
    insert(first_key, first_account);
    Account other_account{};
    other_account.balance = 9;
    insert(other_key, other_account);

    // The root branch consumes one nibble, leaving an odd-depth leaf match.
    // Typed views are only handed out by match, so read through it.
    NodeId const original_leaf = match(
        trie.get_current(trie.root),
        Cases{
            [](BranchView const branch) { return branch.child(1); },
            [](auto) { return NULL_ID; }});
    EXPECT_EQ(
        match(
            trie.get_current(original_leaf),
            Cases{
                [](AccountLeafView const leaf) -> unsigned {
                    return leaf.path().nibble_size();
                },
                [](auto) -> unsigned { return 0; }}),
        63);
    auto const [leaf, path] = upsert_account(trie, key_view(first_key));
    EXPECT_EQ(leaf, original_leaf);
    EXPECT_EQ(NibblesView{path}, key_view(first_key).substr(1));
    first_account.balance = 7;
    trie.put_acct(leaf, NibblesView{path}, first_account, NULL_ID);

    // Compare against independent account/branch RLP encodings after overwrite.
    byte_string branch_payload;
    for (unsigned child = 0; child < 16; ++child) {
        if (child == 1 || child == 3) {
            auto const &key = child == 1 ? first_key : other_key;
            auto const &account = child == 1 ? first_account : other_account;
            branch_payload += oracle_ref(oracle_account_leaf(
                key_view(key).substr(1),
                rlp::encode_account(account, NULL_ROOT)));
        }
        else {
            branch_payload += rlp::EMPTY_STRING;
        }
    }
    branch_payload += rlp::EMPTY_STRING;
    EXPECT_EQ(
        trie.state_root(), oracle_hash(rlp::encode_list2(branch_payload)));
}

// During priming, a digest run that includes child slot zero must stop at
// the padded sentinel rather than reading before the children array.
TEST(OffsetTrie, PrimingDigestRunToSlotZeroMatchesIndependentEncoding)
{
    for (unsigned count = 1; count <= 16; ++count) {
        SCOPED_TRACE(count);
        BlobBuilder builder;
        std::array<uint32_t, 16> children{};
        byte_string payload;
        for (unsigned child = 0; child < 16; ++child) {
            if (child < count) {
                bytes32_t hash{};
                std::memset(
                    hash.bytes,
                    static_cast<int>(child + 1),
                    sizeof(hash.bytes));
                children[child] = builder.digest(hash);
                payload += rlp::encode_string2(to_byte_string_view(hash.bytes));
            }
            else {
                payload += rlp::EMPTY_STRING;
            }
        }
        payload += rlp::EMPTY_STRING; // empty branch value
        uint32_t const root = builder.branch(children);
        byte_string const blob = builder.finalize(root);
        OffsetTrie trie{blob};
        EXPECT_EQ(trie.state_root(), oracle_hash(rlp::encode_list2(payload)));
    }
}

TEST(OffsetTrieDeathTest, PrimingRejectsRepeatedDigestWithinBranch)
{
    BlobBuilder builder;
    uint32_t const digest = builder.digest(bytes32_t{});
    std::array<uint32_t, 16> children{};
    children[0] = digest;
    children[15] = digest;
    uint32_t const root = builder.branch(children);
    byte_string const blob = builder.finalize(root);
    // A substring match: a backtrace line longer than its buffer can
    // carry a NUL byte, which ends a regex match before the assertion.
    EXPECT_DEATH(
        (void)OffsetTrie{blob}, testing::HasSubstr("unclaimed_node_marks"));
}

// A batched run must clear both its first explicitly claimed digest and the
// preceding digests consumed by the inner loop, so another parent rejects both.
TEST(OffsetTrieDeathTest, PrimingRejectsDigestAlreadyClaimedByRun)
{
    for (unsigned repeated = 0; repeated < 3; ++repeated) {
        SCOPED_TRACE(repeated);
        BlobBuilder builder;
        std::array<uint32_t, 16> run_children{};
        for (unsigned child = 0; child < 3; ++child) {
            run_children[child] = builder.digest(bytes32_t{});
        }
        uint32_t const branch = builder.branch(run_children);
        std::array<uint32_t, 16> root_children{};
        root_children[0] = branch;
        root_children[1] = run_children[repeated];
        uint32_t const root = builder.branch(root_children);
        byte_string const blob = builder.finalize(root);
        // A substring match: a backtrace line longer than its buffer can
        // carry a NUL byte, which ends a regex match before the assertion.
        EXPECT_DEATH(
            (void)OffsetTrie{blob}, testing::HasSubstr("unclaimed_node_marks"));
    }
}

TEST(OffsetTrieDeathTest, PrimingRejectsOrphanDigestAfterBranchClaims)
{
    for (bool const orphan_first : {false, true}) {
        SCOPED_TRACE(orphan_first);
        BlobBuilder builder;
        if (orphan_first) {
            (void)builder.digest(bytes32_t{});
        }
        std::array<uint32_t, 16> children{};
        children[0] = builder.digest(bytes32_t{});
        children[1] = builder.digest(bytes32_t{});
        if (!orphan_first) {
            (void)builder.digest(bytes32_t{});
        }
        uint32_t const root = builder.branch(children);
        byte_string const blob = builder.finalize(root);
        EXPECT_DEATH((void)OffsetTrie{blob}, "unclaimed_bytes == 0");
    }
}

TEST(OffsetTrie, UpdateBelowBlobExtensionMatchesBlob)
{
    // Root: an extension over nibble 1 to a branch whose children 2 and 3 are
    // storage leaves. Updating a leaf keeps the extension's and the branch's
    // IDs, so hashing reuses their primed RLP with the changed references.
    bytes32_t const ka = make_key(0x12, 0x34);
    bytes32_t const kb = make_key(0x13, 0x56);
    bytes32_t v1{};
    v1.bytes[31] = 0x11;
    bytes32_t v2{};
    v2.bytes[31] = 0x22;
    auto const blob = [&](bytes32_t const &a_value) {
        std::vector<uint8_t> const na = key_nibbles(ka);
        std::vector<uint8_t> const nb = key_nibbles(kb);
        BlobBuilder bb;
        std::array<uint32_t, 16> children{};
        children[2] = bb.storage_leaf({na.begin() + 2, na.end()}, a_value);
        children[3] = bb.storage_leaf({nb.begin() + 2, nb.end()}, v1);
        uint32_t const branch = bb.branch(children);
        return bb.finalize(bb.ext({1}, branch));
    };

    byte_string const before = blob(v1);
    OffsetTrie store{before};
    auto const [leaf, path] = store.upsert_node(store.root, key_view(ka));
    store.put_storage(leaf, mpt::NibblesView{path}, v2);

    byte_string const after = blob(v2);
    EXPECT_EQ(store.state_root(), OffsetTrie{after}.state_root());
}

#if !defined(MONAD_ZKVM_ZISK)
TEST(OffsetTrie, NativeFreshIdsGrowBeyondGuestTableLimit)
{
    byte_string const blob = empty_blob();
    OffsetTrie trie{blob};
    bytes32_t const key{};
    NodeId last;
    for (uint64_t count = 0; count <= (uint64_t{1} << 20); ++count) {
        last = trie.upsert_node(NULL_ID, key_view(key)).first;
    }
    EXPECT_EQ(static_cast<uint64_t>(last), OVERLAY_BASE + (uint64_t{1} << 20));
    EXPECT_EQ(trie.get_current(last).tag(), EMPTY);

    // Materialize, hash and update a node after growth, exercising both tables.
    Nibbles const path{key_view(key)};
    bytes32_t value{};
    value.bytes[31] = 1;
    trie.put_storage(last, NibblesView{path}, value);
    EXPECT_EQ(
        trie.hash(last),
        oracle_hash(oracle_storage_leaf(key_nibbles(key), value)));
    value.bytes[31] = 2;
    trie.put_storage(last, NibblesView{path}, value);
    EXPECT_EQ(
        trie.hash(last),
        oracle_hash(oracle_storage_leaf(key_nibbles(key), value)));
}
#endif

TEST(OffsetTrie, RetainedRlpReferenceSizeTransitionsMatchFreshTrie)
{
    std::array<bytes32_t, 4> values{};
    for (auto &value : values) {
        value.bytes[31] = 1;
    }
    bytes32_t wide{};
    std::memset(wide.bytes, 0xff, sizeof(wide.bytes));
    values[2] = wide;
    auto const make_blob = [&] {
        BlobBuilder builder;
        std::array<node_id_wire_t, 16> children{};
        for (unsigned child = 0; child < values.size(); ++child) {
            children[child] = builder.storage_leaf({0, 0, 0}, values[child]);
        }
        node_id_wire_t const branch = builder.branch(children);
        // Deep leaves can be inline or hash-referenced depending on their
        // value.
        return builder.finalize(
            builder.ext(std::vector<uint8_t>(60, 0), branch));
    };
    byte_string const before = make_blob();
    OffsetTrie trie{before};
    NodeId const blob_branch = match(
        trie.get_original(trie.root),
        Cases{
            [](ExtView ext) { return ext.child(); },
            [](auto) { return NULL_ID; }});
    ASSERT_NE(blob_branch, NULL_ID);
    auto const update = [&](unsigned const child, bytes32_t const &value) {
        bytes32_t key{};
        set_nibble(key.bytes, 60, static_cast<unsigned char>(child));
        auto const [leaf, path] = trie.upsert_node(trie.root, key_view(key));
        trie.put_storage(leaf, NibblesView{path}, value);
        values[child] = value;
    };
    auto const check_root = [&] {
        // The branch retains its original bytes, so its dirty refs are patched.
        EXPECT_EQ(
            trie.get_current(blob_branch).bytes(),
            trie.get_original(blob_branch).bytes());
        byte_string const after = make_blob();
        EXPECT_EQ(trie.state_root(), OffsetTrie{after}.state_root());
    };
    auto const small = [](unsigned char const byte) {
        bytes32_t value{};
        value.bytes[31] = byte;
        return value;
    };
    check_root();

    // Child zero patches successfully before child one's inline->hash mismatch.
    update(0, small(2));
    update(1, wide);
    check_root();
    // Revisit the partially patched window; child one fits its old size again.
    update(0, small(3));
    update(1, small(1));
    check_root();

    // The same partial-success case, with a length change that stays inline.
    update(0, small(4));
    update(1, small(128));
    check_root();
    update(0, small(5));
    update(1, small(2));
    check_root();

    // A formerly hashed reference becomes inline, then hash-sized again.
    update(2, small(1));
    check_root();
    update(0, small(6));
    update(2, wide);
    check_root();
}

TEST(OffsetTrie, EraseBelowBlobExtensionMatchesFreshTrieAfterCollapse)
{
    bytes32_t const removed_key{};
    bytes32_t survivor_key{};
    set_nibble(survivor_key.bytes, 61, 1);
    bytes32_t survivor_value{};
    survivor_value.bytes[31] = 2;
    auto const make_blob = [&](bool const erased) {
        BlobBuilder builder;
        std::array<node_id_wire_t, 16> outer_children{};
        if (erased) {
            outer_children[0] = builder.storage_leaf({1, 0, 0}, survivor_value);
        }
        else {
            std::array<node_id_wire_t, 16> inner_children{};
            bytes32_t removed_value{};
            removed_value.bytes[31] = 1;
            inner_children[0] = builder.storage_leaf({0, 0}, removed_value);
            inner_children[1] = builder.storage_leaf({0, 0}, survivor_value);
            outer_children[0] = builder.branch(inner_children);
        }
        bytes32_t wide{};
        std::memset(wide.bytes, 0xff, sizeof(wide.bytes));
        outer_children[1] = builder.storage_leaf({0, 0, 0}, wide);
        node_id_wire_t const outer = builder.branch(outer_children);
        return builder.finalize(
            builder.ext(std::vector<uint8_t>(60, 0), outer));
    };
    byte_string const before = make_blob(false);
    OffsetTrie trie{before};
    ASSERT_EQ(
        trie.erase_node(trie.root, key_view(removed_key)),
        OffsetTrie::EraseResult::Modified);
    auto const check_root = [&] {
        byte_string const after = make_blob(true);
        EXPECT_EQ(trie.state_root(), OffsetTrie{after}.state_root());
    };
    // The inner branch collapses to a leaf under the same ID. Its enclosing
    // blob branch must fall back when that child's inline reference shrinks.
    check_root();
    for (unsigned const byte : {3u, 128u, 4u}) {
        survivor_value.bytes[31] = static_cast<unsigned char>(byte);
        auto const [leaf, path] =
            trie.upsert_node(trie.root, key_view(survivor_key));
        trie.put_storage(leaf, NibblesView{path}, survivor_value);
        check_root();
    }
}
