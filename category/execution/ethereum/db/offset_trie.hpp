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

// Offset-based, zero-copy witness trie for the zkVM guest.

#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/cases.hpp>
#include <category/core/config.hpp>
#include <category/core/likely.h>
#include <category/core/rlp/encode.hpp>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/rlp/bytes_rlp.hpp>
#include <category/execution/ethereum/core/rlp/int_rlp.hpp>
#include <category/mpt/config.hpp>
#include <category/mpt/nibbles_view.hpp>

#include <ankerl/unordered_dense.h>

#include <array>
#include <bit>
#include <cstdint>
#include <cstring>
#include <optional>
#include <span>
#include <type_traits>
#include <utility>

MONAD_MPT_NAMESPACE_BEGIN

enum Tag : uint8_t
{
    BRANCH = 0,
    EXT = 1,
    LEAF_ACCT = 2,
    LEAF_STORAGE = 3,
    // By using 0xa0 as the digest tag, the digest aligns with its RLP encoding
    DIGEST = 0xa0,
    // NULL_ID addresses the blob's first magic byte, so the magic's leading
    // 'M' doubles as the null node's tag: a null child dereferences to a
    // real view instead of needing a null pre-check at every call site.
    // read_root asserts the magic, which is what guarantees the byte is
    // there.
    EMPTY = 'M',
};

inline constexpr uint32_t HEADER_LEN = 8; // magic(4) root_offset(4)

// Upper bound on a single node's canonical RLP: 16 child refs (<=33 B each)
// + value slot + list header. 700 leaves margin.
inline constexpr size_t MAX_NODE_RLP = 700;

// A thin view over an RLP scratch buffer of fixed capacity.
// Encoding writes the payload into the *tail* of the
// buffer, so `data()` always stays at the buffer start and `size()`
// shrinks as bytes are written. The live RLP region is therefore
// [data() + size(), buf_end):
//   rlp_data() = data() + size(),  rlp_size() = Capacity - size().
template <size_t Capacity>
struct node_rlp_span : private std::span<unsigned char>
{
    // rlp_size() computes the written tail as Capacity - size(),
    // which is only right when the span starts out covering exactly
    // Capacity bytes — so that is the only buffer accepted here.
    explicit node_rlp_span(unsigned char (&buf)[Capacity])
        : std::span<unsigned char>(buf)
    {
    }

    using std::span<unsigned char>::size;
    using std::span<unsigned char>::empty;

    unsigned char const *rlp_data() const
    {
        return std::span<unsigned char>::data() + size();
    }

    // Start of the buffer, before the RLP stored at its end.
    unsigned char *base() const
    {
        return std::span<unsigned char>::data();
    }

    // Prepend n bytes to the encoded tail. Caller must ensure n <= size().
    node_rlp_span
    prepend_unchecked(unsigned char const *const src, size_t const n) const
    {
        std::memcpy(std::span<unsigned char>::data() + size() - n, src, n);
        return node_rlp_span{std::span<unsigned char>::first(size() - n)};
    }

    size_t rlp_size() const
    {
        return Capacity - size();
    }

    unsigned char &back() const
    {
        MONAD_ASSERT(!empty());
        return std::span<unsigned char>::back();
    }

    std::span<unsigned char> last(size_t const n) const
    {
        MONAD_ASSERT(n <= size());
        return std::span<unsigned char>::last(n);
    }

    node_rlp_span shrink(size_t const n) const
    {
        MONAD_ASSERT(n <= size());
        return node_rlp_span{std::span<unsigned char>::first(size() - n)};
    }

private:
    explicit node_rlp_span(std::span<unsigned char> const s)
        : std::span<unsigned char>(s)
    {
    }
};

// Longest path a node may carry.
inline constexpr unsigned MAX_PATH_NIBBLES = 64;

// A node's stable id. 0 = null; `n` in the [HEADER_LEN, blob_len) range is
// a blob offset (unless shadowed by an overlay); n >= OVERLAY_BASE is a
// fresh overlay node.
//
// The id is register-width, independent of the 32-bit child field the wire
// format stores it in (node_id_wire_t below)
enum class NodeId : uint64_t
{
};
inline constexpr NodeId NULL_ID{0};

// Width of a child/root field in the node encoding
using node_id_wire_t = uint32_t;

inline constexpr size_t HASH_RLP_LEN = KECCAK256_SIZE + 1; // 0xa0 ‖ 32 B
using hash_rlp_view = std::span<unsigned char const, HASH_RLP_LEN>;
// A digest node's own size in the blob: DIGEST ‖ 32 B. Numerically the same
// as HASH_RLP_LEN, but a different thing -- a node's extent, not an RLP
// length.
inline constexpr size_t DIGEST_NODE_LEN = KECCAK256_SIZE + 1;
// Widest that run can get: 1 + 8 for the nonce, 1 + 32 for the balance. Both
// are RLP-zeroless, so real accounts sit far below this.
inline constexpr size_t MAX_NONCE_BALANCE_RLP_LEN = 42;

// A path as a node stores it: the 1-byte nibble count then ceil(nlen/2) packed
// nibbles. A key is 64 nibbles, so a whole one is 33 bytes. Used only to size a
// node buffer up front, where an under-estimate would cost a reallocation and
// nothing else.
inline constexpr size_t MAX_STORED_PATH_LEN = 1 + 64 / 2;

// Splits the NodeId space by the wire field's high bit: blob offsets live
// below it, fresh overlay ids at/above it. The OffsetTrie constructor rejects
// blobs larger than this, so a blob offset can never reach the overlay half
// (no collision). Real witnesses are ~MBs, far under 2 GiB.
inline constexpr uint64_t OVERLAY_BASE = uint64_t{1} << 31;

inline bool is_overlay_id(NodeId id)
{
    return static_cast<uint64_t>(id) >= OVERLAY_BASE;
}

struct NodeIdHash
{
    using is_avalanching = void;

    uint64_t operator()(NodeId const id) const noexcept
    {
        return ankerl::unordered_dense::hash<uint64_t>{}(
            static_cast<uint64_t>(id));
    }
};

// Widen a wire child field to an id. The one place the two representations
// meet on the read side (append_node_id is its write-side counterpart).
inline NodeId read_node_id(unsigned char const *const p)
{
    static_assert(std::endian::native == std::endian::little);
    node_id_wire_t v;
    std::memcpy(&v, p, sizeof(v));
    return NodeId{v};
}

inline node_id_wire_t to_node_id_wire_t(NodeId v)
{
    auto const wire = static_cast<node_id_wire_t>(v);
    MONAD_ASSERT(static_cast<uint64_t>(v) == wire);
    return wire;
}

// ── node writers ─────────────────────────────────────────────────────────────
void append_branch(byte_string &out, std::array<NodeId, 16> const &children);
void append_ext(byte_string &out, NibblesView path, NodeId child);
void append_storage(byte_string &out, NibblesView path, bytes32_t const &);
void append_acct(
    byte_string &out, NodeId storage, Account const &, NibblesView path);
// No put_digest counterpart: mutation never creates a Digest, they only
// ever arrive in the pre-state blob from the producer.
void append_digest(byte_string &out, bytes32_t const &hash);

// ── views ────────────────────────────────────────────────────────────────────
// NodeViewBase is the untyped view (a pointer at the node's tag byte).
// Typed views derive from it and add only their tag's getters.
class NodeViewBase
{
    unsigned char const *p_;

public:
    explicit NodeViewBase(unsigned char const *const p)
        : p_(p)
    {
    }

    Tag tag() const
    {
        return Tag(*p_);
    }

    inline unsigned char const *bytes() const
    {
        return p_;
    }

    inline unsigned char const *payload() const
    {
        return p_ + 1;
    }

    // One past the last byte of this node, from its tag's fixed layout.
    // Aborts if the tag is invalid or the pointer reaches beyond the end of the
    // region.
    unsigned char const *
    checked_end(unsigned char const *const region_end) const;
};

// Nibble count
inline unsigned path_length(unsigned char const *const p)
{
    return p[0];
}

// Packed size of the path in bytes — half the nibble count, rounded up.
inline unsigned path_byte_length(unsigned n)
{
    return (n + 1) / 2;
}

// Paths are stored right-aligned: an odd-length path starts in the low half
// of its first byte, and the high half is padding that no reader looks at.
// A leaf path therefore lies on the same byte grid as the key it ends, and
// its bytes after the first are the tail of its compact encoding.
inline NibblesView path_view(unsigned char const *const p)
{
    unsigned const nibble_count = path_length(p);
    unsigned const padding = nibble_count & 1;
    return NibblesView{padding, nibble_count + padding, p + 1};
}

template <typename C>
inline C path_view_end(C const p, unsigned nlen)
{
    return p + 1 + path_byte_length(nlen);
}

inline unsigned char const *path_view_end(unsigned char const *const p)
{
    return path_view_end(p, path_length(p));
}

// LEAF_ACCT and EXT keep their child id at a fixed position right after the
// tag, so storage()/child() is a constant-offset read instead of a walk
// over a path or account RLP. The rest of the node follows that field.
template <typename C>
inline C child_end(C const p)
{
    return p + sizeof(node_id_wire_t);
}

template <typename C>
inline C code_hash_end(C const p)
{
    return p + HASH_RLP_LEN;
}

template <typename C>
inline C rlp_end(C const p, unsigned nlen)
{
    return p + 1 + nlen;
}

inline unsigned char const *rlp_end(unsigned char const *const p)
{
    return rlp_end(p, p[0]);
}

inline unsigned char const *
NodeViewBase::checked_end(unsigned char const *const region_end) const
{
    MONAD_DEBUG_ASSERT(bytes() < region_end);

    size_t const avail = static_cast<size_t>(region_end - bytes());

    auto const fits = [avail](size_t const off) {
        MONAD_ASSERT(off <= avail);
        return off;
    };

    auto const at = [this, avail](size_t const off) -> unsigned {
        MONAD_ASSERT(off < avail);
        return bytes()[off];
    };

    auto const path_view_end_checked = [&](size_t const off) {
        unsigned const nlen = at(off);
        MONAD_ASSERT(nlen <= MAX_PATH_NIBBLES);
        return fits(path_view_end(off, nlen));
    };

    auto const rlp_end_checked = [&](size_t const off) {
        unsigned const rlp_len = at(off);
        return fits(rlp_end(off, rlp_len));
    };

    constexpr size_t PAYLOAD_OFF = 1;

    size_t end_off{0};

    switch (tag()) {
    case BRANCH: // tag + 16 child offsets
        end_off = fits(PAYLOAD_OFF + 16 * sizeof(node_id_wire_t));
        break;
    case EXT: // child offset + path
        end_off = path_view_end_checked(child_end(PAYLOAD_OFF));
        break;
    case LEAF_ACCT: // storage offset + code hash + nonce & balance length +
                    // nonce & balance + path
        end_off = path_view_end_checked(
            rlp_end_checked(code_hash_end(child_end(PAYLOAD_OFF))));
        break;
    case LEAF_STORAGE: // 32-byte value + path
        end_off = path_view_end_checked(PAYLOAD_OFF + 32);
        break;
    case DIGEST: // 32-byte hash
        end_off = fits(PAYLOAD_OFF + 32);
        break;
    default:
        MONAD_ABORT("offset trie: invalid node tag");
    }
    return bytes() + end_off;
}

class NullView : public NodeViewBase
{
public:
    explicit NullView(NodeViewBase b)
        : NodeViewBase(b)
    {
    }
};

class BranchView : public NodeViewBase
{
public:
    explicit BranchView(NodeViewBase b)
        : NodeViewBase(b)
    {
    }

    NodeId child(unsigned const i) const // NULL_ID if empty
    {
        return read_node_id(payload() + sizeof(node_id_wire_t) * i);
    }

    std::array<node_id_wire_t, 16> children() const
    {
        static_assert(std::endian::native == std::endian::little);
        std::array<node_id_wire_t, 16> ids;
        std::memcpy(ids.data(), payload(), sizeof(ids));
        return ids;
    }
};

class ExtView : public NodeViewBase
{
public:
    explicit ExtView(NodeViewBase b)
        : NodeViewBase(b)
    {
    }

    NibblesView path() const
    {
        return path_view(child_end(payload()));
    }

    NodeId child() const
    {
        return read_node_id(payload());
    }
};

// An account leaf stores the account's fields in the following order:
// - storage node id
// - code hash RLP
// - nonce ‖ balance RLP
// - nibble path length
// - nibble path
class AccountLeafView : public NodeViewBase
{
public:
    explicit AccountLeafView(NodeViewBase b)
        : NodeViewBase(b)
    {
    }

    // NULL_ID if no storage subtree materialized.
    NodeId storage() const
    {
        return read_node_id(payload());
    }

    // code_hash as an RLP string
    hash_rlp_view code_hash_rlp() const
    {
        return hash_rlp_view{child_end(payload()), HASH_RLP_LEN};
    }

    // nonce ‖ balance as RLP strings
    byte_string_view nonce_balance_rlp() const
    {
        unsigned char const *const len_p = child_end(payload()) + HASH_RLP_LEN;
        size_t const len = len_p[0];
        MONAD_ASSERT(len >= 2 && len <= MAX_NONCE_BALANCE_RLP_LEN);
        return byte_string_view{len_p + 1, len};
    }

    NibblesView path() const
    {
        return path_view(rlp_end(code_hash_end(child_end(payload()))));
    }

#if defined(MONAD_ZKVM_ZISK)
    // Decode directly from the leaf to avoid temporary Results and copies.
    // Require the 0xa0 code-hash prefix and canonical RLP integers.
    Account account() const
    {
        unsigned char const *const code_hash = code_hash_rlp().data();
        MONAD_ASSERT(code_hash[0] == 0x80 + sizeof(bytes32_t));
        byte_string_view nonce_balance = nonce_balance_rlp();
        uint64_t const nonce = unsigned_field<uint64_t>(nonce_balance);
        uint256_t const balance = unsigned_field<uint256_t>(nonce_balance);
        MONAD_ASSERT(nonce_balance.empty());
        Account acct{.balance = balance, .code_hash = {}, .nonce = nonce};
        std::memcpy(acct.code_hash.bytes, code_hash + 1, sizeof(bytes32_t));
        return acct;
    }

private:
    // Decode a canonical RLP integer and advance enc past it.
    // Word loads may start up to seven bytes before the integer's payload.
    // Those bytes remain inside the leaf, whose code hash precedes both fields.
    template <class T>
    [[gnu::always_inline]] static T unsigned_field(byte_string_view &enc)
    {
        static_assert(sizeof(T) == 8 || sizeof(T) == 32);
        MONAD_ASSERT(!enc.empty());
        unsigned const head = enc[0];
        if (head < 0x80) {
            MONAD_ASSERT(head != 0);
            enc.remove_prefix(1);
            return T{head};
        }
        size_t const n = head - 0x80;
        MONAD_ASSERT(n <= sizeof(T) && n < enc.size());
        unsigned char const *const p = enc.data() + 1;
        enc.remove_prefix(1 + n);
        if (n == 0) {
            return T{0};
        }
        MONAD_ASSERT(p[0] != 0 && (n != 1 || p[0] >= 0x80));
        // Read 64-bit words from the end; mask bytes preceding the payload.
        auto const word = [p, n](size_t const k) {
            size_t const left = n - 8 * k;
            uint64_t const w = load_be_unsafe<uint64_t>(p + left - 8);
            return left >= 8 ? w : w & ((uint64_t{1} << (8 * left)) - 1);
        };
        if constexpr (sizeof(T) == 8) {
            return word(0);
        }
        else {
            T value{word(0)};
            // Read additional words only when the encoded value needs them.
            if (n > 8) {
                value[1] = word(1);
                if (n > 16) {
                    value[2] = word(2);
                    if (n > 24) {
                        value[3] = word(3);
                    }
                }
            }
            return value;
        }
    }

public:
#else
    // lazily RLP-decode the account (fields for read_account)
    Account account() const
    {
        Account acct;
        // Decoded through the accessors, so the stored length is bounded here
        // as well and not only on the extent walk.
        auto const code_hash_bytes = code_hash_rlp();
        byte_string_view code_hash{
            code_hash_bytes.data(), code_hash_bytes.size()};
        auto const hash = rlp::decode_bytes32(code_hash);
        MONAD_ASSERT(hash.has_value());
        acct.code_hash = hash.value();
        byte_string_view nonce_balance = nonce_balance_rlp();
        auto const nonce = rlp::decode_unsigned<uint64_t>(nonce_balance);
        MONAD_ASSERT(nonce.has_value());
        acct.nonce = nonce.value();
        auto const balance = rlp::decode_unsigned<uint256_t>(nonce_balance);
        MONAD_ASSERT(balance.has_value());
        acct.balance = balance.value();
        MONAD_ASSERT(nonce_balance.empty());
        return acct;
    }
#endif
};

class StorageLeafView : public NodeViewBase
{
public:
    explicit StorageLeafView(NodeViewBase b)
        : NodeViewBase(b)
    {
    }

    NibblesView path() const
    {
        return path_view(payload() + 32);
    }

    bytes32_t value() const
    {
        bytes32_t v;
        std::memcpy(v.bytes, payload(), 32);
        return v;
    }
};

class DigestView : public NodeViewBase
{
public:
    explicit DigestView(NodeViewBase b)
        : NodeViewBase(b)
    {
    }

    bytes32_t hash() const
    {
        bytes32_t h;
        std::memcpy(h.bytes, payload(), 32);
        return h;
    }

    // Since the DIGEST byte is 0x80 + KECCAK256_SIZE, a digest node is also a
    // valid RLP encoded string
    hash_rlp_view hash_rlp() const
    {
        return hash_rlp_view{bytes(), HASH_RLP_LEN};
    }
};

template <class... Fs>
[[gnu::always_inline]] inline decltype(auto) match(NodeViewBase n, Fs &&...fs)
{
    Cases const v{std::forward<Fs>(fs)...};
    switch (n.tag()) {
    case BRANCH:
        return v(BranchView{n});
    case EXT:
        return v(ExtView{n});
    case LEAF_ACCT:
        return v(AccountLeafView{n});
    case LEAF_STORAGE:
        return v(StorageLeafView{n});
    case DIGEST:
        return v(DigestView{n});
    case EMPTY:
        return v(NullView{n});
    default:
        MONAD_ABORT("bad node tag");
    }
}

// ── OffsetTrie — immutable blob + stable-id overlay ──────────────────────────
class OffsetTrie
{
    byte_string_view blob_;
    // blob_.size() - HEADER_LEN, so the two-sided bound get_original tests is
    // ONE unsigned compare against a value already formed. read_root has
    // asserted blob_.size() >= HEADER_LEN before any lookup can run.
    uint64_t blob_span_;
#if defined(MONAD_ZKVM_ZISK)
    // Direct slots point to separately allocated byte_strings, or null.
    // The objects stay put; replacing their contents may move their buffers.
    // Blob nodes: index by id / 4.
    byte_string **modified_blob_nodes_{nullptr};
    // New nodes: index by id - OVERLAY_BASE.
    byte_string **new_nodes_{nullptr};
#else
    ankerl::unordered_dense::map<NodeId, byte_string, NodeIdHash> overlay_{};
#endif

    // A cached hash, and whether it is still the node's. The entry stays where
    // it is with its flag down, and the next hash of that id overwrites it in
    // place.
    struct NodeCacheEntry
    {
        bytes32_t hash;
        // A word and not a bool. The flag is read on every hash lookup and
        // written on every insert, and ZisK charges a 1-byte read 41 cells and
        // a 1-byte write 66, against 16 and 18 for an aligned word. The width
        // is free: the padding below fixes the pair at 64 bytes either way.
#if defined(MONAD_ZKVM_ZISK)
        // Zero means current. Fresh bump-allocated ZisK memory reads as zero,
        // so priming needs no flag store. Invalidation sets this to one.
        uint64_t hash_stale;
#else
        uint64_t hash_valid;
#endif
#if defined(MONAD_ZKVM_ZISK)
        // Retained RLP; cleared when the node cannot be patched in place. Dirty
        // bits never clear: each patch revisits those children (branch bit k,
        // extension bit 0).
        unsigned char *priming_rlp;
        uint64_t priming_rlp_len;
        uint64_t dirty_children;
#else
        // Pad std::pair<NodeId, NodeCacheEntry> to 64 bytes so unordered_dense
        // can convert between entry indices and addresses using shifts instead
        // of multiplication or division by 48. Trades extra memory for cheaper
        // indexing.
        [[maybe_unused]] uint64_t pad_[2];
#endif
    };

#if !defined(MONAD_ZKVM_ZISK)
    // Asserted, because losing it is silent: the index arithmetic goes back to
    // a reciprocal multiply and nothing else changes -- just a slower guest.
    static_assert(sizeof(std::pair<NodeId, NodeCacheEntry>) == 64);
#endif

#if defined(MONAD_ZKVM_ZISK)
    // Direct slots: blob offset / 4, or fresh id - OVERLAY_BASE.
    // Blob nodes occupy at least six bytes, so their slots cannot collide.
    // Slots point to stable entries; untouched ZisK bump memory reads as zero.
    // Blob ids must first be bounded by get_original/get_current.
    static constexpr uint64_t FRESH_HASH_SLOTS = uint64_t{1} << 20;
    // Blob nodes: slot id / 4 holds an entry pointer, or null if absent.
    NodeCacheEntry **blob_node_cache_{nullptr};
    // New nodes: slot id - OVERLAY_BASE holds an entry pointer, or null.
    NodeCacheEntry **new_node_cache_{nullptr};
    // Next unused entry in the current allocation chunk.
    NodeCacheEntry *next_cache_entry_{nullptr};
    // One past the last entry in that chunk; reaching it triggers a refill.
    NodeCacheEntry *cache_entries_end_{nullptr};

    void refill_hash_pool(size_t entries);

    // Keep the 16 children 8-byte aligned, with a zero sentinel before
    // them to stop digest runs during claims. Two padding slots preserve
    // alignment; the second is the sentinel read by the loop.
    static constexpr size_t BRANCH_CHILD_COUNT = 16;
    static constexpr size_t PRIMED_CHILDREN_OFFSET = 2;
    alignas(8) node_id_wire_t
        primed_slots_[PRIMED_CHILDREN_OFFSET + BRANCH_CHILD_COUNT]{};

    // What the priming encode of a branch needs to claim its children, handed
    // over from the constructor's walk, which holds all of it in registers:
    // members are read again after every mark the encode clears, as a byte
    // store may alias them, and a count kept in a member is a load and a
    // store per branch. `unclaimed` is the walk's own count, in its unit:
    // DIGEST_NODE_LEN a claim. The other encodes take the empty ClaimNone.
    struct ClaimPass
    {
        unsigned char const *blob;
        unsigned char *marks;
        size_t blob_size;
        size_t *unclaimed;
    };

    struct ClaimNone
    {
    };

    // Keep hashed nodes' RLP at the end of stable windows. An 8-byte stride
    // multiple gives source and destination the same alignment modulo eight
    // when copied into an aligned buffer, keeping DMA copies cheap.
    static constexpr size_t RLP_WINDOW_STRIDE = 704;
    static_assert(
        RLP_WINDOW_STRIDE >= MAX_NODE_RLP && RLP_WINDOW_STRIDE % 8 == 0);
    unsigned char *rlp_window_{nullptr};
    unsigned char *rlp_windows_end_{nullptr};

    void refill_rlp_windows();

    // Mark a child ref for recomputation; bit 0 denotes an extension's child.
    static void mark_dirty(NodeCacheEntry *const cached, unsigned const bit)
    {
        if (cached != nullptr) {
            cached->dirty_children |= uint64_t{1} << bit;
        }
    }

    NodeCacheEntry *new_hash_entry()
    {
        if (MONAD_UNLIKELY(next_cache_entry_ == cache_entries_end_)) {
            refill_hash_pool(1024);
        }
        return next_cache_entry_++;
    }

    NodeCacheEntry *&hash_slot(NodeId const id) const
    {
        uint64_t const v = static_cast<uint64_t>(id);
        if (MONAD_LIKELY(v < OVERLAY_BASE)) {
            return blob_node_cache_[v >> 2];
        }
        MONAD_ASSERT(v - OVERLAY_BASE < FRESH_HASH_SLOTS);
        return new_node_cache_[v - OVERLAY_BASE];
    }
#else
    ankerl::unordered_dense::map<NodeId, NodeCacheEntry, NodeIdHash> hashes_{};
#endif

    // The cached hash of `id`, or nullptr: absent and present-but-invalid are
    // the same answer. On the host, an insertion may invalidate the pointer.
    [[nodiscard]] bytes32_t const *cached_hash(NodeId const id) const
    {
#if defined(MONAD_ZKVM_ZISK)
        NodeCacheEntry const *const cached = hash_slot(id);
        return (cached != nullptr && cached->hash_stale == 0) ? &cached->hash
                                                              : nullptr;
#else
        auto const it = hashes_.find(id);
        return (it != hashes_.end() && it->second.hash_valid) ? &it->second.hash
                                                              : nullptr;
#endif
    }

    // Invalidate without erasing; the entry, or nullptr.
    NodeCacheEntry *drop_hash(NodeId const id)
    {
#if defined(MONAD_ZKVM_ZISK)
        NodeCacheEntry *const cached = hash_slot(id);
        if (cached != nullptr) {
            cached->hash_stale = 1;
        }
        return cached;
#else
        if (auto const it = hashes_.find(id); it != hashes_.end()) {
            it->second.hash_valid = false;
            return &it->second;
        }
        return nullptr;
#endif
    }

    // Cache `h` as the hash of `id`.
    void store_hash(NodeId const id, bytes32_t const &h)
    {
#if defined(MONAD_ZKVM_ZISK)
        NodeCacheEntry *&slot = hash_slot(id);
        if (slot == nullptr) {
            slot = new_hash_entry();
        }
        slot->hash = h;
        slot->hash_stale = 0;
#else
        hashes_.insert_or_assign(id, NodeCacheEntry{h, true});
#endif
    }

    NodeId next_id_{OVERLAY_BASE}; // fresh-id counter (>= OVERLAY_BASE)
public:
    // Wrap the read-only node blob, structurally validate it, and prime the
    // hash cache (see prime()). Aborts if the blob is malformed.
    explicit OffsetTrie(byte_string_view blob);

#ifdef MONAD_ZKVM_ZISK
    // Used to estimate capacity for per-account caches.
    [[nodiscard]] size_t blob_size() const noexcept
    {
        return blob_.size();
    }
#endif

    // Account-trie root, NULL_ID while the trie is empty. upsert_node and
    // erase_node keep a materialised root's id stable, so a caller only
    // reassigns it across the empty/non-empty transitions — exactly as
    // PartialTrieDb::commit already threads a storage sub-root.
    NodeId root;

    NodeViewBase empty() const
    {
        // The blob is a node region, not text: NodeViewBase reads the tag
        // at this byte and takes every extent from the node layout, so
        // there is nothing to NUL-terminate.
        // NOLINTNEXTLINE(bugprone-suspicious-stringview-data-usage)
        return NodeViewBase{blob_.data()};
    }

    NodeViewBase get_original(NodeId const id) const
    {
        // NULL_ID resolves to the blob's first magic byte, i.e. the EMPTY
        // tag
        //
        // `id - HEADER_LEN < blob_.size() - HEADER_LEN` is the SAME predicate
        // as `id >= HEADER_LEN && id < blob_.size()`: an id below HEADER_LEN
        // wraps to at least 2^64 - HEADER_LEN, which exceeds any blob
        // (read_root asserts blob_.size() <= OVERLAY_BASE), and an overlay id
        // is rejected by the same bound it is rejected by today. Two priced
        // `ltu` at 60 cells become one, and the low bound stops needing its own
        // constant.
        MONAD_ASSERT(
            id == NULL_ID ||
            static_cast<uint64_t>(id) - HEADER_LEN < blob_span_);
        return NodeViewBase{blob_.data() + static_cast<uint64_t>(id)};
    }

    // Only for child IDs read from the validated original blob, or NULL_ID.
    // The constructor checked their offsets; NULL_ID points to the EMPTY tag.
    NodeViewBase original_child(NodeId const id) const
    {
        return NodeViewBase{blob_.data() + static_cast<uint64_t>(id)};
    }

    // Current bytes for `id` — overlay entry if present, else the blob.
    // put_node shadows a rewritten blob node under its own blob id, so the
    // overlay has to be consulted for every id, not just fresh ones. A
    // fresh id with no entry yet is a node upsert allocated but no put_*
    // has materialised: it reads as empty.
    NodeViewBase get_current(NodeId const id) const
    {
#if defined(MONAD_ZKVM_ZISK)
        uint64_t const v = static_cast<uint64_t>(id);
        if (MONAD_LIKELY(v < OVERLAY_BASE)) {
            // Validate the blob id before indexing its slot.
            NodeViewBase const original = get_original(id);
            byte_string const *const n = modified_blob_nodes_[v >> 2];
            return n != nullptr ? NodeViewBase{n->data()} : original;
        }
        MONAD_ASSERT(v - OVERLAY_BASE < FRESH_HASH_SLOTS);
        byte_string const *const n = new_nodes_[v - OVERLAY_BASE];
        return n != nullptr ? NodeViewBase{n->data()} : empty();
#else
        auto const it = overlay_.find(id);
        if (it != overlay_.end()) {
            return NodeViewBase{it->second.data()};
        }
        return is_overlay_id(id) ? empty() : get_original(id);
#endif
    }

    // Walk the (pre-state) trie rooted at `id` following `key`; return the
    // leaf view if the key is present, else `NullView`. Aborts on a Digest
    // (incomplete witness). Traverses through the view accessors via match.
    NodeViewBase find_original(NodeId id, NibblesView key) const;

    // As find_original, but a Digest on the path yields nullopt instead of
    // aborting: the witness cannot say whether the key is present. For
    // callers that have another verified source to fall back on.
    std::optional<NodeViewBase>
    try_find_original(NodeId id, NibblesView key) const;

    NodeId put_branch(NodeId, std::array<node_id_wire_t, 16> const &);
    NodeId put_ext(NodeId, NibblesView, NodeId);
    NodeId put_storage(NodeId, NibblesView, bytes32_t const &);
    NodeId put_acct(NodeId, NibblesView, Account const &, NodeId);
#if defined(MONAD_ZKVM_ZISK)
    // Caller must verify unchanged nonce, balance and code hash. Retain an
    // original leaf with the same storage edge and patchable RLP; mark its
    // storage root dirty. Return false without changes if it cannot be kept.
    bool keep_account_leaf(NodeId leaf, NodeId storage);
    // For an account the block changed through its nonce or balance: writes
    // `leaf`, a primed account leaf the block has not rewritten whose code
    // hash is `acct`'s and whose storage edge is `storage`, as a copy of its
    // own bytes with `acct`'s nonce ‖ balance run, and writes the run over
    // the one in its priming RLP. False, touching nothing, for any other
    // leaf, or a run whose length changed, which put_acct then writes.
    bool
    rewrite_account_fields(NodeId leaf, Account const &acct, NodeId storage);
    // For a slot the block changed: writes `leaf`, a storage leaf of the blob
    // the block has not rewritten, as a copy of its own bytes with `value`,
    // and writes the value over the one in its priming RLP when the field's
    // length holds. False, touching nothing, for any other node, which
    // put_storage then writes.
    bool rewrite_storage_value(NodeId leaf, bytes32_t const &value);
#endif
    // Copies account data verbatim but appends a new path
    NodeId clone_acct(NodeId id, AccountLeafView acc, NibblesView new_path);
    std::pair<NodeId, NibblesView>
    upsert_node(NodeId const id, NibblesView const key);

    // What the node at the erased key's ancestor has to do about it. There is
    // no shape dimension here on purpose: an id outlives a re-encode, so a
    // parent never learns (or needs to learn) whether a surviving child stayed
    // an extension or collapsed into a leaf — that stability is what keeps the
    // rewrite from bubbling up.
    enum class EraseResult
    {
        Erased,
        Unmodified,
        Modified
    };
    EraseResult erase_node(NodeId, NibblesView);

    // keccak of the (current) trie rooted at `id`; NULL_ID -> NULL_ROOT.
    // Serves the account root and the storage sub-root an account leaf spans.
    // Consults hashes_; recomputes + caches a missing id.
    //
    // `id` must be a trie root. Unlike the priming pass this caches whatever
    // it is given, and child_ref consults hashes_ before deciding whether to
    // inline, so a cached id whose canonical RLP is under 32 B would be
    // hash-referenced by its parent where the trie inlines it. Roots are
    // exempt because they are never inlined — and both call sites hand over a
    // node that spells a whole 64-nibble key, or a branch, so is over 32 B
    // anyway.
    bytes32_t hash(NodeId id);
    bytes32_t state_root();

    using node_rlp_span = mpt::node_rlp_span<MAX_NODE_RLP>;

private:
    template <bool priming_pass>
    node_rlp_span child_ref_compute(
        NodeId const id, NodeViewBase const node, node_rlp_span dest);

    // The current canonical RLP of `id`, whose current bytes are `node`, at
    // the end of `buf`. On ZisK a primed node the block has not rewritten is
    // its priming RLP with its dirty children's refs recomputed.
    node_rlp_span encode_current(
        NodeId id, NodeViewBase node, unsigned char (&buf)[MAX_NODE_RLP]);
#if defined(MONAD_ZKVM_ZISK)
    size_t patch_rlp(NodeCacheEntry const &cached, NodeViewBase node);
    bool patch_ref(NodeId child, unsigned char *ref, size_t ref_len);
#endif

    template <bool priming_pass>
    inline node_rlp_span child_ref(NodeId const id, node_rlp_span dest)
    {
        if (id == NULL_ID) {
            dest.back() = 0x80; // RLP empty string
            return dest.shrink(1);
        }
        // Pre-state (priming) reads bound-check and resolve against the blob;
        // current reads consult the overlay first.
        NodeViewBase const node = [&]() -> NodeViewBase {
            if constexpr (priming_pass) {
                return get_original(id);
            }
            else {
                return get_current(id);
            }
        }();
        return match(
            node,
            Cases{
                [](NullView) -> node_rlp_span {
                    MONAD_ABORT("malformed trie: node not found");
                },
                [&](DigestView d) {
                    static_assert(DIGEST == 0x80 + KECCAK256_SIZE);
                    return encode_rlp(d.hash_rlp(), dest);
                },
                [&](auto) {
                    if (auto const *const hit = cached_hash(id)) {
                        return encode_rlp(*hit, dest);
                    }
                    return child_ref_compute<priming_pass>(id, node, dest);
                }});
    }

    node_rlp_span encode_rlp(bytes32_t const &hash32, node_rlp_span dest)
    {
        static_assert(HASH_RLP_LEN == KECCAK256_SIZE + 1);
        auto const hash_span = dest.last(HASH_RLP_LEN);
        hash_span[0] = 0xa0;
        std::memcpy(hash_span.data() + 1, hash32.bytes, KECCAK256_SIZE);
        return dest.shrink(HASH_RLP_LEN);
    }

    node_rlp_span encode_rlp(hash_rlp_view const hash, node_rlp_span dest)
    {
        std::memcpy(dest.last(hash.size()).data(), hash.data(), hash.size());
        return dest.shrink(hash.size());
    }

    // The node's full canonical Ethereum RLP. Reads `node`'s fields and
    // resolves its children through child_ref.
    // `children`, when given, is an aligned copy of a branch's sixteen
    // children the caller already holds; otherwise the branch copies its own.
    // `claims`: the priming encode of a branch the constructor has not
    // validated claims its children itself, as it first reads them (ZisK).
    // Its `children` are the constructor's copy, whose slot below the first
    // is zero, and `claim` what it claims them with.
#if defined(MONAD_ZKVM_ZISK)
    template <bool priming_pass = false, bool claims = false>
    node_rlp_span encode_rlp(
        NodeViewBase node, node_rlp_span dest,
        node_id_wire_t const *children = nullptr,
        std::conditional_t<claims, ClaimPass, ClaimNone> claim = {});
#else
    template <bool priming_pass = false, bool claims = false>
    node_rlp_span encode_rlp(
        NodeViewBase node, node_rlp_span dest,
        node_id_wire_t const *children = nullptr);
#endif

    NodeId fresh_id();

    // Commit `node` bytes to the overlay under `id`, returning `id`. If
    // `id == NULL_ID` a fresh overlay id is allocated; otherwise the node's
    // bytes are replaced (shadowing the blob) and its stale hash dropped.
    // This is the single allocation/rewrite point behind every put_*.
    NodeId put_node(NodeId id, byte_string node);

    // Fold `prefix` onto `child`'s path when `child` is a leaf/ext, committing
    // the merged node under `parent`'s id so nothing above is repointed. The
    // trie's collapse/merge primitive. A branch `child` is left alone — a path
    // can't fold into one — and neither caller needs it to be: the extension
    // caller's node already spells `prefix`, and the branch-collapse caller
    // wraps a branch child in a one-nibble extension itself.
    void fold_ext_node_path_maybe(
        NodeId const parent, NibblesView const prefix,
        NodeViewBase const child);

    // Initial root id from the blob header (root_offset, or an overlay-id
    // sentinel for an empty trie); also validates the header.
    static NodeId read_root(byte_string_view blob);
};

MONAD_MPT_NAMESPACE_END
