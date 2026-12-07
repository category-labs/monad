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

#include <category/core/config.hpp>
#include <category/crypto/sha256.hpp>
#include <category/crypto/slh_dsa.hpp>

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <span>

// Algorithm, line, section and table numbers refer to FIPS 205 as published
// in August 2024, which numbers its algorithms and their lines differently
// from the 2023 draft.
//
// Every tweakable hash call (F, H and T_l, §11.2.1) computes
//
//   Trunc_n(SHA-256(PK.seed || toByte(0, 64 - n) || ADRSc || M))
//
// The first block is the same for every call under one public key, so it is
// compressed once and every call resumes from that chaining value. With
// n = 16, F (|M| = n) and H (|M| = 2n) then take exactly one compression,
// and nearly all of verification is such calls: the FORS trees and the WOTS+
// chains are independent of one another, so the verifier issues them in
// batches to sha256::Backend::compress_lanes, which a multi-buffer backend can
// process in parallel. What remains serial is H_msg, the T_l compressions of
// FORS roots and WOTS+ public keys, and the XMSS authentication paths.

MONAD_ANONYMOUS_NAMESPACE_BEGIN

using sha256::Backend;
using sha256::Block;
using sha256::BLOCK_SIZE;
using sha256::State;

static_assert(std::endian::native == std::endian::little);

// Table 2, SLH-DSA-SHA2-128s
constexpr size_t N = 16;
constexpr unsigned H = 63;
constexpr unsigned D = 7;
constexpr unsigned HP = 9; // h'
constexpr unsigned A = 12;
constexpr unsigned K = 14;
constexpr unsigned LG_W = 4;
constexpr size_t M = 30;

// §5, equations 5.1 to 5.4
constexpr uint32_t W = 1u << LG_W;
constexpr unsigned LEN1 = 8 * N / LG_W;
constexpr unsigned LEN2 = 3;
constexpr unsigned LEN = LEN1 + LEN2;
static_assert(
    LEN1 * (W - 1) < (1u << (LEN2 * LG_W)) &&
    LEN1 * (W - 1) >= (1u << ((LEN2 - 1) * LG_W)));

constexpr size_t FORS_SIG_SIZE = K * (A + 1) * N;
constexpr size_t XMSS_SIG_SIZE = (LEN + HP) * N;
static_assert(H == D * HP);
static_assert(
    N + FORS_SIG_SIZE + D * XMSS_SIG_SIZE == slh_dsa::SHA2_128S_SIGNATURE_SIZE);
static_assert(2 * N == slh_dsa::SHA2_128S_PUBLIC_KEY_SIZE);

// Algorithm 20 lines 9 to 11: how the message digest is split
constexpr size_t MD_SIZE = (K * A + 7) / 8;
constexpr size_t TREE_IDX_SIZE = (H - HP + 7) / 8;
constexpr size_t LEAF_IDX_SIZE = (HP + 7) / 8;
static_assert(MD_SIZE + TREE_IDX_SIZE + LEAF_IDX_SIZE == M);
// to_int returns at most 64 bits, and the tree and leaf masks shift 64-bit
// and 32-bit ones
static_assert(TREE_IDX_SIZE <= 8 && H - HP < 64 && HP < 32);
static_assert(M <= sha256::DIGEST_SIZE); // one MGF1 block suffices

// Algorithm 8 lines 6 and 7: the checksum is shifted to end on a byte boundary
constexpr unsigned CSUM_SHIFT = (8 - ((LEN2 * LG_W) % 8)) % 8;
constexpr size_t CSUM_SIZE = (LEN2 * LG_W + 7) / 8;

// Most lanes the verifier hands to the backend in one call. FORS runs K
// lanes; WOTS+ keeps this many of its LEN chains in flight.
constexpr size_t MAX_LANES = 16;
static_assert(K <= MAX_LANES);

using Node = std::array<uint8_t, N>;

// Fixed-size copies into the hash blocks use std::copy_n, which lowers to
// __builtin_memmove, rather than std::memcpy: with _FORTIFY_SOURCE=3, which
// some distributions' GCC defines by default, a memcpy to a computed offset
// in a local array becomes an out-of-line __memcpy_chk call, and the
// verifier makes thousands of these copies.
template <size_t Size>
[[gnu::always_inline]] inline void
copy_bytes(uint8_t *const dst, uint8_t const *const src)
{
    std::copy_n(src, Size, dst);
}

[[gnu::always_inline]] inline void
store_be32(uint8_t *const dst, uint32_t const x)
{
    auto const be = std::bit_cast<std::array<uint8_t, 4>>(std::byteswap(x));
    copy_bytes<4>(dst, be.data());
}

[[gnu::always_inline]] inline void
store_be64(uint8_t *const dst, uint64_t const x)
{
    auto const be = std::bit_cast<std::array<uint8_t, 8>>(std::byteswap(x));
    copy_bytes<8>(dst, be.data());
}

// toInt, Algorithm 2
uint64_t to_int(uint8_t const *const x, size_t const n) noexcept
{
    uint64_t total = 0;
    for (size_t i = 0; i < n; ++i) {
        total = (total << 8) | x[i];
    }
    return total;
}

// base_2b, Algorithm 4
template <unsigned B, size_t OutLen>
std::array<uint32_t, OutLen> base_2b(uint8_t const *const x) noexcept
{
    static_assert(B > 0 && B <= 24);
    std::array<uint32_t, OutLen> out;
    size_t in = 0;
    unsigned bits = 0;
    uint32_t total = 0;
    for (size_t i = 0; i < OutLen; ++i) {
        while (bits < B) {
            total = (total << 8) + x[in++];
            bits += 8;
        }
        bits -= B;
        out[i] = (total >> bits) & ((1u << B) - 1);
    }
    return out;
}

// Address types, §4.2
enum AdrsType : uint8_t
{
    WOTS_HASH = 0,
    WOTS_PK = 1,
    TREE = 2,
    FORS_TREE = 3,
    FORS_ROOTS = 4,
};

// The compressed address ADRSc of §11.2:
//
//   layer (1) | tree address (8) | type (1) | key pair address (4)
//   | chain address or tree height (4) | hash address or tree index (4)
constexpr size_t ADRSC_SIZE = 22;
constexpr size_t ADRS_LAYER = 0;
constexpr size_t ADRS_TREE = 1;
constexpr size_t ADRS_TYPE = 9;
constexpr size_t ADRS_KEYPAIR = 10;
constexpr size_t ADRS_CHAIN = 14;
constexpr size_t ADRS_HASH = 18;
constexpr size_t ADRS_TREE_HEIGHT = ADRS_CHAIN;
constexpr size_t ADRS_TREE_INDEX = ADRS_HASH;

class Adrs
{
    std::array<uint8_t, ADRSC_SIZE> bytes_{};

public:
    void set_layer(uint32_t const layer) noexcept
    {
        bytes_[ADRS_LAYER] = static_cast<uint8_t>(layer);
    }

    void set_tree(uint64_t const tree) noexcept
    {
        store_be64(&bytes_[ADRS_TREE], tree);
    }

    void set_type_and_clear(AdrsType const type) noexcept
    {
        bytes_[ADRS_TYPE] = type;
        std::fill(bytes_.begin() + ADRS_KEYPAIR, bytes_.end(), uint8_t{0});
    }

    void set_keypair(uint32_t const keypair) noexcept
    {
        store_be32(&bytes_[ADRS_KEYPAIR], keypair);
    }

    void set_tree_height(uint32_t const height) noexcept
    {
        store_be32(&bytes_[ADRS_TREE_HEIGHT], height);
    }

    void set_tree_index(uint32_t const index) noexcept
    {
        store_be32(&bytes_[ADRS_TREE_INDEX], index);
    }

    std::span<uint8_t const, ADRSC_SIZE> bytes() const noexcept
    {
        return bytes_;
    }
};

// The second block of a one-block tweakable hash call: ADRSc and an M of
// MsgSize bytes, then SHA-256 padding for a message that began with the
// 64-byte PK.seed block. Per-call fields are patched in at the ADRS_* offsets
// and at THASH_MSG.
constexpr size_t THASH_MSG = ADRSC_SIZE;

template <size_t MsgSize>
void init_thash_block(Block &block, Adrs const &adrs) noexcept
{
    constexpr size_t end = THASH_MSG + MsgSize;
    static_assert(end + 1 + 8 <= BLOCK_SIZE);
    block.fill(0);
    copy_bytes<ADRSC_SIZE>(block.data(), adrs.bytes().data());
    block[end] = 0x80;
    store_be64(block.data() + BLOCK_SIZE - 8, (BLOCK_SIZE + end) * 8);
}

// Trunc_n of the digest whose chaining value is s, written to out
[[gnu::always_inline]] inline void
truncate(State const &s, uint8_t *const out) noexcept
{
    static_assert(N == 16);
    store_be32(out, s[0]);
    store_be32(out + 4, s[1]);
    store_be32(out + 8, s[2]);
    store_be32(out + 12, s[3]);
}

class Verifier
{
    Backend const &backend_;
    State seed_state_;

    void thash_lanes(
        Block const *const blocks, State *const out,
        size_t const lanes) const noexcept
    {
        backend_.compress_lanes(seed_state_, blocks, out, lanes);
    }

    // H, for the serial calls of an XMSS authentication path
    Node
    h(Adrs const &adrs, uint8_t const *const left,
      uint8_t const *const right) const noexcept
    {
        Block block;
        init_thash_block<2 * N>(block, adrs);
        copy_bytes<N>(block.data() + THASH_MSG, left);
        copy_bytes<N>(block.data() + THASH_MSG + N, right);
        State s = seed_state_;
        backend_.compress(s, block.data(), 1);
        Node out;
        truncate(s, out.data());
        return out;
    }

    // T_l
    Node t(Adrs const &adrs, std::span<uint8_t const> const m) const noexcept
    {
        sha256::Hasher hasher{backend_, seed_state_, 1};
        hasher.update(adrs.bytes());
        hasher.update(m);
        Node out;
        truncate(hasher.finalize_state(), out.data());
        return out;
    }

    // Algorithm 8 lines 8 to 11: chain i runs from digits[i] to W - 1, and
    // its end is written to out[i * N]. Up to MAX_LANES chains are in flight,
    // each advancing one step per backend call, and a finished chain's lane is
    // refilled with the next. Longer chains start first, which keeps short
    // the tail during which few lanes remain busy.
    void wots_chains(
        Adrs const &adrs, uint8_t const *const sig,
        std::array<uint32_t, LEN> const &digits,
        uint8_t *const out) const noexcept
    {
        // Chain indices, and counts of chains, are held in uint8_t
        static_assert(LEN <= 255);

        // Counting sort by start digit, so longest chains first. Chains that
        // start at W - 1 take no steps; they sort last, after the pending
        // ones, and their signature value is already the chain's end.
        std::array<uint8_t, W> start{};
        for (size_t i = 0; i < LEN; ++i) {
            ++start[digits[i]];
        }
        uint8_t const unchained = start[W - 1];
        uint8_t total = 0;
        for (auto &s : start) {
            uint8_t const count = s;
            s = total;
            total = static_cast<uint8_t>(total + count);
        }
        std::array<uint8_t, LEN> order;
        for (uint8_t i = 0; i < LEN; ++i) {
            order[start[digits[i]]++] = i;
        }
        size_t const pending = LEN - unchained;
        for (size_t i = pending; i < LEN; ++i) {
            copy_bytes<N>(out + order[i] * N, sig + order[i] * N);
        }

        struct Lane
        {
            uint8_t chain;
            uint32_t position; // hash address of the lane's next call
        };

        std::array<Block, MAX_LANES> blocks;
        std::array<State, MAX_LANES> states;
        std::array<Lane, MAX_LANES> lanes;
        size_t active = 0;
        size_t next = 0;

        while (true) {
            for (; active < MAX_LANES && next < pending; ++active, ++next) {
                uint8_t const chain = order[next];
                Block &block = blocks[active];
                init_thash_block<N>(block, adrs);
                store_be32(block.data() + ADRS_CHAIN, chain);
                copy_bytes<N>(block.data() + THASH_MSG, sig + chain * N);
                lanes[active] = {.chain = chain, .position = digits[chain]};
            }
            if (active == 0) {
                break;
            }

            for (size_t i = 0; i < active; ++i) {
                store_be32(blocks[i].data() + ADRS_HASH, lanes[i].position);
            }
            thash_lanes(blocks.data(), states.data(), active);

            for (size_t i = 0; i < active;) {
                Lane &lane = lanes[i];
                if (++lane.position < W - 1) {
                    truncate(states[i], blocks[i].data() + THASH_MSG);
                    ++i;
                    continue;
                }
                truncate(states[i], out + lane.chain * N);
                // Move the last lane into this slot; it has yet to be
                // advanced, so i stays put.
                --active;
                lanes[i] = lanes[active];
                blocks[i] = blocks[active];
                states[i] = states[active];
            }
        }
    }

public:
    Verifier(Backend const &backend, uint8_t const *const pk_seed) noexcept
        : backend_{backend}
        , seed_state_{sha256::INITIAL_STATE}
    {
        Block block{};
        copy_bytes<N>(block.data(), pk_seed);
        backend_.compress(seed_state_, block.data(), 1);
    }

    // Algorithm 17, fors_pkFromSig. The K trees are independent and each
    // takes A + 1 calls, so they run in lock-step as K lanes.
    Node fors_pk_from_sig(
        uint8_t const *const sig_fors, uint8_t const *const md,
        uint64_t const tree, uint32_t const leaf) const noexcept
    {
        auto const indices = base_2b<A, K>(md);

        Adrs adrs;
        adrs.set_tree(tree);
        adrs.set_type_and_clear(FORS_TREE);
        adrs.set_keypair(leaf);

        std::array<Block, K> blocks;
        std::array<State, K> states;
        std::array<uint32_t, K> tree_index;
        std::array<uint8_t, K * N> nodes;

        // Lines 2 to 6: the leaves
        for (uint32_t i = 0; i < K; ++i) {
            tree_index[i] = (i << A) + indices[i];
            init_thash_block<N>(blocks[i], adrs);
            store_be32(blocks[i].data() + ADRS_TREE_INDEX, tree_index[i]);
            copy_bytes<N>(
                blocks[i].data() + THASH_MSG, sig_fors + i * (A + 1) * N);
        }
        thash_lanes(blocks.data(), states.data(), K);
        for (size_t i = 0; i < K; ++i) {
            truncate(states[i], nodes.data() + i * N);
            init_thash_block<2 * N>(blocks[i], adrs);
        }

        // Lines 7 to 19: up the authentication paths
        for (uint32_t j = 0; j < A; ++j) {
            for (size_t i = 0; i < K; ++i) {
                uint8_t const *const auth =
                    sig_fors + (i * (A + 1) + 1 + j) * N;
                uint8_t const *const node = nodes.data() + i * N;
                bool const is_right = (tree_index[i] & 1) != 0;
                tree_index[i] >>= 1;
                uint8_t *const block = blocks[i].data();
                store_be32(block + ADRS_TREE_HEIGHT, j + 1);
                store_be32(block + ADRS_TREE_INDEX, tree_index[i]);
                copy_bytes<N>(block + THASH_MSG, is_right ? auth : node);
                copy_bytes<N>(block + THASH_MSG + N, is_right ? node : auth);
            }
            thash_lanes(blocks.data(), states.data(), K);
            for (size_t i = 0; i < K; ++i) {
                truncate(states[i], nodes.data() + i * N);
            }
        }

        // Lines 21 to 24
        Adrs pk_adrs = adrs;
        pk_adrs.set_type_and_clear(FORS_ROOTS);
        pk_adrs.set_keypair(leaf);
        return t(pk_adrs, nodes);
    }

    // Algorithm 11, xmss_pkFromSig, with Algorithm 8, wots_pkFromSig, inline
    Node xmss_pk_from_sig(
        uint32_t const leaf, uint8_t const *const sig_xmss, Node const &msg,
        uint32_t const layer, uint64_t const tree) const noexcept
    {
        // Algorithm 8 lines 1 to 7: the chain start positions
        std::array<uint32_t, LEN> digits;
        auto const msg_digits = base_2b<LG_W, LEN1>(msg.data());
        uint32_t csum = 0;
        for (size_t i = 0; i < LEN1; ++i) {
            digits[i] = msg_digits[i];
            csum += W - 1 - msg_digits[i];
        }
        csum <<= CSUM_SHIFT;
        std::array<uint8_t, CSUM_SIZE> csum_bytes;
        for (size_t i = 0; i < CSUM_SIZE; ++i) {
            csum_bytes[i] =
                static_cast<uint8_t>(csum >> (8 * (CSUM_SIZE - 1 - i)));
        }
        auto const csum_digits = base_2b<LG_W, LEN2>(csum_bytes.data());
        std::copy(
            csum_digits.begin(), csum_digits.end(), digits.begin() + LEN1);

        Adrs adrs;
        adrs.set_layer(layer);
        adrs.set_tree(tree);
        adrs.set_type_and_clear(WOTS_HASH);
        adrs.set_keypair(leaf);

        std::array<uint8_t, LEN * N> wots_pk;
        wots_chains(adrs, sig_xmss, digits, wots_pk.data());

        Adrs pk_adrs = adrs;
        pk_adrs.set_type_and_clear(WOTS_PK);
        pk_adrs.set_keypair(leaf);
        Node node = t(pk_adrs, wots_pk);

        // Algorithm 11 lines 6 to 18
        uint8_t const *const auth = sig_xmss + LEN * N;
        adrs.set_type_and_clear(TREE);
        uint32_t index = leaf;
        for (uint32_t k = 0; k < HP; ++k) {
            bool const is_right = (index & 1) != 0;
            index >>= 1;
            adrs.set_tree_height(k + 1);
            adrs.set_tree_index(index);
            node = is_right ? h(adrs, auth + k * N, node.data())
                            : h(adrs, node.data(), auth + k * N);
        }
        return node;
    }
};

// Algorithm 20, slh_verify_internal, with M' given as the concatenation of
// m_parts
bool verify_internal(
    Backend const &backend,
    std::span<uint8_t const, slh_dsa::SHA2_128S_PUBLIC_KEY_SIZE> const pk,
    std::span<uint8_t const, slh_dsa::SHA2_128S_SIGNATURE_SIZE> const sig,
    std::span<std::span<uint8_t const> const> const m_parts) noexcept
{
    uint8_t const *const pk_seed = pk.data();
    uint8_t const *const pk_root = pk.data() + N;
    std::span<uint8_t const, N> const r = sig.first<N>();

    // H_msg, §11.2.1:
    //   MGF1-SHA-256(R || PK.seed || SHA-256(R || PK.seed || PK.root || M), m)
    sha256::Hasher inner{backend};
    inner.update(r);
    inner.update(pk);
    for (auto const &part : m_parts) {
        inner.update(part);
    }
    auto const inner_digest = inner.finalize();

    sha256::Hasher mgf1{backend};
    mgf1.update(r);
    mgf1.update(pk.first<N>());
    mgf1.update(inner_digest);
    mgf1.update(std::array<uint8_t, 4>{}); // MGF1 counter 0
    auto const digest = mgf1.finalize();

    // Lines 9 to 13
    uint8_t const *const md = digest.data();
    uint64_t tree = to_int(digest.data() + MD_SIZE, TREE_IDX_SIZE) &
                    ((uint64_t{1} << (H - HP)) - 1);
    uint32_t leaf = static_cast<uint32_t>(
        to_int(digest.data() + MD_SIZE + TREE_IDX_SIZE, LEAF_IDX_SIZE) &
        ((1u << HP) - 1));

    Verifier const verifier{backend, pk_seed};
    Node node = verifier.fors_pk_from_sig(sig.data() + N, md, tree, leaf);

    // Algorithm 13, ht_verify
    uint8_t const *const sig_ht = sig.data() + N + FORS_SIG_SIZE;
    for (uint32_t layer = 0; layer < D; ++layer) {
        if (layer != 0) {
            leaf = static_cast<uint32_t>(tree & ((1u << HP) - 1));
            tree >>= HP;
        }
        node = verifier.xmss_pk_from_sig(
            leaf, sig_ht + layer * XMSS_SIG_SIZE, node, layer, tree);
    }

    return std::memcmp(node.data(), pk_root, N) == 0;
}

MONAD_ANONYMOUS_NAMESPACE_END

MONAD_NAMESPACE_BEGIN

namespace slh_dsa
{
    bool sha2_128s_verify(
        std::span<uint8_t const, SHA2_128S_PUBLIC_KEY_SIZE> const public_key,
        std::span<uint8_t const, SHA2_128S_SIGNATURE_SIZE> const signature,
        std::span<uint8_t const> const ctx,
        std::span<uint8_t const> const message,
        sha256::Backend const &backend) noexcept
    {
        // Algorithm 24 lines 1 to 5
        if (ctx.size() > 255) {
            return false;
        }
        std::array<uint8_t, 2> const prefix{
            0, static_cast<uint8_t>(ctx.size())};
        std::array<std::span<uint8_t const>, 3> const m_parts{
            prefix, ctx, message};
        return verify_internal(backend, public_key, signature, m_parts);
    }

    bool sha2_128s_verify_internal(
        std::span<uint8_t const, SHA2_128S_PUBLIC_KEY_SIZE> const public_key,
        std::span<uint8_t const, SHA2_128S_SIGNATURE_SIZE> const signature,
        std::span<uint8_t const> const message,
        sha256::Backend const &backend) noexcept
    {
        std::array<std::span<uint8_t const>, 1> const m_parts{message};
        return verify_internal(backend, public_key, signature, m_parts);
    }
}

MONAD_NAMESPACE_END
