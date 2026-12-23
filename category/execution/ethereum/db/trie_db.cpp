// Copyright (C) 2025 Category Labs, Inc.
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

#include <category/core/address.hpp>
#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/hex.hpp>
#include <category/core/keccak.hpp>
#include <category/core/log.hpp>
#include <category/crypto/hash256.h>
#include <category/crypto/keccak.h>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/fmt/address_fmt.hpp>
#include <category/execution/ethereum/core/fmt/bytes_fmt.hpp>
#include <category/execution/ethereum/core/fmt/int_fmt.hpp>
#include <category/execution/ethereum/core/rlp/block_rlp.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/db/commit_builder.hpp>
#include <category/execution/ethereum/db/db.hpp>
#include <category/execution/ethereum/db/db_cache.hpp>
#include <category/execution/ethereum/db/trie_db.hpp>
#include <category/execution/ethereum/db/util.hpp>
#include <category/execution/ethereum/state2/state_deltas.hpp>
#include <category/execution/ethereum/types/incarnation.hpp>
#include <category/execution/ethereum/validate_block.hpp>
#include <category/execution/monad/db/page_commit_builder.hpp>
#include <category/execution/monad/db/storage_page.hpp>
#include <category/mpt/db.hpp>
#include <category/mpt/nibbles_buffer.hpp>
#include <category/mpt/nibbles_view.hpp>
#include <category/mpt/nibbles_view_fmt.hpp>
#include <category/mpt/node.hpp>
#include <category/mpt/state_machine_kind.hpp>
#include <category/mpt/traverse.hpp>
#include <category/mpt/trie.hpp>
#include <category/mpt/util.hpp>
#include <category/vm/code.hpp>

#include <nlohmann/json.hpp>
#include <nlohmann/json_fwd.hpp>

#include <algorithm>
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <format>
#include <functional>
#include <limits>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <utility>
#include <vector>

MONAD_ANONYMOUS_NAMESPACE_BEGIN

// Disk lookups per prefetch request to the triedb thread.
constexpr size_t PREFETCH_BATCH_SIZE = 32;

// Prefetch requests in flight per prefetch call. The triedb thread admits a
// new request for each read it completes, so with every request queued at
// once all of them finish near the end, and no results can be processed while
// reads are still running.
constexpr size_t PREFETCH_WINDOW = 4;

MONAD_ANONYMOUS_NAMESPACE_END

MONAD_NAMESPACE_BEGIN

using namespace monad::mpt;

TrieDb::TrieDb(mpt::Db &db, bool const enable_multiblock_cache)
    : db_{db}
    , block_number_{db.get_latest_finalized_version()}
    , proposal_block_id_{bytes32_t{}}
    , prefix_{finalized_nibbles}
    , curr_root_{db.load_root_for_version(block_number_)}
    , cache_{enable_multiblock_cache ? std::make_unique<DbCache>() : nullptr}
    , page_encoded_{db_.state_machine_type() == mpt::state_machine_kind::monad}
{
}

TrieDb::~TrieDb() = default;

void TrieDb::reset_root(Node::SharedPtr root, uint64_t const block_number)
{
    curr_root_ = std::move(root);
    block_number_ = block_number;
}

Node::SharedPtr const &TrieDb::get_root() const
{
    return curr_root_;
}

std::optional<Account> TrieDb::read_account(Address const &addr)
{
    std::optional<Account> result;
    auto const status = cache_ ? cache_->try_read_account(addr, result)
                               : CacheReadStatus::MissTruncated;
    if (status == CacheReadStatus::Hit) {
        return result;
    }
    auto const res = db_.find(
        curr_root_,
        NibblesBuffer{
            prefix_,
            STATE_NIBBLE,
            NibblesView{keccak256({addr.bytes, sizeof(addr.bytes)})}},
        block_number_);
    // result stays nullopt if absent at the finalized baseline.
    if (res.has_error()) {
        stats_account_no_value();
    }
    else {
        stats_account_value();
        auto encoded_account = res.value().node->value();
        result = decode_account_db_ignore_address(encoded_account).value();
    }
    if (cache_ && status == CacheReadStatus::MissResolved) {
        cache_->insert_account(addr, result);
    }
    return result;
}

bytes32_t TrieDb::read_storage(
    Address const &addr, Incarnation const incarnation, bytes32_t const &key)
{
    bytes32_t const lookup_key = storage_lookup_key(key);
    uint8_t const lookup_offset = page_encoded_ ? compute_slot_offset(key) : 0;
    bytes32_t result{};
    auto const status =
        cache_ ? cache_->try_read_storage(
                     addr, incarnation, lookup_key, lookup_offset, result)
               : CacheReadStatus::MissTruncated;
    if (status == CacheReadStatus::Hit) {
        return result;
    }
    return load_storage_page(
        addr, incarnation, lookup_key, status)[lookup_offset];
}

storage_page_t TrieDb::read_storage_page(
    Address const &addr, Incarnation const incarnation,
    bytes32_t const &page_key)
{
    if (!page_encoded_) {
        MONAD_ABORT("read_storage_page is only valid on a page-encoded TrieDb");
    }
    storage_page_t result;
    auto const status =
        cache_
            ? cache_->try_read_storage_page(addr, incarnation, page_key, result)
            : CacheReadStatus::MissTruncated;
    if (status == CacheReadStatus::Hit) {
        return result;
    }
    return load_storage_page(addr, incarnation, page_key, status);
}

std::vector<PrefetchedAccount>
TrieDb::prefetch(std::span<AccessEntry const> const entries)
{
    // One disk lookup: an account, or one storage leaf (a page on a
    // page-encoded trie) holding `slots[first_slot, first_slot + num_slots)`.
    struct Lookup
    {
        size_t entry;
        bool is_account;
        // Unset when the account is being read in the same prefetch.
        std::optional<Incarnation> incarnation;
        CacheReadStatus status;
        bytes32_t lookup_key;
        size_t first_slot;
        size_t num_slots;
    };

    struct Batch
    {
        ::boost::fibers::future<std::vector<find_cursor_result_type>> results;
        size_t first_lookup;
    };

    std::vector<PrefetchedAccount> fetched(entries.size());
    std::vector<bool> keep(entries.size(), false);
    std::vector<std::pair<bytes32_t, bytes32_t>> slots; // (lookup key, key)
    std::vector<Lookup> lookups;
    std::vector<Batch> batches;
    std::vector<NibblesBuffer> keys;
    keys.reserve(PREFETCH_BATCH_SIZE);

    auto const process_batch = [&](Batch &batch) {
        auto const results = batch.results.get();
        for (size_t j = 0; j < results.size(); ++j) {
            Lookup const &lookup = lookups[batch.first_lookup + j];
            PrefetchedAccount &out = fetched[lookup.entry];
            auto const &[cursor, find_res] = results[j];
            bool const found = find_res == find_result::success;
            MONAD_ASSERT(!found || cursor.node->has_value());

            if (lookup.is_account) {
                if (found) {
                    stats_account_value();
                    auto encoded_account = cursor.node->value();
                    out.account =
                        decode_account_db_ignore_address(encoded_account)
                            .value();
                }
                else {
                    stats_account_no_value();
                }
                if (cache_ && lookup.status == CacheReadStatus::MissResolved) {
                    cache_->insert_account(out.address, out.account);
                }
                keep[lookup.entry] = true;
                continue;
            }

            storage_page_t page;
            if (found) {
                stats_storage_value();
                page = decode_storage_leaf_to_page(
                    cursor.node->value(), page_encoded_);
            }
            else {
                stats_storage_no_value();
            }
            if (!out.account.has_value()) {
                continue;
            }
            Incarnation const incarnation =
                lookup.incarnation.value_or(out.account->incarnation);
            auto const page_slots =
                std::span{slots}.subspan(lookup.first_slot, lookup.num_slots);
            auto const slot_offset = [this](bytes32_t const &key) {
                return page_encoded_ ? compute_slot_offset(key) : uint8_t{0};
            };

            CacheReadStatus status = lookup.status;
            if (!lookup.incarnation.has_value() && cache_) {
                bytes32_t ignored;
                status = cache_->try_read_storage(
                    out.address, incarnation, lookup.lookup_key, 0, ignored);
            }
            if (cache_ && status == CacheReadStatus::MissResolved) {
                cache_->insert_storage_page(
                    out.address, incarnation, lookup.lookup_key, page);
            }
            for (auto const &[_, key] : page_slots) {
                out.storage.emplace_back(key, page[slot_offset(key)]);
            }
        }
    };

    // In submission order, which puts an account before the storage read in
    // the same prefetch.
    size_t processed = 0;
    auto const submit = [&] {
        if (keys.empty()) {
            return;
        }
        size_t const first = lookups.size() - keys.size();
        batches.push_back(
            {db_.find_many(curr_root_, std::move(keys), block_number_), first});
        keys = {};
        keys.reserve(PREFETCH_BATCH_SIZE);
        if (batches.size() - processed == PREFETCH_WINDOW) {
            process_batch(batches[processed++]);
        }
    };
    auto const add = [&](Lookup const &lookup, NibblesBuffer const &key) {
        lookups.push_back(lookup);
        keys.push_back(key);
        if (keys.size() == PREFETCH_BATCH_SIZE) {
            submit();
        }
    };
    for (size_t i = 0; i < entries.size(); ++i) {
        Address const &address = entries[i].a;
        fetched[i].address = address;

        size_t const first_slot = slots.size();
        for (bytes32_t const &key : entries[i].keys) {
            slots.emplace_back(storage_lookup_key(key), key);
        }
        auto const entry_slots = std::span{slots}.subspan(first_slot);
        std::ranges::sort(
            entry_slots, {}, [](auto const &slot) { return slot.first; });

        std::optional<Account> account;
        CacheReadStatus const account_status =
            cache_ ? cache_->try_read_account(address, account)
                   : CacheReadStatus::MissTruncated;
        bool const account_cached = account_status == CacheReadStatus::Hit;
        if (account_cached && !account.has_value()) {
            continue;
        }
        std::optional<monad_hash256> address_hash;
        auto const path_to_account = [&] {
            if (!address_hash.has_value()) {
                address_hash =
                    keccak256({address.bytes, sizeof(address.bytes)});
            }
            return NibblesView{*address_hash};
        };
        if (!account_cached) {
            add(
                Lookup{
                    .entry = i,
                    .is_account = true,
                    .incarnation = std::nullopt,
                    .status = account_status,
                    .lookup_key = {},
                    .first_slot = 0,
                    .num_slots = 0},
                NibblesBuffer{prefix_, STATE_NIBBLE, path_to_account()});
        }

        for (size_t begin = 0; begin < entry_slots.size();) {
            bytes32_t const &lookup_key = entry_slots[begin].first;
            size_t end = begin + 1;
            while (end < entry_slots.size() &&
                   entry_slots[end].first == lookup_key) {
                ++end;
            }
            CacheReadStatus status = CacheReadStatus::MissTruncated;
            if (account_cached && cache_) {
                bytes32_t value;
                status = cache_->try_read_storage(
                    address, account->incarnation, lookup_key, 0, value);
            }
            if (status != CacheReadStatus::Hit) {
                if (account_cached) {
                    fetched[i].account = account;
                    keep[i] = true;
                }
                auto const lookup_hash =
                    keccak256({lookup_key.bytes, sizeof(lookup_key.bytes)});
                add(
                    Lookup{
                        .entry = i,
                        .is_account = false,
                        .incarnation = account_cached
                                           ? std::optional{account->incarnation}
                                           : std::nullopt,
                        .status = status,
                        .lookup_key = lookup_key,
                        .first_slot = first_slot + begin,
                        .num_slots = end - begin},
                    NibblesBuffer{
                        prefix_,
                        STATE_NIBBLE,
                        path_to_account(),
                        NibblesView{lookup_hash}});
            }
            begin = end;
        }
    }
    submit();
    while (processed < batches.size()) {
        process_batch(batches[processed++]);
    }

    std::vector<PrefetchedAccount> result;
    for (size_t i = 0; i < fetched.size(); ++i) {
        if (keep[i]) {
            result.push_back(std::move(fetched[i]));
        }
    }
    return result;
}

storage_page_t TrieDb::load_storage_page(
    Address const &addr, Incarnation const incarnation,
    bytes32_t const &lookup_key, CacheReadStatus const status)
{
    auto const res = db_.find(
        curr_root_,
        NibblesBuffer{
            prefix_,
            STATE_NIBBLE,
            NibblesView{keccak256({addr.bytes, sizeof(addr.bytes)})},
            NibblesView{
                keccak256({lookup_key.bytes, sizeof(lookup_key.bytes)})}},
        block_number_);
    storage_page_t page;
    if (res.has_error()) {
        stats_storage_no_value();
    }
    else {
        stats_storage_value();
        page = decode_storage_leaf_to_page(
            res.value().node->value(), page_encoded_);
    }
    if (cache_ && status == CacheReadStatus::MissResolved) {
        cache_->insert_storage_page(addr, incarnation, lookup_key, page);
    }
    return page;
}

vm::SharedIntercode TrieDb::read_code(bytes32_t const &code_hash)
{
    // TODO read intercode object
    auto const res = db_.find(
        curr_root_,
        NibblesBuffer{
            prefix_,
            CODE_NIBBLE,
            NibblesView{to_byte_string_view(code_hash.bytes)}},
        block_number_);
    if (res.has_error()) {
        return vm::make_shared_intercode({});
    }
    return vm::make_shared_intercode(res.value().node->value());
}

void TrieDb::commit(
    bytes32_t const &block_id, CommitBuilder &builder,
    BlockHeader const &header, StateDeltas const & /*state_deltas*/,
    std::function<void(BlockHeader &)> const populate_header_fn)
{
    // The builder must be a PageCommitBuilder iff this db is page-encoded;
    // PageCommitBuilder is the only builder that produces page-keyed updates.
    MONAD_ASSERT_PRINTF(
        (dynamic_cast<PageCommitBuilder const *>(&builder) != nullptr) ==
            is_page_encoded(),
        "encoding mismatch at block %lu: TrieDb::is_page_encoded=%d but commit "
        "builder is of wrong type",
        header.number,
        is_page_encoded());

    auto const block_number = header.number;
    MONAD_ASSERT(block_number <= std::numeric_limits<int64_t>::max());

    MONAD_ASSERT(block_id != bytes32_t{});
    if (db_.is_on_disk() && block_id != proposal_block_id_) {
        auto const dest_prefix = proposal_prefix(block_id);
        if (db_.get_latest_version() != INVALID_BLOCK_NUM) {
            MONAD_ASSERT(block_number != block_number_);
            curr_root_ = db_.copy_trie(
                curr_root_,
                prefix_,
                db_.load_root_for_version(block_number),
                dest_prefix,
                block_number,
                false);
        }
        proposal_block_id_ = block_id;
        prefix_ = dest_prefix;
    }
    block_number_ = block_number;

    curr_root_ = db_.upsert(
        std::move(curr_root_),
        builder.build(prefix_),
        block_number_,
        true,
        true,
        false);

    BlockHeader complete_header = header;
    MONAD_ASSERT(populate_header_fn);
    populate_header_fn(complete_header);

    builder.add_block_header(complete_header);
    curr_root_ = db_.upsert(
        std::move(curr_root_), builder.build(prefix_), block_number_, false);

    if (cache_) {
        cache_->update_proposal_state(
            builder.take_proposal_post_state(), header.number, block_id);
    }
}

void TrieDb::set_block_and_prefix(
    uint64_t const block_number, bytes32_t const &block_id)
{
    if (cache_) {
        cache_->set_block_and_prefix(block_number, block_id);
    }
    // set read state
    if (!db_.is_on_disk()) {
        MONAD_ASSERT(proposal_block_id_ == bytes32_t{});
        block_number_ = block_number;
        return;
    }
    prefix_ =
        block_id == bytes32_t{} ? finalized_nibbles : proposal_prefix(block_id);
    if (block_number_ != block_number) {
        curr_root_ = db_.load_root_for_version(block_number);
        block_number_ = block_number;
    }
    MONAD_ASSERT_PRINTF(
        db_.find(curr_root_, prefix_, block_number).has_value(),
        "Fail to find block_number %lu, block_id %s",
        block_number,
        fmt::format("{}", block_id).c_str());
    proposal_block_id_ = block_id;
}

// Copies the proposal trie for `block_id` into the finalized prefix on disk.
// Preserves the member invariants in trie_db.hpp: curr_root_ is replaced only
// when block_number == block_number_, so it stays the root trie at version
// block_number_ and cached nodes survive for later reads.
void TrieDb::finalize(uint64_t const block_number, bytes32_t const &block_id)
{
    auto const latest_finalized = db_.get_latest_finalized_version();
    MONAD_ASSERT_PRINTF(
        latest_finalized == INVALID_BLOCK_NUM ||
            block_number == latest_finalized ||
            block_number == latest_finalized + 1,
        "Finalized version must advance by at most one block. block to "
        "finalize %lu must equal latest_finalized %lu or latest_finalized + 1",
        block_number,
        latest_finalized);

    MONAD_ASSERT(block_id != bytes32_t{});
    if (db_.is_on_disk()) {
        auto const src_prefix = proposal_prefix(block_id);
        bool const is_current_block = block_number_ == block_number;
        auto root = is_current_block ? curr_root_
                                     : db_.load_root_for_version(block_number);
        MONAD_ASSERT(db_.find(root, src_prefix, block_number).has_value());
        root = db_.copy_trie(
            root, src_prefix, root, finalized_nibbles, block_number, true);
        if (is_current_block) {
            curr_root_ = std::move(root);
        }
    }
    db_.update_finalized_version(block_number);
    if (cache_) {
        cache_->on_finalize(block_number, block_id);
    }
}

void TrieDb::update_verified_block(uint64_t const block_number)
{
    auto const latest_verified = db_.get_latest_verified_version();
    MONAD_ASSERT_PRINTF(
        latest_verified == INVALID_BLOCK_NUM || block_number >= latest_verified,
        "block_number %lu must be gte last_verified %lu",
        block_number,
        latest_verified);
    db_.update_verified_version(block_number);
}

void TrieDb::update_voted_metadata(
    uint64_t const block_number, bytes32_t const &block_id)
{
    db_.update_voted_metadata(block_number, block_id);
}

void TrieDb::update_proposed_metadata(
    uint64_t const block_number, bytes32_t const &block_id)
{
    db_.update_proposed_metadata(block_number, block_id);
}

bytes32_t TrieDb::state_root()
{
    return merkle_root(state_nibbles);
}

bytes32_t TrieDb::receipts_root()
{
    return merkle_root(receipt_nibbles);
}

bytes32_t TrieDb::transactions_root()
{
    return merkle_root(transaction_nibbles);
}

std::optional<bytes32_t> TrieDb::withdrawals_root()
{
    auto const res =
        db_.find(curr_root_, concat(prefix_, WITHDRAWAL_NIBBLE), block_number_);
    if (res.has_error()) {
        return std::nullopt;
    }
    auto const data = res.value().node->data();
    if (data.empty()) {
        return NULL_ROOT;
    }
    MONAD_ASSERT(data.size() == sizeof(bytes32_t));
    return to_bytes(data);
}

bytes32_t TrieDb::merkle_root(Nibbles const &nibbles)
{
    auto const res = db_.find(
        curr_root_, concat(prefix_, NibblesView{nibbles}), block_number_);
    if (!res.has_value() || res.value().node->data().empty()) {
        return NULL_ROOT;
    }
    auto const data = res.value().node->data();
    MONAD_ASSERT(data.size() == sizeof(bytes32_t));
    return to_bytes(data);
}

BlockHeader TrieDb::read_eth_header()
{
    auto const query_res = db_.find(
        curr_root_, concat(prefix_, BLOCKHEADER_NIBBLE), block_number_);
    MONAD_ASSERT(!query_res.has_error());
    auto encoded_header_db = query_res.value().node->value();
    auto decode_res = rlp::decode_block_header(encoded_header_db);
    MONAD_ASSERT_PRINTF(
        decode_res.has_value(),
        "FATAL: Could not decode eth header : %s",
        decode_res.error().message().c_str());
    return std::move(decode_res.value());
}

std::string TrieDb::print_stats()
{
    std::string ret;
    ret += std::format(
        ",ae={:4},ane={:4},sz={:4},snz={:4}",
        n_account_no_value_.load(std::memory_order_acquire),
        n_account_value_.load(std::memory_order_acquire),
        n_storage_no_value_.load(std::memory_order_acquire),
        n_storage_value_.load(std::memory_order_acquire));
    n_account_no_value_.store(0, std::memory_order_release);
    n_account_value_.store(0, std::memory_order_release);
    n_storage_no_value_.store(0, std::memory_order_release);
    n_storage_value_.store(0, std::memory_order_release);
    if (cache_) {
        ret += ",ac=" + cache_->accounts_stats() +
               ",sc=" + cache_->storage_stats();
    }
    return ret;
}

nlohmann::json TrieDb::to_json(size_t const concurrency_limit)
{
    struct Traverse : public TraverseMachine
    {
        TrieDb &db;
        nlohmann::json &json;
        Nibbles path{};

        explicit Traverse(TrieDb &db, nlohmann::json &json)
            : db(db)
            , json(json)
        {
        }

        virtual bool down(unsigned char const branch, Node const &node) override
        {
            if (branch == INVALID_BRANCH) {
                MONAD_ASSERT(node.path_nibble_view().nibble_size() == 0);
                return true;
            }
            path = concat(NibblesView{path}, branch, node.path_nibble_view());

            if (path.nibble_size() == (KECCAK256_SIZE * 2)) {
                handle_account(node);
            }
            else if (
                path.nibble_size() == ((KECCAK256_SIZE + KECCAK256_SIZE) * 2)) {
                handle_storage(node);
            }
            return true;
        }

        virtual void up(unsigned char const branch, Node const &node) override
        {
            auto const path_view = NibblesView{path};
            auto const rem_size = [&] {
                if (branch == INVALID_BRANCH) {
                    MONAD_ASSERT(path_view.nibble_size() == 0);
                    return 0;
                }
                int const rem_size = path_view.nibble_size() - 1 -
                                     node.path_nibble_view().nibble_size();
                MONAD_ASSERT(rem_size >= 0);
                MONAD_ASSERT(
                    path_view.substr(static_cast<unsigned>(rem_size)) ==
                    concat(branch, node.path_nibble_view()));
                return rem_size;
            }();
            path = path_view.substr(0, static_cast<unsigned>(rem_size));
        }

        void handle_account(Node const &node)
        {
            MONAD_ASSERT(node.has_value());

            auto encoded_account = node.value();

            auto acct = decode_account_db(encoded_account);

            auto const key = fmt::format("{}", NibblesView{path});

            json[key]["address"] = fmt::format("{}", acct.value().first);
            json[key]["balance"] =
                fmt::format("{}", acct.value().second.balance);
            json[key]["nonce"] =
                fmt::format("0x{:x}", acct.value().second.nonce);

            auto const icode = db.read_code(acct.value().second.code_hash);
            MONAD_ASSERT(icode);
            json[key]["code"] = "0x" + to_hex({icode->code(), icode->size()});

            if (!json[key].contains("storage")) {
                json[key]["storage"] = nlohmann::json::object();
            }
        }

        void handle_storage(Node const &node)
        {
            MONAD_ASSERT(node.has_value());

            auto const acct_key = fmt::format(
                "{}", NibblesView{path}.substr(0, KECCAK256_SIZE * 2));

            if (db.is_page_encoded()) {
                // Page-encoded leaf: fan out one JSON entry per populated slot,
                // keyed by keccak256(slot_key) so the output matches a slot
                // dump.
                auto const decoded = decode_storage_page_leaf(node.value());
                MONAD_ASSERT(decoded.has_value());
                for (auto const [slot_key, slot_value] :
                     decoded.value().slots()) {
                    auto const hashed_slot_key = to_bytes(
                        keccak256({slot_key.bytes, sizeof(slot_key.bytes)}));
                    auto const key = fmt::format("{}", hashed_slot_key);
                    auto storage_data_json = nlohmann::json::object();
                    storage_data_json["slot"] = fmt::format(
                        "0x{:02x}",
                        fmt::join(
                            std::as_bytes(std::span(slot_key.bytes)), ""));
                    storage_data_json["value"] = fmt::format(
                        "0x{:02x}",
                        fmt::join(
                            std::as_bytes(std::span(slot_value.bytes)), ""));
                    json[acct_key]["storage"][key] = storage_data_json;
                }
            }
            else {
                // Slot-encoded leaf: trie path under the account is
                // keccak256(slot_key); the leaf carries (slot_key,
                // slot_value).
                auto encoded_storage = node.value();
                auto const raw_res = decode_storage_db_raw(encoded_storage);
                MONAD_ASSERT(raw_res.has_value());
                bytes32_t const slot_key = to_bytes(raw_res.value().first);
                bytes32_t const slot_value = to_bytes(raw_res.value().second);
                auto const key = fmt::format(
                    "{}",
                    NibblesView{path}.substr(
                        KECCAK256_SIZE * 2, KECCAK256_SIZE * 2));

                auto storage_data_json = nlohmann::json::object();
                storage_data_json["slot"] = fmt::format(
                    "0x{:02x}",
                    fmt::join(std::as_bytes(std::span(slot_key.bytes)), ""));
                storage_data_json["value"] = fmt::format(
                    "0x{:02x}",
                    fmt::join(std::as_bytes(std::span(slot_value.bytes)), ""));
                json[acct_key]["storage"][key] = storage_data_json;
            }
        }

        virtual std::unique_ptr<TraverseMachine> clone() const override
        {
            return std::make_unique<Traverse>(*this);
        }
    };

    auto json = nlohmann::json::object();
    Traverse traverse(*this, json);

    auto res_cursor =
        db_.find(curr_root_, concat(prefix_, STATE_NIBBLE), block_number_);
    MONAD_ASSERT(res_cursor.has_value());
    MONAD_ASSERT(res_cursor.value().is_valid());
    // RWOndisk Db prevents any parallel traversal that does blocking i/o
    // from running on the triedb thread, which include to_json. Thus, we can
    // only use blocking traversal for RWOnDisk Db, but can still do parallel
    // traverse in other cases.
    if (db_.is_on_disk() && !db_.is_read_only()) {
        MONAD_ASSERT(
            db_.traverse_blocking(res_cursor.value(), traverse, block_number_));
    }
    else {
        MONAD_ASSERT(db_.traverse(
            res_cursor.value(), traverse, block_number_, concurrency_limit));
    }

    return json;
}

uint64_t TrieDb::get_block_number() const
{
    return block_number_;
}

uint64_t TrieDb::get_history_length() const
{
    return db_.get_history_length();
}

MONAD_NAMESPACE_END
