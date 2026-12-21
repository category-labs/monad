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

#include <category/async/concepts.hpp>
#include <category/async/config.hpp>
#include <category/async/erased_connected_operation.hpp>
#include <category/async/io.hpp>
#include <category/core/assert.h>
#include <category/core/tl_tid.h>
#include <category/mpt/config.hpp>
#include <category/mpt/detail/timeline.hpp>
#include <category/mpt/nibbles_buffer.hpp>
#include <category/mpt/nibbles_view.hpp>
#include <category/mpt/node.hpp>
#include <category/mpt/node_cache.hpp>
#include <category/mpt/node_cursor.hpp>
#include <category/mpt/trie.hpp>
#include <category/mpt/util.hpp>

#include <ankerl/unordered_dense.h>
#include <boost/fiber/future.hpp>

#include <algorithm>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <memory>
#include <utility>
#include <vector>

#include "deserialize_node_from_receiver_result.hpp"

MONAD_MPT_NAMESPACE_BEGIN

using namespace MONAD_ASYNC_NAMESPACE;

namespace
{
    using find_continuation =
        std::move_only_function<result<void>(NodeCursor const &)>;

    // The in-memory parent a pending read will attach its node to, and the
    // child's index. Keying by the parent rather than by disk offset means
    // only walks under the same in-memory node share a read, so a walk never
    // receives what was read for another version.
    struct pending_read_key
    {
        Node const *parent;
        unsigned child_index;

        bool operator==(pending_read_key const &) const = default;
    };

    struct pending_read_key_hash
    {
        using is_avalanching = void;

        uint64_t operator()(pending_read_key const &k) const noexcept
        {
            using ankerl::unordered_dense::hash;
            return hash<Node const *>{}(k.parent) ^
                   hash<unsigned>{}(k.child_index);
        }
    };

    // Walks waiting on a node another walk is reading. Only the triedb thread
    // touches it.
    thread_local ankerl::unordered_dense::map<
        pending_read_key, std::vector<find_continuation>, pending_read_key_hash>
        pending_reads;

    struct find_receiver
    {
        static constexpr bool lifetime_managed_internally = true;

        find_continuation cont;
        Node::SharedPtr parent;
        pending_read_key pending_key;
        chunk_offset_t rd_offset; // required for sender
        unsigned bytes_to_read; // required for sender too
        uint16_t buffer_off;
        unsigned const branch_index;

        find_receiver(
            find_continuation cont_, Node::SharedPtr parent_,
            unsigned char const branch, pending_read_key const pending_key_)
            : cont(std::move(cont_))
            , parent(std::move(parent_))
            , pending_key(pending_key_)
            , rd_offset(0, 0)
            , branch_index(parent->to_child_index(branch))
        {
            chunk_offset_t const offset = parent->fnext(branch_index);
            auto const num_pages_to_load_node =
                node_disk_pages_spare_15{offset}.to_pages();
            bytes_to_read =
                static_cast<unsigned>(num_pages_to_load_node << DISK_PAGE_BITS);
            rd_offset = offset;
            auto const new_offset =
                round_down_align<DISK_PAGE_BITS>(offset.offset);
            rd_offset.offset = new_offset & chunk_offset_t::max_offset;
            buffer_off = uint16_t(offset.offset - rd_offset.offset);
        }

        template <class ResultType>
        void set_value(
            MONAD_ASYNC_NAMESPACE::erased_connected_operation *io_state,
            ResultType buffer_)
        {
            MONAD_ASSERT(buffer_);
            auto node = parent->next(branch_index);
            if (node == nullptr) {
                node = detail::deserialize_node_from_receiver_result(
                    std::move(buffer_), buffer_off, io_state);
                parent->set_next(branch_index, node);
            }
            auto const it = pending_reads.find(pending_key);
            MONAD_ASSERT(it != pending_reads.end());
            std::vector<find_continuation> waiters = std::move(it->second);
            pending_reads.erase(it);
            MONAD_ASSERT(cont(NodeCursor{node}));
            for (auto &waiter : waiters) {
                MONAD_ASSERT(waiter(NodeCursor{node}));
            }
        }
    };

    struct find_owning_receiver
    {
        static constexpr bool lifetime_managed_internally = true;

        UpdateAux &aux;
        NodeCache &node_cache;
        inflight_map_owning_t &inflights;
        chunk_offset_t offset;
        virtual_chunk_offset_t virtual_offset;
        chunk_offset_t rd_offset; // required for sender
        unsigned bytes_to_read; // required for sender too
        uint16_t buffer_off;

        find_owning_receiver(
            UpdateAux &aux, NodeCache &node_cache,
            inflight_map_owning_t &inflights, chunk_offset_t const offset,
            virtual_chunk_offset_t const virtual_offset)
            : aux(aux)
            , node_cache(node_cache)
            , inflights(inflights)
            , offset(offset)
            , virtual_offset(virtual_offset)
            , rd_offset(0, 0)
        {
            auto const num_pages_to_load_node =
                node_disk_pages_spare_15{offset}.to_pages();
            bytes_to_read =
                static_cast<unsigned>(num_pages_to_load_node << DISK_PAGE_BITS);
            rd_offset = offset;
            auto const new_offset =
                round_down_align<DISK_PAGE_BITS>(offset.offset);
            rd_offset.offset = new_offset & chunk_offset_t::max_offset;
            buffer_off = uint16_t(offset.offset - rd_offset.offset);
        }

        //! notify a list of requests pending on this node
        template <class ResultType>
        void set_value(
            MONAD_ASYNC_NAMESPACE::erased_connected_operation *io_state,
            ResultType buffer_)
        {
            MONAD_ASSERT(buffer_);
            NodeCursor start_cursor{};
            // verify the offset it read is still valid and has not been reused
            // to write new data.
            auto const virtual_offset_after = aux.physical_to_virtual(offset);
            if (virtual_offset_after == virtual_offset) {
                {
                    NodeCache::ConstAccessor acc;
                    MONAD_ASSERT(node_cache.find(acc, virtual_offset) == false);
                }
                std::shared_ptr<Node> const node =
                    detail::deserialize_node_from_receiver_result(
                        std::move(buffer_), buffer_off, io_state);
                node_cache.insert(virtual_offset, node);
                start_cursor = NodeCursor{node};
            }
            auto const it = inflights.find(virtual_offset);
            MONAD_ASSERT(it != inflights.end());
            auto pendings = std::move(it->second);
            inflights.erase(it);
            for (auto &cont : pendings) {
                MONAD_ASSERT(cont(start_cursor));
            }
        }
    };

    // Caller must verify we are on the I/O-owning thread before calling; the
    // promise has already been moved into `cont` and can no longer set a
    // fallback result here.
    void async_read_with_continuation(
        UpdateAux &aux, NodeCache &node_cache, inflight_map_owning_t &inflights,
        std::move_only_function<result<void>(NodeCursor const &)> cont,
        chunk_offset_t const read_offset,
        virtual_chunk_offset_t const virtual_offset)
    {
        MONAD_ASSERT(aux.io->owning_thread_id() == get_tl_tid());
        if (auto const lt = inflights.find(virtual_offset);
            lt != inflights.end()) {
            lt->second.emplace_back(std::move(cont));
            return;
        }
        inflights[virtual_offset].emplace_back(std::move(cont));
        find_owning_receiver receiver(
            aux, node_cache, inflights, read_offset, virtual_offset);
        detail::initiate_async_read_update(
            *aux.io, std::move(receiver), receiver.bytes_to_read);
    }
}

namespace
{
    template <class Done>
    void find_notify(
        UpdateAux &aux, Done done, NodeCursor const &root,
        NibblesView const key)
    {
        if (!root.is_valid()) {
            done({NodeCursor{}, find_result::root_node_is_null_failure});
            return;
        }
        unsigned prefix_index = 0;
        unsigned node_prefix_index = root.prefix_index;
        auto node = root.node;
        for (; node_prefix_index < node->path_nibbles_len();
             ++node_prefix_index, ++prefix_index) {
            if (prefix_index >= key.nibble_size()) {
                done(
                    {NodeCursor{node, node_prefix_index},
                     find_result::key_ends_earlier_than_node_failure});
                return;
            }
            if (key.get(prefix_index) !=
                node->path_nibble_view().get(node_prefix_index)) {
                done(
                    {NodeCursor{node, node_prefix_index},
                     find_result::key_mismatch_failure});
                return;
            }
        }
        if (prefix_index == key.nibble_size()) {
            done({NodeCursor{node, node_prefix_index}, find_result::success});
            return;
        }
        MONAD_ASSERT(prefix_index < key.nibble_size());
        if (unsigned char const branch = key.get(prefix_index);
            node->mask & (1u << branch)) {
            auto const next_key =
                key.substr(static_cast<unsigned char>(prefix_index) + 1u);
            auto const child_index = node->to_child_index(branch);
            if (auto const &next = node->next(child_index); next != nullptr) {
                find_notify(aux, std::move(done), next, next_key);
                return;
            }
            if (aux.io->owning_thread_id() != get_tl_tid()) {
                done(
                    {NodeCursor{node, node_prefix_index},
                     find_result::need_to_continue_in_io_thread});
                return;
            }
            find_continuation cont =
                [&aux, d = std::move(done), next_key](
                    NodeCursor const &node_cursor) mutable -> result<void> {
                find_notify(aux, std::move(d), node_cursor, next_key);
                return success();
            };
            pending_read_key const pending_key{node.get(), child_index};
            auto const [it, inserted] = pending_reads.try_emplace(pending_key);
            if (!inserted) {
                it->second.push_back(std::move(cont));
                return;
            }
            find_receiver receiver(
                std::move(cont), std::move(node), branch, pending_key);
            detail::initiate_async_read_update(
                *aux.io, std::move(receiver), receiver.bytes_to_read);
        }
        else {
            done(
                {NodeCursor{node, node_prefix_index},
                 find_result::branch_not_exist_failure});
        }
    }

#ifdef __clang__
    #pragma clang diagnostic push
    #pragma clang diagnostic ignored "-Wdeprecated-declarations"
#endif
#ifdef __GNUC__
    #pragma GCC diagnostic push
    #pragma GCC diagnostic ignored "-Wdeprecated-declarations"
#endif
    struct promise_done
    {
        ::boost::fibers::promise<find_cursor_result_type> promise;

        void operator()(find_cursor_result_type result)
        {
            promise.set_value(std::move(result));
        }
    };

    struct find_many_state
    {
        ::boost::fibers::promise<std::vector<find_cursor_result_type>> promise;
        std::vector<NibblesBuffer> keys; // the walks hold views into these
        std::vector<find_cursor_result_type> results;
        size_t remaining; // only the triedb thread touches it
    };
#ifdef __GNUC__
    #pragma GCC diagnostic pop
#endif
#ifdef __clang__
    #pragma clang diagnostic pop
#endif

    struct find_many_slot_done
    {
        std::shared_ptr<find_many_state> state;
        size_t index;

        void operator()(find_cursor_result_type result)
        {
            state->results[index] = std::move(result);
            if (--state->remaining == 0) {
                state->promise.set_value(std::move(state->results));
            }
        }
    };
}

void find_notify_fiber_future(
    UpdateAux &aux, ::boost::fibers::promise<find_cursor_result_type> promise,
    NodeCursor const &root, NibblesView const key)
{
    find_notify(aux, promise_done{std::move(promise)}, root, key);
}

void find_many_notify_fiber_future(
    UpdateAux &aux, fiber_find_many_request_t request)
{
    size_t const count = request.keys.size();
    if (count == 0) {
        request.promise.set_value({});
        return;
    }
    auto const state = std::make_shared<find_many_state>(find_many_state{
        .promise = std::move(request.promise),
        .keys = std::move(request.keys),
        .results = std::vector<find_cursor_result_type>(count),
        .remaining = count});
    for (size_t i = 0; i < count; ++i) {
        find_notify(
            aux, find_many_slot_done{state, i}, request.start, state->keys[i]);
    }
}

// Look up from node_cache first, issue read if miss and not in inflight
// Upon read completion, deserialize node and add to node_cache
void find_owning_notify_fiber_future(
    UpdateAux &aux, NodeCache &node_cache, inflight_map_owning_t &inflights,
    ::boost::fibers::promise<find_owning_cursor_result_type> promise,
    NodeCursor const &start, NibblesView const key, uint64_t const version,
    timeline_id const tid)
{
    if (!aux.metadata_ctx().version_is_valid_ondisk(version, tid)) {
        promise.set_value({start, find_result::version_no_longer_exist});
        return;
    }
    if (!start.is_valid()) {
        promise.set_value(
            {NodeCursor{}, find_result::root_node_is_null_failure});
        return;
    }
    unsigned prefix_index = 0;
    unsigned node_prefix_index = start.prefix_index;
    auto const node = start.node;
    for (; node_prefix_index < node->path_nibbles_len();
         ++node_prefix_index, ++prefix_index) {
        if (prefix_index >= key.nibble_size()) {
            promise.set_value(
                {NodeCursor{node, node_prefix_index},
                 find_result::key_ends_earlier_than_node_failure});
            return;
        }
        if (key.get(prefix_index) !=
            node->path_nibble_view().get(node_prefix_index)) {
            promise.set_value(
                {NodeCursor{node, node_prefix_index},
                 find_result::key_mismatch_failure});
            return;
        }
    }
    if (prefix_index == key.nibble_size()) {
        promise.set_value(
            {NodeCursor{node, node_prefix_index}, find_result::success});
        return;
    }
    MONAD_ASSERT(prefix_index < key.nibble_size());
    if (unsigned char const branch = key.get(prefix_index);
        node->mask & (1u << branch)) {
        auto const next_key =
            key.substr(static_cast<unsigned char>(prefix_index) + 1u);
        auto const child_index = node->to_child_index(branch);
        auto const next_node_offset = node->fnext(child_index);
        auto const next_virtual_offset =
            aux.physical_to_virtual(next_node_offset);
        // version validity check must be after the virtual offset translation
        if (!aux.metadata_ctx().version_is_valid_ondisk(version, tid) ||
            next_virtual_offset == INVALID_VIRTUAL_OFFSET) {
            promise.set_value({start, find_result::version_no_longer_exist});
            return;
        }
        // find in cache
        NodeCache::ConstAccessor acc;
        if (node_cache.find(acc, next_virtual_offset)) {
            NodeCursor const next_cursor{acc->second->val.first};
            find_owning_notify_fiber_future(
                aux,
                node_cache,
                inflights,
                std::move(promise),
                next_cursor,
                next_key,
                version,
                tid);
            return;
        }
        if (aux.io->owning_thread_id() != get_tl_tid()) {
            promise.set_value(
                {NodeCursor{}, find_result::need_to_continue_in_io_thread});
            return;
        }
        auto cont =
            [&aux,
             &node_cache,
             &inflights,
             p = std::move(promise),
             next_key,
             version,
             tid](NodeCursor const &node_cursor) mutable -> result<void> {
            if (!node_cursor.is_valid()) {
                p.set_value(
                    {NodeCursor{}, find_result::version_no_longer_exist});
                return success();
            }
            find_owning_notify_fiber_future(
                aux,
                node_cache,
                inflights,
                std::move(p),
                node_cursor,
                next_key,
                version,
                tid);
            return success();
        };
        async_read_with_continuation(
            aux,
            node_cache,
            inflights,
            std::move(cont),
            next_node_offset,
            next_virtual_offset);
    }
    else {
        promise.set_value(
            {NodeCursor{node, node_prefix_index},
             find_result::branch_not_exist_failure});
    }
}

void load_root_notify_fiber_future(
    UpdateAux &aux, NodeCache &node_cache, inflight_map_owning_t &inflights,
    ::boost::fibers::promise<find_owning_cursor_result_type> promise,
    uint64_t const version, timeline_id const tid)
{
    auto const root_offset =
        aux.metadata_ctx().get_root_offset_at_version(version, tid);
    auto const root_virtual_offset = aux.physical_to_virtual(root_offset);
    // version validity check must be after the virtual offset translation
    if (!aux.metadata_ctx().version_is_valid_ondisk(version, tid) ||
        root_virtual_offset == INVALID_VIRTUAL_OFFSET) {
        promise.set_value({NodeCursor{}, find_result::version_no_longer_exist});
        return;
    }
    NodeCache::ConstAccessor acc;
    if (node_cache.find(acc, root_virtual_offset)) {
        auto const &root = acc->second->val.first;
        MONAD_ASSERT(root != nullptr);
        promise.set_value({NodeCursor{root}, find_result::success});
        return;
    }
    if (aux.io->owning_thread_id() != get_tl_tid()) {
        promise.set_value(
            {NodeCursor{}, find_result::need_to_continue_in_io_thread});
        return;
    }
    auto cont = [p = std::move(promise)](
                    NodeCursor const &node_cursor) mutable -> result<void> {
        if (!node_cursor.is_valid()) {
            p.set_value({node_cursor, find_result::version_no_longer_exist});
        }
        else {
            p.set_value({node_cursor, find_result::success});
        }
        return success();
    };
    async_read_with_continuation(
        aux,
        node_cache,
        inflights,
        std::move(cont),
        root_offset,
        root_virtual_offset);
}

MONAD_MPT_NAMESPACE_END
