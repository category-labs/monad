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

#include <category/core/config.hpp>

#include <immer/memory_policy.hpp>

// Guest shadow of category/execution/ethereum/state3/page_map_policy.hpp.
MONAD_NAMESPACE_BEGIN

// Memory policy of PageTracker's page map. The guest does not reclaim
// allocations, so the nodes keep no reference counts. Updates stay
// persistent: a tracker's pages change only through set().
using PageMapMemoryPolicy = immer::memory_policy<
    immer::default_heap_policy, immer::no_refcount_policy,
    immer::no_lock_policy, immer::no_transience_policy>;

MONAD_NAMESPACE_END
