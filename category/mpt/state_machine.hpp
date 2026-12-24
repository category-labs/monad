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

#pragma once

#include <category/mpt/config.hpp>
#include <category/mpt/nibbles_view.hpp>
#include <category/mpt/state_machine_kind.hpp>

#include <cstdint>
#include <memory>
#include <stddef.h>

MONAD_MPT_NAMESPACE_BEGIN

struct Compute;

struct StateMachine
{
    virtual ~StateMachine() = default;

    // Identifies which StateMachine implementation this instance is. Used by
    // Db to cross-check the caller's StateMachine against the on-disk
    // metadata at open time and to stamp metadata on create / activate.
    virtual state_machine_kind kind() const
    {
        // default to ethereum
        return state_machine_kind::ethereum;
    }

    virtual std::unique_ptr<StateMachine> clone() const = 0;
    virtual void down(unsigned char nibble) = 0;

    virtual void down(NibblesView const path)
    {
        for (unsigned i = 0; i < path.nibble_size(); ++i) {
            down(path.get(i));
        }
    }

    virtual void up(size_t) = 0;
    virtual Compute &get_compute() const = 0;
    virtual bool cache() const = 0;
    virtual bool compact() const = 0;
    virtual bool is_variable_length() const = 0;

    virtual bool auto_expire() const
    {
        return false;
    }

    // False where the nodes below the current position stay out of the
    // live-byte counters. Such a subtrie must only ever be replaced whole,
    // and before compaction reaches it: compaction does not position the
    // machine, so it counts the nodes it rewrites.
    virtual bool counts_live_bytes_below() const
    {
        return true;
    }
};

MONAD_MPT_NAMESPACE_END
