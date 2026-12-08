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

#include <stdint.h>

#ifdef __cplusplus
extern "C"
{
#endif

// Components of a statesync protocol version. These are the single source of
// the {major, minor} pairs monad-bft's StateSyncVersion also names, and bindgen
// exports them to the rust side.
enum monad_statesync_version_num : uint16_t
{
    MONAD_STATESYNC_MAJOR = 1,
    // Client acknowledges each response. Minors 0 and 1 predate that and are no
    // longer spoken; nothing deployed still runs them.
    MONAD_STATESYNC_MINOR_2 = 2,
    // A page-encoded server sends each storage page leaf verbatim as one
    // record, so the client need not read the page back to merge into it.
    MONAD_STATESYNC_MINOR_3 = 3,
    // The client pulls each pass as a series of bounded segments, each
    // resuming at the cursor the previous one returned.
    MONAD_STATESYNC_MINOR_4 = 4,
};

// A version as monad-bft's StateSyncVersion encodes it: major << 16 | minor.
enum monad_statesync_protocol_version : uint32_t
{
    MONAD_STATESYNC_VERSION_1_2 =
        MONAD_STATESYNC_MAJOR << 16 | MONAD_STATESYNC_MINOR_2,
    MONAD_STATESYNC_VERSION_1_3 =
        MONAD_STATESYNC_MAJOR << 16 | MONAD_STATESYNC_MINOR_3,
    // A server answers segment requests from 1.4 peers, but this build does
    // not claim 1.4 until bft can send them.
    MONAD_STATESYNC_VERSION_1_4 =
        MONAD_STATESYNC_MAJOR << 16 | MONAD_STATESYNC_MINOR_4,

    MONAD_STATESYNC_VERSION_MIN = MONAD_STATESYNC_VERSION_1_2,
    MONAD_STATESYNC_VERSION = MONAD_STATESYNC_VERSION_1_3,
};

uint32_t monad_statesync_version();

bool monad_statesync_client_compatible(uint32_t version);

#ifdef __cplusplus
}
#endif
