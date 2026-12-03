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

MONAD_NAMESPACE_BEGIN

// Key the guest's map hashes (category/core/seeded_fast_hash.hpp) with the
// block hash. Call before any map is populated. Each backend directory
// defines it: the x86 runner keeps the host's komihash and ignores the call.
void seed_map_hash(unsigned char const (&block_hash)[32]) noexcept;

MONAD_NAMESPACE_END
