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

#include <category/core/assert.h>
#include <category/vm/evm/monad/revision.h>
#include <category/vm/evm/revision.hpp>
#include <monad/test/config.hpp>

#include <algorithm>
#include <cctype>
#include <filesystem>
#include <optional>
#include <string>
#include <unordered_map>
#include <variant>
#include <vector>

MONAD_TEST_NAMESPACE_BEGIN

inline std::unordered_map<
    std::string, std::variant<EvmRevision, monad_revision>> const revision_map =
    {{"Berlin", EvmRevision::Berlin},
     {"London", EvmRevision::London},
     {"Merge", EvmRevision::Paris},
     {"Paris", EvmRevision::Paris},
     {"Shanghai", EvmRevision::Shanghai},
     {"Cancun", EvmRevision::Cancun},
     {"Prague", EvmRevision::Prague},
     {"Osaka", EvmRevision::Osaka},
     {"Amsterdam", EvmRevision::Amsterdam},
     {"BPO1", EvmRevision::Osaka},
     {"BPO2", EvmRevision::Osaka},
     {"OsakaToBPO1AtTime15k", EvmRevision::Osaka},
     {"BPO1ToBPO2AtTime15k", EvmRevision::Osaka},
     {"MONAD_ZERO", MONAD_ZERO},
     {"MONAD_ONE", MONAD_ONE},
     {"MONAD_TWO", MONAD_TWO},
     {"MONAD_THREE", MONAD_THREE},
     {"MONAD_FOUR", MONAD_FOUR},
     {"MONAD_FIVE", MONAD_FIVE},
     {"MONAD_SIX", MONAD_SIX},
     {"MONAD_SEVEN", MONAD_SEVEN},
     {"MONAD_EIGHT", MONAD_EIGHT},
     {"MONAD_NINE", MONAD_NINE},
     {"MONAD_TEN", MONAD_TEN},
     {"MONAD_NEXT", MONAD_NEXT},
     {"MONAD_NEXT_AMSTERDAM", MONAD_NEXT_AMSTERDAM}};

// Upstream fixture releases group each network's tests under a top-level
// `for_<network>` directory, with the network name lowercased. Returns the
// directories under `root` whose network maps to `revision`, sorted so every
// gtest shard registers tests in the same order, or `root` itself when no
// revision is given. Every EVM revision has at least one such directory; a
// Monad revision has none.
inline std::vector<std::filesystem::path> fixture_dirs_for_revision(
    std::filesystem::path const &root,
    std::optional<std::variant<EvmRevision, monad_revision>> const &revision)
{
    MONAD_ASSERT(std::filesystem::is_directory(root));
    if (!revision.has_value()) {
        return {root};
    }

    std::vector<std::filesystem::path> dirs;
    for (auto const &[network, network_revision] : revision_map) {
        if (network_revision != revision) {
            continue;
        }
        std::string dir_name = "for_" + network;
        std::ranges::transform(dir_name, dir_name.begin(), [](unsigned char c) {
            return static_cast<char>(std::tolower(c));
        });
        auto const dir = root / dir_name;
        if (std::filesystem::is_directory(dir)) {
            dirs.push_back(dir);
        }
    }
    MONAD_ASSERT(
        !std::holds_alternative<EvmRevision>(*revision) || !dirs.empty());
    std::ranges::sort(dirs);
    return dirs;
}

MONAD_TEST_NAMESPACE_END
