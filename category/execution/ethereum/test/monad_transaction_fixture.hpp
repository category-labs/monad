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

#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/hex.hpp>
#include <category/execution/ethereum/core/rlp/transaction_rlp.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <monad/test/config.hpp>

#include <nlohmann/json.hpp>

#include <test_resource_data.h>

#include <algorithm>
#include <fstream>
#include <string>
#include <string_view>

MONAD_TEST_NAMESPACE_BEGIN

inline nlohmann::json const &monad_transaction_fixture()
{
    static auto const fixture = [] {
        auto const path =
            test_resource::test_data_dir / "data" / "monad_type40_vectors.json";
        std::ifstream input(path);
        MONAD_ASSERT_PRINTF(
            input.is_open(), "Cannot open fixture %s", path.c_str());
        return nlohmann::json::parse(input);
    }();
    return fixture;
}

inline nlohmann::json const &monad_transaction_vectors()
{
    return monad_transaction_fixture().at("vectors");
}

// Validly signed transactions that must still fail authentication.
inline nlohmann::json const &monad_unauthenticated_vectors()
{
    return monad_transaction_fixture().at("unauthenticated");
}

inline nlohmann::json const &
monad_transaction_vector(std::string_view const name)
{
    auto const &vectors = monad_transaction_vectors();
    auto const it = std::ranges::find_if(
        vectors, [&](auto const &v) { return v.at("name") == name; });
    MONAD_ASSERT(it != vectors.end());
    return *it;
}

inline Transaction
monad_transaction_from_vector(std::string_view const name = "devnet-transfer")
{
    auto const canonical =
        monad_transaction_vector(name).at("canonical").get<std::string>();
    auto const bytes = from_hex(canonical).value();
    byte_string_view view{bytes};
    return rlp::decode_transaction(view).value();
}

inline nlohmann::json const &monad_flex_fixture()
{
    static auto const fixture = [] {
        auto const path = test_resource::test_data_dir / "data" /
                          "monad_type40_flex_vectors.json";
        std::ifstream input(path);
        MONAD_ASSERT_PRINTF(
            input.is_open(), "Cannot open fixture %s", path.c_str());
        return nlohmann::json::parse(input);
    }();
    return fixture;
}

// FLEX_AUTH transactions that OpenSSL signed
// (scripts/fixtures/generate-flex-auth-vectors.py)
inline nlohmann::json const &monad_flex_vectors()
{
    return monad_flex_fixture().at("vectors");
}

// FLEX_AUTH transactions that one rule rejects, at the stage each names:
// decode, validation or authentication
inline nlohmann::json const &monad_flex_invalid_vectors()
{
    return monad_flex_fixture().at("invalid");
}

inline nlohmann::json const &monad_flex_vector(std::string_view const name)
{
    for (nlohmann::json const *const list :
         {&monad_flex_vectors(), &monad_flex_invalid_vectors()}) {
        auto const it = std::ranges::find_if(
            *list, [&](auto const &v) { return v.at("name") == name; });
        if (it != list->end()) {
            return *it;
        }
    }
    MONAD_ABORT_PRINTF(
        "No FLEX_AUTH vector %.*s", int(name.size()), name.data());
}

inline Transaction
monad_flex_transaction(std::string_view const name = "ml-dsa-65-transfer")
{
    auto const canonical =
        monad_flex_vector(name).at("canonical").get<std::string>();
    auto const bytes = from_hex(canonical).value();
    byte_string_view view{bytes};
    return rlp::decode_transaction(view).value();
}

MONAD_TEST_NAMESPACE_END
