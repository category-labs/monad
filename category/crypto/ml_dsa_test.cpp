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

#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/hex.hpp>
#include <category/crypto/ml_dsa.hpp>

#include <gtest/gtest.h>

#include <nlohmann/json.hpp>

#include <algorithm>
#include <filesystem>
#include <fstream>
#include <string>
#include <string_view>
#include <vector>

#include "test_resource_data.h"

using namespace monad;

namespace
{
    struct AcvpCase
    {
        int tc_id;
        bool expected;
        std::string reason;
        byte_string pk;
        byte_string ctx;
        byte_string message;
        byte_string signature;
    };

    byte_string unhex(nlohmann::json const &j, char const *const key)
    {
        if (!j.contains(key)) {
            return {};
        }
        std::string const hex = j.at(key);
        return from_hex(std::string_view{hex}).value();
    }

    std::vector<AcvpCase> load_acvp_cases()
    {
        auto const path =
            test_resource::ml_dsa_vectors_dir / "acvp_ml_dsa_65.json";
        MONAD_ASSERT(std::filesystem::is_regular_file(path));
        std::ifstream in{path};
        auto const doc = nlohmann::json::parse(in);

        std::vector<AcvpCase> cases;
        for (auto const &group : doc.at("testGroups")) {
            for (auto const &t : group.at("tests")) {
                cases.push_back(AcvpCase{
                    .tc_id = t.at("tcId"),
                    .expected = t.at("testPassed"),
                    .reason = t.at("reason"),
                    .pk = unhex(t, "pk"),
                    .ctx = unhex(t, "context"),
                    .message = unhex(t, "message"),
                    .signature = unhex(t, "signature"),
                });
            }
        }
        return cases;
    }

    bool verify(AcvpCase const &c)
    {
        return ml_dsa::verify_65(c.pk, c.signature, c.ctx, c.message);
    }

    // A valid case whose context is not empty
    AcvpCase valid_case_with_context()
    {
        auto const cases = load_acvp_cases();
        auto const it =
            std::find_if(cases.begin(), cases.end(), [](AcvpCase const &c) {
                return c.expected && !c.ctx.empty();
            });
        MONAD_ASSERT(it != cases.end());
        return *it;
    }
}

TEST(MlDsa65, acvp_vectors)
{
    auto const cases = load_acvp_cases();
    ASSERT_EQ(cases.size(), 15);

    int valid = 0;
    for (auto const &c : cases) {
        EXPECT_EQ(verify(c), c.expected)
            << "tcId " << c.tc_id << ": " << c.reason;
        valid += c.expected ? 1 : 0;
    }
    EXPECT_EQ(valid, 3);
}

TEST(MlDsa65, rejects_wrong_sizes)
{
    auto const c = valid_case_with_context();
    ASSERT_TRUE(verify(c));

    byte_string const short_pk = c.pk.substr(0, c.pk.size() - 1);
    EXPECT_FALSE(ml_dsa::verify_65(short_pk, c.signature, c.ctx, c.message));
    byte_string longer_pk = c.pk;
    longer_pk.push_back(0);
    EXPECT_FALSE(ml_dsa::verify_65(longer_pk, c.signature, c.ctx, c.message));

    byte_string const short_sig = c.signature.substr(0, c.signature.size() - 1);
    EXPECT_FALSE(ml_dsa::verify_65(c.pk, short_sig, c.ctx, c.message));
    byte_string longer_sig = c.signature;
    longer_sig.push_back(0);
    EXPECT_FALSE(ml_dsa::verify_65(c.pk, longer_sig, c.ctx, c.message));

    byte_string const long_ctx(256, 0);
    EXPECT_FALSE(ml_dsa::verify_65(c.pk, c.signature, long_ctx, c.message));
}

TEST(MlDsa65, signs_the_context)
{
    auto const c = valid_case_with_context();
    ASSERT_TRUE(verify(c));

    byte_string const shorter_ctx = c.ctx.substr(0, c.ctx.size() - 1);
    EXPECT_FALSE(ml_dsa::verify_65(c.pk, c.signature, shorter_ctx, c.message));
    EXPECT_FALSE(ml_dsa::verify_65(c.pk, c.signature, {}, c.message));
}

TEST(MlDsa65, takes_an_empty_message_and_context_as_null)
{
    // An empty span may hold a null pointer, which must not reach aws-lc
    auto const c = valid_case_with_context();
    ASSERT_TRUE(verify(c));
    EXPECT_FALSE(ml_dsa::verify_65(c.pk, c.signature, c.ctx, {}));
    EXPECT_FALSE(ml_dsa::verify_65(c.pk, c.signature, {}, {}));
}
