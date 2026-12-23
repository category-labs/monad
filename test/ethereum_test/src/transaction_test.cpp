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

#include <category/core/log.hpp>
#include <revision_map.hpp>
#include <transaction_test.hpp>

#include <category/core/address.hpp>
#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/config.hpp>
#include <category/execution/ethereum/chain/ethereum_mainnet.hpp>
#include <category/execution/ethereum/core/rlp/transaction_rlp.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/transaction_gas.hpp>
#include <category/execution/ethereum/validate_transaction.hpp>
#include <category/vm/evm/switch_traits.hpp>
#include <category/vm/evm/traits.hpp>
#include <monad/test/config.hpp>

#include <nlohmann/json.hpp>
#include <nlohmann/json_fwd.hpp>

#include <gtest/gtest.h>

#include <test_resource_data.h>

#include <test/utils/from_json.hpp>

#include <algorithm>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <optional>
#include <string>
#include <utility>
#include <vector>

MONAD_ANONYMOUS_NAMESPACE_BEGIN

template <Traits traits>
void process_transaction(Transaction const &txn, nlohmann::json const &expected)
{
    if (auto const result = static_validate_transaction<traits>(
            txn,
            std::nullopt,
            std::nullopt,
            1,
            default_blob_schedule<traits>(),
            ExecutionMode{});
        result.has_error()) {
        EXPECT_TRUE(expected.contains("exception"));
    }
    else {
        auto const sender = recover_sender(txn);
        if (!sender.has_value()) {
            EXPECT_TRUE(expected.contains("exception"));
        }
        else {
            EXPECT_FALSE(expected.contains("exception"));

            // check sender
            EXPECT_EQ(sender.value(), expected.at("sender").get<Address>());

            // check gas
            EXPECT_EQ(
                intrinsic_gas<traits>(txn),
                integer_from_json<uint64_t>(expected.at("intrinsicGas")));
        }
    }
}

void process_transaction(
    std::variant<EvmRevision, monad_revision> const &revision,
    Transaction const &txn, nlohmann::json const &expected)
{
    if (std::holds_alternative<EvmRevision>(revision)) {
        auto const rev = std::get<EvmRevision>(revision);
        SWITCH_EVM_TRAITS(process_transaction, txn, expected);
        MONAD_ASSERT(false);
    }
    else {
        auto const rev = std::get<monad_revision>(revision);
        SWITCH_MONAD_TRAITS(process_transaction, txn, expected);
        MONAD_ASSERT(false);
    }
}

MONAD_ANONYMOUS_NAMESPACE_END

MONAD_TEST_NAMESPACE_BEGIN

void TransactionTest::TestBody()
{
    std::ifstream f{file_};

    bool executed = false;

    auto const json = nlohmann::json::parse(f);
    MONAD_ASSERT(!json.empty());

    for (auto const &[test_name, j_content] : json.items()) {
        MONAD_ASSERT(!j_content.empty());

        auto const txn_rlp = j_content.at("txbytes").get<byte_string>();
        byte_string_view txn_rlp_view{txn_rlp};
        auto const txn = rlp::decode_transaction(txn_rlp_view);
        if (txn.has_error() || !txn_rlp_view.empty()) {
            for (auto const &element : j_content.at("result").items()) {
                auto const &expected = element.value();
                EXPECT_TRUE(expected.contains("exception")) << test_name;
            }
            executed = true;
            continue;
        }

        for (auto const &element : j_content.at("result").items()) {
            auto const &fork_name = element.key();
            auto const &expected = element.value();

            if (!revision_map.contains(fork_name)) {
                LOG_ERROR(
                    "Skipping {} due to missing support for fork {}",
                    test_name,
                    fork_name);
                continue;
            }

            auto const &rev = revision_map.at(fork_name);
            if (revision_.has_value() && rev != revision_) {
                continue;
            }
            executed = true;

            SCOPED_TRACE(test_name);
            process_transaction(rev, txn.value(), expected);
        }
    }

    if (!executed && revision_.has_value()) {
        std::visit(
            [](auto const &r) {
                GTEST_SKIP() << "no test cases found for revision="
                             << std::to_underlying(r);
            },
            revision_.value());
    }
}

// Registers the tests under `root`, naming each by its path relative to
// `name_root`.
static void register_transaction_tests_under(
    std::filesystem::path const &root, std::filesystem::path const &name_root,
    std::optional<std::variant<EvmRevision, monad_revision>> const &revision)
{
    namespace fs = std::filesystem;
    MONAD_ASSERT(fs::exists(root));

    auto register_test = [&name_root, &revision](fs::path const &path) {
        if (path.extension() == ".json") {
            MONAD_ASSERT(fs::is_regular_file(path));

            auto test_name = path == name_root
                                 ? path.filename().string()
                                 : fs::relative(path, name_root).string();
            // get rid of minus signs, which is a special symbol when used in
            // filtering
            std::ranges::replace(test_name, '-', '_');

            testing::RegisterTest(
                "TransactionTests",
                test_name.c_str(),
                nullptr,
                nullptr,
                path.string().c_str(),
                0,
                [=] -> testing::Test * {
                    return new test::TransactionTest(path, revision);
                });
        }
    };

    if (fs::is_directory(root)) {
        std::vector<fs::path> paths;
        for (auto const &entry : fs::recursive_directory_iterator{root}) {
            paths.push_back(entry.path());
        }
        // gtest shards by registration index, so all shards must agree on it
        std::ranges::sort(paths);
        for (auto const &path : paths) {
            register_test(path);
        }
    }
    else {
        MONAD_ASSERT(fs::is_regular_file(root));
        register_test(root);
    }
}

void register_transaction_tests_path(
    std::filesystem::path const &root,
    std::optional<std::variant<EvmRevision, monad_revision>> const &revision)
{
    register_transaction_tests_under(root, root, revision);
}

void register_transaction_tests(
    std::optional<std::variant<EvmRevision, monad_revision>> const &revision)
{
    register_transaction_tests_path(
        test_resource::ethereum_tests_dir / "TransactionTests", revision);

    auto const spec_tests_root =
        test_resource::build_dir /
        "src/ExecutionSpecTestFixtures/transaction_tests";
    for (auto const &dir :
         fixture_dirs_for_revision(spec_tests_root, revision)) {
        register_transaction_tests_under(dir, spec_tests_root, revision);
    }
}

MONAD_TEST_NAMESPACE_END
