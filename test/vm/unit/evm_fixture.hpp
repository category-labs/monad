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

#include <category/core/address.hpp>
#include <category/core/bytes.hpp>
#include <category/core/int.hpp>
#include <category/vm/evm/message.hpp>
#include <category/vm/evm/monad/revision.h>
#include <category/vm/evm/result.hpp>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/switch_traits.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/runtime/allocator.hpp>
#include <category/vm/runtime/types.hpp>
#include <category/vm/vm.hpp>
#include <monad/test/traits_test.hpp>
#include <test/vm/utils/evmc_host_adapter.hpp>
#include <test/vm/utils/evmc_result.hpp>
#include <test/vm/utils/mocked_host.hpp>
#include <test/vm/utils/test_message.hpp>

#include <monadml_evm/monadml_evm.hpp>

#include <evmc/evmc.hpp>

#include <gtest/gtest.h>

#include <bit>
#include <cstdint>
#include <filesystem>
#include <span>

namespace fs = std::filesystem;

namespace monad::vm::test
{
    template <typename T>
    class VMTraitsTestBase
    {
    public:
        VMTraitsTestBase() noexcept = default;

    protected:
        enum Implementation
        {
            Compiler,
            Interpreter,
            Spec,
        };

        // The OCaml spec VM ignores the evmc_revision it is handed and is
        // pinned to this Monad revision; execute_and_compare skips for any
        // other trait.
        static constexpr monad_revision spec_revision = MONAD_TEN;

        static constexpr auto get_trait()
        {
            if constexpr (std::
                              same_as<typename T::value_type, monad_revision>) {
                return monad::MonadTraits<T::value>{};
            }
            else {
                return monad::EvmTraits<T::value>{};
            }
        }

        using Trait = decltype(get_trait());

        static consteval bool is_monad_trait() noexcept
        {
            return monad::is_monad_trait_v<Trait>;
        }

        static consteval bool is_evm_trait() noexcept
        {
            return monad::is_evm_trait_v<Trait>;
        }

        static constexpr runtime::Memory::Version get_memory_version()
        {
            return Trait::mip_3_active() ? runtime::Memory::Version::MIP3
                                         : runtime::Memory::Version::V1;
        }

        monad::vm::VM vm_{};

        TestMessage test_msg_;
        Message &msg_{*test_msg_};

        MockedHost host_;

        vm::Result result_;

        std::span<uint8_t const> output_data_{};

        void pre_execute(
            std::int64_t gas_limit,
            std::span<std::uint8_t const> calldata) noexcept
        {
            static_assert(
                TraitsTest<T>::Trait::evm_rev() >= EvmRevision::Berlin);

            result_ = vm::Result();
            output_data_ = {};

            host_.accounts[msg_.sender].balance =
                store_be_as<bytes32_t>(std::numeric_limits<uint256_t>::max());

            msg_.gas = gas_limit;
            msg_.input_data = calldata.data();
            msg_.input_size = calldata.size();

            // EIP-2929: sender and recipient start warm (active since Berlin)
            host_.access_account(msg_.sender);
            host_.access_account(msg_.recipient);
        }

        void execute(
            std::int64_t gas_limit, std::span<std::uint8_t const> code,
            std::span<std::uint8_t const> calldata = {},
            Implementation impl = Compiler) noexcept
        {
            pre_execute(gas_limit, calldata);

            auto icode = make_shared_intercode(code);

            auto rt_ctx = runtime::Context::from(host_, &msg_, code);
            if (impl == Compiler) {
                auto ncode =
                    vm_.compiler().compile<typename TraitsTest<T>::Trait>(
                        icode);

                ASSERT_TRUE(ncode->entrypoint() != nullptr);
                result_ = vm::Result{vm_.execute_native_entrypoint_raw<
                    typename TraitsTest<T>::Trait>(
                    rt_ctx, ncode->entrypoint())};
            }
            else if (impl == Interpreter) {
                result_ =
                    vm_.execute_intercode_raw<typename TraitsTest<T>::Trait>(
                        rt_ctx, icode);
            }
            else {
                MONAD_ASSERT(impl == Spec);
                evmc::VM spec_vm{evmc_create_monadml_evm()};
                EvmcHostAdapter host{host_};

                // The spec reads memory_capacity as the MIP-3 memory budget
                // of the call, not the size of the test's memory buffer.
                auto spec_msg = to_evmc(msg_);
                spec_msg.memory_capacity = 8 * 1024 * 1024;

                result_ = from_evmc_result(spec_vm.execute(
                    host.get_interface(),
                    host.to_context(),
                    to_evmc_revision(TraitsTest<T>::Trait::evm_rev()),
                    spec_msg,
                    code.data(),
                    code.size()));
            }
        }

        void execute(
            std::int64_t gas_limit, std::initializer_list<std::uint8_t> code,
            std::span<std::uint8_t const> calldata = {},
            Implementation impl = Compiler) noexcept
        {
            execute(
                gas_limit, std::span<std::uint8_t const>{code}, calldata, impl);
        }

        void execute(
            std::span<std::uint8_t const> code,
            std::span<std::uint8_t const> calldata = {},
            Implementation impl = Compiler) noexcept
        {
            execute(
                std::numeric_limits<std::int64_t>::max(), code, calldata, impl);
        }

        void execute(
            std::initializer_list<std::uint8_t> code,
            std::span<std::uint8_t const> calldata = {},
            Implementation impl = Compiler) noexcept
        {
            execute(std::span<std::uint8_t const>{code}, calldata, impl);
        }

        bool has_empty_state() const noexcept
        {
            return host_.accounts.empty() &&
                   host_.recorded_account_accesses.empty() &&
                   host_.recorded_blockhashes.empty() &&
                   host_.recorded_calls.empty() &&
                   host_.recorded_logs.empty() &&
                   host_.recorded_selfdestructs.empty();
        }

    public:
        void execute_and_compare(
            std::int64_t gas_limit, std::span<std::uint8_t const> code,
            std::span<std::uint8_t const> calldata = {}) noexcept
        {
            if constexpr (!std::same_as<Trait, MonadTraits<spec_revision>>) {
                GTEST_SKIP() << "spec oracle is pinned to "
                             << monad_revision_to_string(spec_revision);
            }

            // This comparison shouldn't be called multiple times in one test;
            // if any state has been recorded on this host before we begin a
            // test, the test should fail and stop us from trying to make
            // assertions about a broken state.
            ASSERT_TRUE(has_empty_state());

            execute(gas_limit, code, calldata, Compiler);
            auto actual = std::move(result_);

            // We need to reset the host between executions; otherwise the state
            // maintained will produce inconsistent results (e.g. an account is
            // touched by the first run, then is subsequently warm for the
            // second one).
            host_ = {};

            execute(gas_limit, code, calldata, Spec);
            auto expected = std::move(result_);

            switch (expected.status_code) {
            case CallStatus::Success:
            case CallStatus::Revert:
                ASSERT_EQ(actual.status_code, expected.status_code);
                break;
            default:
                ASSERT_NE(actual.status_code, CallStatus::Success);
                ASSERT_NE(actual.status_code, CallStatus::Revert);
                break;
            }

            ASSERT_EQ(actual.gas_left, expected.gas_left);
            ASSERT_EQ(actual.gas_refund, expected.gas_refund);
            ASSERT_EQ(actual.output_size, expected.output_size);

            ASSERT_TRUE(std::equal(
                actual.output_data,
                actual.output_data + actual.output_size,
                expected.output_data));

            ASSERT_EQ(
                Address(actual.create_address),
                Address(expected.create_address));
        }

        void execute_and_compare(
            std::int64_t gas_limit, std::initializer_list<std::uint8_t> code,
            std::span<std::uint8_t const> calldata = {}) noexcept
        {
            execute_and_compare(gas_limit, std::span{code}, calldata);
        }
    };

    template <typename T>
    class VMTraitsTest
        : public VMTraitsTestBase<T>
        , public ::testing::Test
    {

    protected:
        VMTraitsTest() noexcept = default;
    };

    class VMFileTest
        : public testing::Test
        , public testing::WithParamInterface<std::tuple<
              fs::directory_entry, std::variant<EvmRevision, monad_revision>>>
    {
    protected:
        template <Traits traits>
        static void execute_and_compare_evm_rev(
            std::int64_t gas_limit, std::span<std::uint8_t const> code) noexcept
        {
            VMTraitsTestBase<::detail::EvmRevisionConstant<traits::evm_rev()>>
                test;
            test.execute_and_compare(gas_limit, code);
        }

        template <Traits traits>
        static void execute_and_compare_monad_rev(
            std::int64_t gas_limit, std::span<std::uint8_t const> code) noexcept
        {
            VMTraitsTestBase<
                ::detail::MonadRevisionConstant<traits::monad_rev()>>
                test;
            test.execute_and_compare(gas_limit, code);
        }

        void execute_and_compare(
            std::int64_t gas_limit, std::span<std::uint8_t const> code,
            std::variant<EvmRevision, monad_revision> rev_) noexcept
        {
            if (std::holds_alternative<EvmRevision>(rev_)) {
                auto rev = std::get<EvmRevision>(rev_);
                SWITCH_EVM_TRAITS(
                    VMFileTest::execute_and_compare_evm_rev, gas_limit, code);
            }
            else {
                auto rev = std::get<monad_revision>(rev_);
                SWITCH_MONAD_TRAITS(
                    VMFileTest::execute_and_compare_monad_rev, gas_limit, code);
            }
        }
    };
}

TYPED_TEST_SUITE(
    VMTraitsTest, ::detail::MonadEvmRevisionTypes,
    ::detail::RevisionTestNameGenerator);
