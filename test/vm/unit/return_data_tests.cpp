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

#include <test/vm/utils/return_data_scenarios.hpp>

#include <gtest/gtest.h>

using namespace monad::vm;
using namespace monad::vm::compiler;

TEST(ReturnData, nested_identity_calls_preserve_copied_outputs)
{
    for (auto const relay_exit : {RETURN, REVERT}) {
        SCOPED_TRACE(relay_exit);
        VM vm{VM::InterpreterOnly};
        EXPECT_TRUE(test::return_data::check_nested_outputs(
            vm, true, RETURN, relay_exit));
    }
}

TEST(ReturnData, nested_return_and_revert_preserve_copied_outputs)
{
    for (auto const leaf_exit : {RETURN, REVERT}) {
        for (auto const relay_exit : {RETURN, REVERT}) {
            SCOPED_TRACE(
                testing::Message()
                << "leaf " << leaf_exit << ", relay " << relay_exit);
            VM vm{VM::InterpreterOnly};
            EXPECT_TRUE(test::return_data::check_nested_outputs(
                vm, false, leaf_exit, relay_exit));
        }
    }
}

TEST(ReturnData, nested_create_and_create2_preserve_copied_outputs)
{
    for (auto const create_opcode : {CREATE, CREATE2}) {
        for (auto const init_exit : {RETURN, REVERT}) {
            SCOPED_TRACE(
                testing::Message()
                << "create " << create_opcode << ", init exit " << init_exit);
            VM vm{VM::InterpreterOnly};
            EXPECT_TRUE(test::return_data::check_create_outputs(
                vm, create_opcode, init_exit));
        }
    }
}

TEST(ReturnData, sequential_results_are_copied_before_next_execution)
{
    VM vm{VM::InterpreterOnly};
    EXPECT_TRUE(test::return_data::check_sequential_result_copies(vm));
}

TEST(ReturnData, output_growth_and_zero_fill_preserve_previous_copies)
{
    for (auto const exit_opcode : {RETURN, REVERT}) {
        SCOPED_TRACE(exit_opcode);
        VM vm{VM::InterpreterOnly};
        EXPECT_TRUE(
            test::return_data::check_return_output_growth(vm, exit_opcode));
    }
}

TEST(
    ReturnData, alternating_identity_and_contract_outputs_cover_size_boundaries)
{
    for (auto const exit_opcode : {RETURN, REVERT}) {
        SCOPED_TRACE(exit_opcode);
        VM vm{VM::InterpreterOnly};
        EXPECT_TRUE(
            test::return_data::check_mixed_output_sizes(vm, exit_opcode));
    }
}

TEST(ReturnData, empty_and_failed_outputs_have_no_buffer)
{
    VM vm{VM::InterpreterOnly};
    EXPECT_TRUE(test::return_data::check_empty_and_failed_outputs(vm));
}
