# Copyright (C) 2025 Category Labs, Inc.
#
# This program is free software: you can redistribute it and/or modify
# it under the terms of the GNU General Public License as published by
# the Free Software Foundation, either version 3 of the License, or
# (at your option) any later version.
#
# This program is distributed in the hope that it will be useful,
# but WITHOUT ANY WARRANTY; without even the implied warranty of
# MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
# GNU General Public License for more details.
#
# You should have received a copy of the GNU General Public License
# along with this program.  If not, see <http://www.gnu.org/licenses/>.

project(monad_rpc)

add_library(
  monad_rpc
  OBJECT
  # rpc
  "chain_context_buffer.cpp"
  "chain_context_buffer.hpp"
  "eth_simulate_block_hash_buffer.cpp"
  "eth_simulate_block_hash_buffer.hpp"
  "lazy_block_hash.cpp" 
  "lazy_block_hash.hpp"
  "monad_executor.cpp" 
  "monad_executor.h"
  "null_db.cpp"
  "null_db.hpp"
  "overrides.cpp" 
  "overrides.h" 
  "overrides.hpp"
  "simulate_call_tracer.cpp"
  "simulate_call_tracer.hpp"
  "simulate_chain.cpp"
  "simulate_chain.hpp"
  "simulation_error.cpp"
  "simulation_error.hpp"
  # rpc/utils
  "utils/response_size.hpp"
  "utils/response_size.cpp"
  )

target_include_directories(monad_rpc PUBLIC ${CATEGORY_MAIN_DIR})

monad_compile_options(monad_rpc)
target_link_libraries(monad_rpc PRIVATE monad_execution_native)

monad_add_test_folder(".")
