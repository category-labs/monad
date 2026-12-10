# Copyright (C) 2025-26 Category Labs, Inc.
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

# benchmark flexible authentication signature verification
add_executable(flex_auth_bench "flex_auth_bench.cpp")
monad_compile_options(flex_auth_bench)
target_compile_definitions(
  flex_auth_bench PRIVATE TEST_DATA_DIR="${PROJECT_SOURCE_DIR}/test/data")
target_link_libraries(flex_auth_bench PRIVATE monad_execution)
