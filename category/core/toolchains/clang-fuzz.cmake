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

# ASAN + UBSAN + fuzzing instrumentation on the minimum ISA target (gcc-avx2.cmake)
include(${CMAKE_CURRENT_LIST_DIR}/gcc-avx2.cmake)
string(APPEND CMAKE_C_FLAGS_INIT " -fsanitize=address -fsanitize=undefined -fno-sanitize-recover=undefined -fsanitize-address-use-after-scope -fno-omit-frame-pointer -g -DFUZZING_BUILD_MODE_UNSAFE_FOR_PRODUCTION -UNDEBUG -fsanitize-coverage=inline-8bit-counters -fsanitize-coverage=trace-cmp -fsanitize-coverage=pc-table")
string(APPEND CMAKE_CXX_FLAGS_INIT " -fsanitize=address -fsanitize=undefined -fno-sanitize-recover=undefined -fsanitize-address-use-after-scope -fno-omit-frame-pointer -g -DFUZZING_BUILD_MODE_UNSAFE_FOR_PRODUCTION -UNDEBUG -fsanitize-coverage=inline-8bit-counters -fsanitize-coverage=trace-cmp -fsanitize-coverage=pc-table")
#set(CMAKE_EXE_LINKER_FLAGS_INIT "-fuse-ld=lld")

# The build type's flags come after these on the command line, so the
# -DNDEBUG in Release and RelWithDebInfo would override -UNDEBUG and compile
# assert and MONAD_DEBUG_ASSERT out of the fuzzers. Keep their optimisation
# without it.
set(CMAKE_C_FLAGS_RELEASE "-O3" CACHE STRING "")
set(CMAKE_CXX_FLAGS_RELEASE "-O3" CACHE STRING "")
set(CMAKE_C_FLAGS_RELWITHDEBINFO "-O2 -g" CACHE STRING "")
set(CMAKE_CXX_FLAGS_RELWITHDEBINFO "-O2 -g" CACHE STRING "")

set(MONAD_HARDENING OFF CACHE BOOL "")
