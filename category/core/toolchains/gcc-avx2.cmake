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

# x86-64-v3 + ADX (Broadwell/Zen1) toolchain: the minimum supported ISA, for CPUs without
# the Zen4-class AVX-512 extensions. Where the hardware supports it,
# gcc-avx512.cmake is highly recommended: cryptography is substantially faster.
set(CMAKE_ASM_FLAGS_INIT "-march=x86-64-v3 -madx")
set(CMAKE_C_FLAGS_INIT "-march=x86-64-v3 -madx")
set(CMAKE_CXX_FLAGS_INIT "-march=x86-64-v3 -madx")
