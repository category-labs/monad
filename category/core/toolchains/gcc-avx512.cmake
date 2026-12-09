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

# Setup for Zen4/Zen5 systems: the default, and highly recommended, node ISA.
#
# x86-64-v4 alone is Skylake-X AVX-512 (F/CD/BW/DQ/VL), which lacks the
# extensions that make AVX-512 useful for cryptography. We additionally
# enable the Zen4 / Ice Lake-SP feature set: ADX and BMI2 for bignum
# carry chains, SHA-NI, AES-NI/VAES, PCLMUL/VPCLMULQDQ, GFNI, and
# AVX-512 IFMA/VBMI/VBMI2/VNNI/BITALG/VPOPCNTDQ.
set(MONAD_ISA_FLAGS
    "-march=x86-64-v4 -mtune=znver4 -madx -maes -mpclmul -msha -mvaes \
-mvpclmulqdq -mgfni -mavx512ifma -mavx512vbmi -mavx512vbmi2 -mavx512vnni \
-mavx512bitalg -mavx512vpopcntdq")
set(CMAKE_ASM_FLAGS_INIT "${MONAD_ISA_FLAGS}")
set(CMAKE_C_FLAGS_INIT "${MONAD_ISA_FLAGS}")
set(CMAKE_CXX_FLAGS_INIT "${MONAD_ISA_FLAGS}")
