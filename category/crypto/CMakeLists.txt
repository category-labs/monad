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

# Hash and signature primitives, with no dependency on monad_core. monad_core
# links this library for monad_keccak256(), which its category/core/keccak.hpp
# wraps to return a monad_hash256.

add_library(monad_crypto STATIC)

monad_compile_options(monad_crypto)

target_sources(monad_crypto PRIVATE
  "hash256.h"
  "keccak.c"
  "keccak.h"
  "sha256.cpp"
  "sha256.hpp"
  "slh_dsa.cpp"
  "slh_dsa.hpp")

target_include_directories(monad_crypto PUBLIC "${CATEGORY_MAIN_DIR}")

# keccak256() is a thin wrapper over OpenSSL's SHA3 core: hand-written AVX2 /
# AVX-512 assembly, so x86-64 is the only supported host architecture.
if(NOT ${CMAKE_SYSTEM_PROCESSOR} MATCHES "x86_64")
  message(FATAL_ERROR "monad_crypto requires x86-64: keccak256() has no "
                      "implementation for ${CMAKE_SYSTEM_PROCESSOR}")
endif()
target_include_directories(monad_crypto PRIVATE "${THIRD_PARTY_DIR}/openssl")
target_sources(monad_crypto PRIVATE "keccak_impl.S")

# Precompiles vendored from silkpre: SHA-256, RIPEMD-160, BLAKE2F, ECRECOVER,
# and bn128 bn_add, bn_mul, snarkv.
# The sources stay under third_party/ with their LICENSE and NOTICE
set(SILKPRE_VENDOR_DIR "${THIRD_PARTY_DIR}/silkpre_vendor/src")

target_sources(monad_crypto PRIVATE
  "${SILKPRE_VENDOR_DIR}/category/crypto/silkpre_vendor/blake2b.c"
  "${SILKPRE_VENDOR_DIR}/category/crypto/silkpre_vendor/blake2b.h"
  "${SILKPRE_VENDOR_DIR}/category/crypto/silkpre_vendor/bn128.cpp"
  "${SILKPRE_VENDOR_DIR}/category/crypto/silkpre_vendor/bn128.hpp"
  "${SILKPRE_VENDOR_DIR}/category/crypto/silkpre_vendor/ecdsa.c"
  "${SILKPRE_VENDOR_DIR}/category/crypto/silkpre_vendor/ecdsa.h"
  "${SILKPRE_VENDOR_DIR}/category/crypto/silkpre_vendor/rmd160.c"
  "${SILKPRE_VENDOR_DIR}/category/crypto/silkpre_vendor/rmd160.h"
  "${SILKPRE_VENDOR_DIR}/category/crypto/silkpre_vendor/sha256.c"
  "${SILKPRE_VENDOR_DIR}/category/crypto/silkpre_vendor/sha256.h")

target_include_directories(monad_crypto PUBLIC "${SILKPRE_VENDOR_DIR}")

# ecdsa needs libsecp256k1 and bn128 needs libff
target_link_libraries(monad_crypto PUBLIC secp256k1 PUBLIC ff)

# Silence the warnings the vendored sources legitimately trip on; the upstream
# silkpre build doesn't enforce them.
set_source_files_properties(
  "${SILKPRE_VENDOR_DIR}/category/crypto/silkpre_vendor/blake2b.c"
  "${SILKPRE_VENDOR_DIR}/category/crypto/silkpre_vendor/ecdsa.c"
  "${SILKPRE_VENDOR_DIR}/category/crypto/silkpre_vendor/rmd160.c"
  "${SILKPRE_VENDOR_DIR}/category/crypto/silkpre_vendor/sha256.c"
  "${SILKPRE_VENDOR_DIR}/category/crypto/silkpre_vendor/bn128.cpp"
  TARGET_DIRECTORY monad_crypto
  PROPERTIES COMPILE_OPTIONS "-Wno-conversion;-Wno-sign-conversion")

if(NOT CMAKE_CROSSCOMPILING)
  monad_add_test_folder("${CMAKE_CURRENT_SOURCE_DIR}")
endif()

# The flexible authentication signature verifier: ML-DSA-65 through aws-lc and
# SLH-DSA-SHA2-128s through slh_dsa. An object library, so that monad_execution
# always carries its C API, which Rust calls through monad-flex-auth.
add_library(monad_flex_auth OBJECT)

monad_compile_options(monad_flex_auth)

target_sources(monad_flex_auth PRIVATE
  "flex_auth.cpp"
  "flex_auth.h"
  "ml_dsa.cpp"
  "ml_dsa.hpp")

# ML-DSA verification calls aws-lc's ML-DSA entry points, which its FIPS module
# declares outside the public include directory
target_include_directories(
  monad_flex_auth SYSTEM PRIVATE "${THIRD_PARTY_DIR}/aws-lc/crypto/fipsmodule/ml_dsa")
target_link_libraries(monad_flex_auth PUBLIC monad_crypto PRIVATE aws_lc::crypto)

add_subdirectory("bench")
