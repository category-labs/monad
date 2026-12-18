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

#include <category/core/config.hpp>
#include <category/core/cpu_features.hpp>

#include <cstdio>
#include <cstdlib>
#include <string>

// Disable AVX on the checker while preserving the build's feature macros.
// Otherwise GCC can use AVX-512 to zero the string before the first check.
#if defined(__x86_64__)
    #define MONAD_CPU_CHECK_TARGET [[gnu::target("no-avx")]]
#else
    #define MONAD_CPU_CHECK_TARGET
#endif

MONAD_ANONYMOUS_NAMESPACE_BEGIN

MONAD_CPU_CHECK_TARGET [[maybe_unused]] void note_if_missing(
    std::string &missing, char const *const name, bool const supported)
{
    if (!supported) {
        if (!missing.empty()) {
            missing += ' ';
        }
        missing += name;
    }
}

MONAD_ANONYMOUS_NAMESPACE_END

// __builtin_cpu_supports only accepts a string literal, hence a macro rather
// than a loop over a table of names.
#define MONAD_CHECK_CPU_FEATURE(name)                                          \
    note_if_missing(missing, name, __builtin_cpu_supports(name) != 0)

MONAD_NAMESPACE_BEGIN

MONAD_CPU_CHECK_TARGET std::string missing_cpu_features()
{
    std::string missing;
#if defined(__x86_64__)
    // Also works if called before the runtime's CPU detection constructor.
    __builtin_cpu_init();

    // x86-64-v3 + ADX is required whatever the compiler flags are: the VM's
    // native code generator emits AVX2, BMI2, LZCNT and MOVBE, and
    // cmake/blst.cmake always builds blst's ADX (adcx/adox) assembly. The
    // runtime sets x86-64-v3 only if every v2 and v3 feature is present and
    // the OS has enabled AVX state.
    MONAD_CHECK_CPU_FEATURE("x86-64-v3");
    MONAD_CHECK_CPU_FEATURE("adx");

    // Further extensions the compiler flags let the compiler emit anywhere in
    // the build: the gcc-avx512.cmake set, plus a few that -march=native can
    // enable.
    #if defined(__AVX512F__)
    MONAD_CHECK_CPU_FEATURE("avx512f");
    #endif
    #if defined(__AVX512CD__)
    MONAD_CHECK_CPU_FEATURE("avx512cd");
    #endif
    #if defined(__AVX512BW__)
    MONAD_CHECK_CPU_FEATURE("avx512bw");
    #endif
    #if defined(__AVX512DQ__)
    MONAD_CHECK_CPU_FEATURE("avx512dq");
    #endif
    #if defined(__AVX512VL__)
    MONAD_CHECK_CPU_FEATURE("avx512vl");
    #endif
    #if defined(__AVX512IFMA__)
    MONAD_CHECK_CPU_FEATURE("avx512ifma");
    #endif
    #if defined(__AVX512VBMI__)
    MONAD_CHECK_CPU_FEATURE("avx512vbmi");
    #endif
    #if defined(__AVX512VBMI2__)
    MONAD_CHECK_CPU_FEATURE("avx512vbmi2");
    #endif
    #if defined(__AVX512VNNI__)
    MONAD_CHECK_CPU_FEATURE("avx512vnni");
    #endif
    #if defined(__AVX512BITALG__)
    MONAD_CHECK_CPU_FEATURE("avx512bitalg");
    #endif
    #if defined(__AVX512VPOPCNTDQ__)
    MONAD_CHECK_CPU_FEATURE("avx512vpopcntdq");
    #endif
    #if defined(__AVX512BF16__)
    MONAD_CHECK_CPU_FEATURE("avx512bf16");
    #endif
    #if defined(__AVX512FP16__)
    MONAD_CHECK_CPU_FEATURE("avx512fp16");
    #endif
    #if defined(__AVXVNNI__)
    MONAD_CHECK_CPU_FEATURE("avxvnni");
    #endif
    #if defined(__AES__)
    MONAD_CHECK_CPU_FEATURE("aes");
    #endif
    #if defined(__PCLMUL__)
    MONAD_CHECK_CPU_FEATURE("pclmul");
    #endif
    #if defined(__SHA__)
    MONAD_CHECK_CPU_FEATURE("sha");
    #endif
    #if defined(__VAES__)
    MONAD_CHECK_CPU_FEATURE("vaes");
    #endif
    #if defined(__VPCLMULQDQ__)
    MONAD_CHECK_CPU_FEATURE("vpclmulqdq");
    #endif
    #if defined(__GFNI__)
    MONAD_CHECK_CPU_FEATURE("gfni");
    #endif
#endif
    return missing;
}

MONAD_CPU_CHECK_TARGET [[gnu::noinline]] void require_cpu_features()
{
    std::string const missing = missing_cpu_features();
    if (!missing.empty()) {
        // The normal abort path can use AVX while capturing a backtrace.
        std::fputs(
            "this CPU lacks x86 extensions that this build requires: ", stderr);
        std::fputs(missing.c_str(), stderr);
        std::fputs(
            " (see category/core/toolchains/ for the supported targets)\n",
            stderr);
        std::fflush(stderr);
        std::abort();
    }
}

MONAD_NAMESPACE_END
