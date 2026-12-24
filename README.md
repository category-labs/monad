# Monad Execution

## Overview

This repository contains the execution component of a Monad node. It
handles the transaction processing for new blocks, and keeps track of
the state of the blockchain. Consequently, this repository contains
the source code for Category Labs' custom
[EVM implementation](https://docs.monad.xyz/monad-arch/execution/native-compilation),
its [database implementation](https://docs.monad.xyz/monad-arch/execution/monaddb),
and the high-level [transaction scheduling](https://docs.monad.xyz/monad-arch/execution/parallel-execution).
The other main repository is [monad-bft](https://github.com/category-labs/monad-bft),
which contains the source code for the consensus component.

## Building the source code

### Package requirements

Execution has two kinds of dependencies on third-party libraries:

1. **Self-managed**: execution's CMake build system will checkout most of
   its third-party dependencies as git submodules, and build them as part
   of its own build process, as CMake subprojects; this will happen
   automatically during the build, but you must run:

   ```shell
   git submodule update --init --recursive
   ```

   after checking out this repository. To also run Ethereum spec tests,
   `execution-benchmarks`, or `MONAD_COMPILER_TESTING`, check out the skipped
   test submodules explicitly (and re-run these commands when their pinned
   commits change):

   ```shell
   git submodule update --init --checkout third_party/ethereum-tests
   git submodule update --init --checkout third_party/monad-execution-specs
   git -C third_party/monad-execution-specs submodule update --init third_party/evmc
   ```

2. **System**: some dependencies are expected to already be part of the
   system in a default location, i.e., they are expected to come from the
   system's package manager. The primary development platform is Ubuntu.
   The scripts `scripts/ubuntu-build/install-tools.sh`,
   `scripts/ubuntu-build/install-deps.sh`, and
   `scripts/ubuntu-build/install-boost.sh` install all required system
   packages. On an Ubuntu host, first run `sudo apt-get update`, then run
   these scripts with elevated privileges (for example, via `sudo`, or as
   root). Configuring with `MONAD_COMPILER_TESTING` also needs `opam` and
   the `monad-spec` opam switch that `scripts/ubuntu-build/install-ocaml.sh`
   creates; run that script as yourself, not as root.

### Minimum development tool requirements

- gcc-15 or clang-19
- CMake 3.30
- Even when using clang, the only standard library supported is libstdc++;
  libc++ may work but it is not a tested platform

### CPU compilation requirements

As explained in the [hardware requirements](https://docs.monad.xyz/monad-arch/hardware-requirements),
a Monad node requires a relatively recent CPU. Execution explicitly
requires this to compile: it needs to emit machine code that is only
supported on recent CPU models, for fast cryptographic operations.

There are two supported ISA targets, each with a toolchain file in
`category/core/toolchains/`. The Zen 4-class AVX-512 target is the default
and is highly recommended for running a node; the AVX2 (x86-64-v3 + ADX) target is
the minimum, for CPUs that lack those AVX-512 extensions.

The monad daemon and the RPC library check at startup that the CPU supports every
instruction set extension the build uses, and abort with a list of any that are missing.

#### AVX-512 (default, highly recommended)

This target is the AVX-512 feature set of AMD Zen 4 and later (and of Intel
Ice Lake-SP and later server parts). It makes cryptographic operations,
especially post-quantum cryptography, substantially faster. Plain
[x86-64-v4](https://en.wikipedia.org/wiki/X86-64#Microarchitecture_levels),
i.e., Skylake-X AVX-512, does not qualify: it lacks the extensions that make
AVX-512 useful for cryptography, so use the AVX2 target on such CPUs. The
flags for this target are:

```
-march=x86-64-v4 -mtune=znver4 -madx -maes -mpclmul -msha -mvaes \
-mvpclmulqdq -mgfni -mavx512ifma -mavx512vbmi -mavx512vbmi2 -mavx512vnni \
-mavx512bitalg -mavx512vpopcntdq
```

These enable ADX and BMI2 (multi-precision carry chains), SHA-NI (SHA-256),
AES-NI, VAES, PCLMULQDQ and VPCLMULQDQ (carry-less multiplication), GFNI,
and the AVX-512 IFMA (52-bit integer multiply-add for field arithmetic),
VBMI, VBMI2, VNNI, BITALG and VPOPCNTDQ extensions. The toolchain file
`category/core/toolchains/gcc-avx512.cmake` sets exactly these flags.
You can check a machine with (no output means it qualifies):

```shell
for f in bmi2 adx aes pclmulqdq sha_ni vaes vpclmulqdq gfni \
         avx512f avx512bw avx512cd avx512dq avx512vl avx512ifma avx512vbmi \
         avx512_vbmi2 avx512_vnni avx512_bitalg avx512_vpopcntdq; do
  grep -qw "$f" /proc/cpuinfo || echo "missing: $f"
done
```

#### AVX2 (x86-64-v3 + ADX, minimum)

The minimum ISA support corresponds to the
[x86-64-v3](https://en.wikipedia.org/wiki/X86-64#Microarchitecture_levels)
feature level, plus additionally requiring the ADX instruction set. The first
AMD and Intel CPUs to support these features were Zen 1 and Broadwell, respectively.

The GCC flags for this target are `-march=x86-64-v3 -madx`, and the toolchain file
`category/core/toolchains/gcc-avx2.cmake` uses these flags.

A binary built for this target runs on more CPUs, including those without
AVX-512, but its cryptographic operations are slower than with the AVX-512
target. The sanitizer and fuzzing toolchains, CI, and the execution docker
build also use these flags, because it maximizes the number of systems
the resulting binary can run on (GitHub-hosted runners do not guarantee the
AVX-512 extensions above).

You can check if the machine satisfies these conditions using `systemd-analyze`
(systemd 248 or later); it will print "Conditions succeeded." if all instruction
sets are available

```shell
systemd-analyze condition $(printf 'ConditionCPUFeature=%s ' \
   cx16 lahf_lm popcnt pni ssse3 sse4_1 sse4_2 avx avx2 bmi1 bmi2 f16c fma3 movbe osxsave abm adx)
```

#### Building for the local machine only

If you are only running locally (i.e., the binary does not need to run
anywhere else) you may use `-march=native` instead of either target.

### Compiling the execution code

First, change your working directory to the root directory of the execution
git repository root and then run:

```shell
CC=gcc-15 CXX=g++-15 CMAKE_TOOLCHAIN_FILE=category/core/toolchains/gcc-avx512.cmake \
./scripts/configure.sh && ./scripts/build.sh
```

The above command will do several things:

- Use gcc-15 instead of the system's default compiler

- Emit machine code for the default Zen 4-class AVX-512 ISA, via the
  toolchain file `category/core/toolchains/gcc-avx512.cmake`; the toolchain
  file sets the flags listed above for C, C++, and assembly sources.

- Run CMake, and generate a [ninja](https://ninja-build.org/) build
  system in the `<path-to-execution-repo>/build` directory with
  the [`CMAKE_BUILD_TYPE`](https://cmake.org/cmake/help/latest/variable/CMAKE_BUILD_TYPE.html)
  set to `RelWithDebInfo` by default

- Build the CMake `all` target, which builds everything

The compiler is selected via the `CC`/`CXX` environment variables, which
CMake reads at configuration time.  The CPU target is set via the toolchain
file, passed through the `CMAKE_TOOLCHAIN_FILE` environment variable.  If
you want debug binaries instead, you can also pass `CMAKE_BUILD_TYPE=Debug`
via the environment.

To build for the AVX2 (x86-64-v3 + ADX) target instead, for example on a CPU
without the Zen 4-class AVX-512 extensions, select the `gcc-avx2.cmake`
toolchain file:

```shell
CC=gcc-15 CXX=g++-15 CMAKE_TOOLCHAIN_FILE=category/core/toolchains/gcc-avx2.cmake \
./scripts/configure.sh && ./scripts/build.sh
```

When finished, this will build all of the execution binaries. The main one is
the execution daemon, `build/cmd/monad`. This binary can provide block
execution services for different EVM-compatible blockchains:

- When used as part of a Monad blockchain node, it behaves as the block
  execution service for the Category Labs consensus daemon (for details, see
  [here](docs/overview.md#how-is-execution-used)); when running in this mode,
  Monad EVM extensions (e.g., Monad-style staking) are enabled

- It can also replay the history of other EVM-compatible blockchains, by
  executing their historical blocks as inputs; a common developer workflow
  (and a good full system test) is to replay the history of the original
  Ethereum mainnet and verify that the computed Merkle roots match after
  each block

You can also run the full test suite in parallel with:

```
CTEST_PARALLEL_LEVEL=$(nproc) ctest
```

## Compiling zkVM binary

To compile monad as a guest program for a zkVM (currently ZisK), we need to use a riscv64 cross-compiler that includes newlib. The cmake build extracts only the needed libc objects (setjmp/longjmp) from the unmodified newlib; malloc and syscalls are weakly linked by the zkVM frameworks.

The toolchain is provided by nix, which is what CI uses. Flakes must be
enabled; see [nix/zisk/README.md](nix/zisk/README.md).

```shell
nix build .#riscv64-none-elf-toolchain
```

A [riscv-gnu-toolchain](https://github.com/riscv-collab/riscv-gnu-toolchain) build also works if you already have one; pass whichever prefix you have as `RISCV_TOOLCHAIN_DIR`.

```shell
cmake -B build-zkvm -S zkvm/guest \
   -DCMAKE_TOOLCHAIN_FILE=$PWD/category/core/toolchains/riscv64-elf.cmake \
   -DRISCV_TOOLCHAIN_DIR="path/to/riscv_gcc" \
   -DCMAKE_BUILD_TYPE=Release -GNinja
```

We can then build the static library:

```shell
cmake --build build-zkvm --target monad-zkvm --parallel
```

## A tour of execution

To understand how the source code is organized, you should start by reading
the execution [developer overview](docs/overview.md), which explains how
execution and consensus fit together, and where in the source tree you can
find different pieces of functionality.
