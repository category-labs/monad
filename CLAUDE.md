# monad (C++) Development Guide

## Quick Reference

```bash
# Configure (default GCC 15, RelWithDebInfo, Zen4 AVX-512)
CC=gcc-15 CXX=g++-15 cmake -G Ninja -B build \
  -DCMAKE_TOOLCHAIN_FILE=category/core/toolchains/gcc-avx512.cmake \
  -DCMAKE_EXPORT_COMPILE_COMMANDS:BOOL=TRUE \
  -DCMAKE_BUILD_TYPE=RelWithDebInfo

# Build
cmake --build build --parallel

# Test
ctest --test-dir build --output-on-failure --timeout 500 --parallel
pytest-3 category/core/monad/tests/

# Format
scripts/apply-clang-format.sh

# Lint (requires Clang+Debug build with MONAD_COMPILER_TESTING — use /lint skill)
scripts/check-clang-tidy.sh -p build
python3 scripts/check-trait-instantiations.py
```

Use `/build`, `/test`, `/lint`, `/format`, `/fuzz` skills for full options (sanitizers, Clang, specific targets, etc.).

### Toolchain files (`category/core/toolchains/`)

| Toolchain | Compiler | Flags |
|-----------|----------|-------|
| `gcc-avx512.cmake` | GCC or Clang | Zen4 AVX-512: `-march=x86-64-v4 -mtune=znver4` + ADX/AES/PCLMUL/SHA/VAES/VPCLMULQDQ/GFNI + AVX512 IFMA/VBMI/VBMI2/VNNI/BITALG/VPOPCNTDQ (default; highly recommended for nodes) |
| `gcc-avx2.cmake` | GCC or Clang | `-march=x86-64-v3 -madx` (x86-64-v3 + ADX, Broadwell/Zen1); minimum supported ISA, for CPUs without Zen4-class AVX-512 (slower crypto) |
| `gcc-avx2-ci.cmake` | GCC or Clang | `gcc-avx2` with line tables only (`-g1`); used by CI |
| `gcc-asan.cmake` | GCC or Clang | `gcc-avx2` + ASAN + UBSAN. **Breaks VM interpreter under GCC** (must-tail incompatibility) |
| `gcc-tsan.cmake` | GCC only | `gcc-avx2` + TSAN |
| `clang-tsan.cmake` | Clang only | `gcc-avx2` + TSAN |
| `clang-fuzz.cmake` | Clang only | `gcc-avx2` + ASAN + UBSAN + fuzzing instrumentation |

x86-64-v3 + ADX is the floor for every build, whatever the toolchain: the VM's native compiler emits AVX2/BMI2/LZCNT/MOVBE, and `cmake/blst.cmake` always builds blst's ADX assembly. `require_cpu_features()` (`category/core/cpu_features.hpp`) enforces that floor, plus every extension the build flags enable, at startup of the `monad` daemon and in `monad_executor_create` (RPC), so an unsupported CPU fails immediately instead of with a SIGILL on the first transaction that reaches such code. Call it first in any new binary that executes transactions, and add any ISA extension that new code uses without runtime dispatch to its list.

## PR Conventions

- **Single-commit PRs** unless there are very distinct changes (e.g. a lint fix followed by a feature). Squash/rebase before merging.
- **Rebase on main** — no merge commits. Use `git rebase origin/main` before pushing.
- Before creating a PR, ensure these checks pass:
  1. **Formatting** (`/format`): `clang-format-19` on all source files
  2. **Linting** (`/lint`): clang-tidy with const-correctness plugin, and trait instantiation checks
  3. **Tests** (`/test`): ctest unit tests and pytest

## Traits and Explicit Instantiation

All execution code is templated on a `Traits` parameter that encodes the chain revision at compile time. This is the central abstraction for supporting both standard Ethereum revisions and Monad-specific revisions without runtime branching.

### Trait types

There are two trait families, defined in `category/vm/evm/traits.hpp`:

- **`EvmTraits<EvmRevision>`** — one per EVM fork (EvmRevision::Berlin through EvmRevision::Bogota, 9 total)
- **`MonadTraits<monad_revision>`** — one per Monad revision (MONAD_ZERO through MONAD_NEXT_BOGOTA, 14 total)

Both satisfy the `Traits` concept, which exposes `consteval` methods for:
- `evm_rev()` — the underlying EVM revision (MonadTraits maps to an EVM rev, e.g. MONAD_FOUR+ maps to EvmRevision::Prague)
- Feature flags like `eip_7702_active()`, `eip_4844_active()`, `mip_3_active()`
- Constants like `cold_account_cost()`, `max_code_size()`

Because all methods are `consteval`, `if constexpr` on trait queries is zero-cost — dead branches are eliminated at compile time.

### How dispatch works

Runtime revision values are mapped to the correct template instantiation via switch macros in `category/vm/evm/switch_traits.hpp`:

```cpp
// At a call site that has a runtime EvmRevision:
SWITCH_EVM_TRAITS(execute_transaction, chain, tx, header, ...);

// At a call site that has a runtime monad_revision:
SWITCH_MONAD_TRAITS(execute_transaction, chain, tx, header, ...);
```

Each expands to a switch statement that calls `execute_transaction<EvmTraits<EvmRevision::Osaka>>(...)`, `execute_transaction<EvmTraits<EvmRevision::Prague>>(...)`, etc.

### Explicit instantiation macros

Templates must be explicitly instantiated in `.cpp` files using macros from `category/vm/evm/explicit_traits.hpp`:

| Macro | What it instantiates | Revisions |
|-------|---------------------|-----------|
| `EXPLICIT_EVM_TRAITS(f)` | Free function `f` | 9 EVM revisions |
| `EXPLICIT_MONAD_TRAITS(f)` | Free function `f` | 14 Monad revisions |
| `EXPLICIT_TRAITS(f)` | Free function `f` | All 23 |
| `EXPLICIT_EVM_TRAITS_CLASS(c)` | Class template `c` | 9 EVM revisions |
| `EXPLICIT_MONAD_TRAITS_CLASS(c)` | Class template `c` | 14 Monad revisions |
| `EXPLICIT_MONAD_TRAITS_STRUCT(c)` | Struct template `c` | 14 Monad revisions |
| `EXPLICIT_TRAITS_CLASS(c)` | Class template `c` | All 23 |
| `EXPLICIT_EVM_TRAITS_MEMBER(f)` | Member function `f` | 9 EVM revisions |
| `EXPLICIT_MONAD_TRAITS_MEMBER(f)` | Member function `f` | 14 Monad revisions |
| `EXPLICIT_TRAITS_MEMBER(f)` | Member function `f` | All 23 |

**Rules:**
- Instantiation macros go in `.cpp` files only, never in headers.
- A function/class must not be instantiated by the same macro in multiple translation units. Using `EXPLICIT_EVM_TRAITS` in one TU and `EXPLICIT_MONAD_TRAITS` in another for the same function IS allowed — that's the ethereum/monad split pattern. The `check-trait-instantiations.py` lint enforces this.
- Choose the narrowest macro: use `EXPLICIT_EVM_TRAITS` for EVM-only code, `EXPLICIT_MONAD_TRAITS` for Monad-only code, `EXPLICIT_TRAITS` only when the same implementation serves both.

### The ethereum/ vs monad/ convention

The `category/execution/` tree is split into `ethereum/` and `monad/` subdirectories. The key convention:

**Do not branch on `is_monad_trait_v` vs `is_evm_trait_v` inside `ethereum/` code.** Instead, use the trait system to dispatch different behavior via separate instantiations.

The pattern is:
1. **Declare** the function template in `ethereum/` with a `Traits` parameter
2. **Provide a default implementation** in `ethereum/*.cpp`, instantiated with `EXPLICIT_EVM_TRAITS`
3. **Provide the Monad override** in `monad/*.cpp`, instantiated with `EXPLICIT_MONAD_TRAITS`

Example — `revert_transaction`:

```cpp
// ethereum/reserve_balance.cpp — EVM default: no-op
template <Traits traits>
bool revert_transaction(Address const &, Transaction const &,
    uint256_t const &, uint64_t, State &, ChainContext<traits> const &) {
    return false;
}
EXPLICIT_EVM_TRAITS(revert_transaction);

// monad/reserve_balance.cpp — Monad override: real implementation
template <Traits traits>
bool revert_transaction(Address const &sender, Transaction const &tx,
    uint256_t const &base_fee_per_gas, uint64_t i, State &state,
    ChainContext<traits> const &ctx) {
    // ... actual reserve balance revert logic ...
}
EXPLICIT_MONAD_TRAITS(revert_transaction);
```

The linker picks the right instantiation — EVM callers get the no-op, Monad callers get the real implementation. No `if constexpr (is_monad_trait_v<traits>)` needed in the shared code.

**When branching IS acceptable:**
- Using `if constexpr` on **feature flags** like `traits::eip_7702_active()` or `traits::evm_rev() >= EvmRevision::Prague` is fine — these are per-revision decisions, not monad-vs-EVM decisions.
- Using `requires is_monad_trait_v<traits>` constraints on functions that only make sense for Monad (e.g. `can_sender_dip_into_reserve`) is fine — these aren't branches, they're compile-time constraints that prevent misuse.
- **Pragmatic exceptions** exist in `ethereum/` where the separate-instantiation pattern would be unwieldy — e.g. `if constexpr (is_monad_trait_v<traits>)` guards in `execute_transaction.cpp` (`init_reserve_balance_context(...)`), `execute_block_header.cpp` and `block_hash_history.cpp`. Prefer the split-instantiation pattern for new code, but a guarded call is acceptable when the alternative would be splitting an entire function just to add one Monad-specific line.

### ChainContext specialization

`ChainContext<traits>` is the main type that differs between EVM and Monad. It's forward-declared in `ethereum/chain/chain.hpp` and specialized via `requires` constraints:

- `ChainContext<T> requires is_evm_trait_v<T>` — empty struct (no extra context needed)
- `ChainContext<T> requires is_monad_trait_v<T>` — contains sender sets, authorities, etc. (defined in `monad/chain/monad_chain.hpp`)

Functions in `ethereum/` that take `ChainContext<traits> const &` work with both — for EVM traits it's an empty struct, for Monad traits it carries the Monad-specific data.

### Monad revisions

Defined in `category/vm/evm/monad/revision.h`:

| Revision | Underlying EVM | Notable changes |
|----------|---------------|-----------------|
| MONAD_ZERO–THREE | EvmRevision::Cancun | Base Monad; MONAD_TWO raises max code size to 128KB |
| MONAD_FOUR–EIGHT | EvmRevision::Prague | EIP-7951 active; larger initcode; Monad pricing v1 at MONAD_SEVEN |
| MONAD_NINE | EvmRevision::Osaka | MIP-3 and MIP-4 active |
| MONAD_TEN | EvmRevision::Osaka | MIP-8 (page-encoded storage) active |
| MONAD_NEXT | EvmRevision::Osaka | Future/development; MIP-7 active |
| MONAD_NEXT_AMSTERDAM | EvmRevision::Amsterdam | Sibling of MONAD_NEXT: MONAD_TEN plus Amsterdam |
| MONAD_NEXT_BOGOTA | EvmRevision::Bogota | Builds on MONAD_NEXT_AMSTERDAM: adds EIP-8141 frame transactions and Monad's adaptations (`mip_frame_tx_modifications_active()`) |

`MONAD_NEXT` and `MONAD_NEXT_AMSTERDAM` are independent siblings; `MONAD_NEXT_BOGOTA` builds on `MONAD_NEXT_AMSTERDAM`. Numeric order does not imply inclusion between `MONAD_NEXT*` revisions, so compare them only with `==`.

Key differences from EVM traits: EIP-4844 (blob gas) is always disabled, cold account/storage costs are higher (Monad pricing), and code size limits are larger (128KB code, 256KB initcode). See the [Monad changelog](https://docs.monad.xyz/developer-essentials/changelog) for user-facing details of each revision.

## Code Conventions

### Namespaces

Code outside `category/vm/` uses macros from `category/core/config.hpp` — do not write `namespace monad {` directly there (`category/vm/` opens `namespace monad::vm` directly):

```cpp
#include <category/core/config.hpp>

MONAD_NAMESPACE_BEGIN
// production code
MONAD_NAMESPACE_END

MONAD_ANONYMOUS_NAMESPACE_BEGIN
// file-local helpers
MONAD_ANONYMOUS_NAMESPACE_END
```

Test code uses `MONAD_TEST_NAMESPACE_BEGIN/END` (from `monad/test/config.hpp`), which nests under `monad::test`.

### Headers and includes

- Always `#pragma once` (not `#ifndef` guards)
- Include paths use the full `category/` prefix: `#include <category/core/hex.hpp>`
- Naming: `snake_case` for functions, `PascalCase` for types (some older code uses `snake_case` types), trailing `_` for private members

### East-const on parameter definitions

Function parameter *definitions* (parameter lists attached to a function body) take top-level `const` in east-const style: value parameters become `T const x`, pointer parameters become `T *const p` (the pointee qualifier is left untouched). This applies equally to out-of-line definitions in `.cpp` files and to in-header definitions of inline, `constexpr`, template, and member functions. Pure declarations — parameter lists ending in `;` with no body — are left untouched; the qualifier has no semantic effect on a declaration.

Carve-outs where the parameter stays non-const:

- References (`T &`, `T &&`).
- Unnamed parameters (including those replaced by a `/*comment*/` marker).
- Parameters mutated in the body or member initializer list.
- Move-only parameters consumed via `std::move(name)` — `const` would silently downgrade the move to a copy.
- Typedefs that hide pointers, notably `va_list` — adding `const` breaks `va_arg`/`va_copy` on implementations where `va_list` is an array type (see `category/core/format_err.c:33`).
- Lambda parameters.

### Comment hygiene after rebase, squash, or rename/removal

Stale comments are invisible to the author (you read your intent, not the text) and to diff-scoped reviewers and PR bots (most see only the diff; the Claude reviewer can grep the tree but has no git history). After squashing history, rebasing onto a new base, or renaming/removing any function, type, or field, run two sweeps before finalizing:

1. **Temporal-language sweep.** Grep changed comments (extended regex) for the temporal markers: `grep -nE 'Previously|Originally|No longer|The old|Now uses|Used to|previous (commit|version|approach)|initially was'`. Every hit must describe a *durable* contrast (e.g. this-branch-vs-`main` behavior) — not an intermediate state of your own branch, which doesn't exist in the final history and is meaningless to a future reader. Reword or delete.
2. **Dead-identifier sweep.** For every function/type/field named in a changed comment, confirm it still exists: `grep -rnw 'identifier' category/ test/`. Renames and removals leave stale references that the temporal-word grep won't catch. A comment naming a planned-but-unwired caller (`used by propose_block`) is the same defect — verify the caller actually exists and calls the code, or drop the claim.

Apply both sweeps proactively whenever history is rewritten or a symbol changes name — not only when asked.

## Adding Tests

Tests use Google Test. CMake helper functions are defined in root `CMakeLists.txt`:

| CMake function | Usage |
|---------------|-------|
| `monad_add_test(name source.cpp)` | Single test executable (auto-links GTest + `monad_execution`, includes custom main) |
| `monad_add_test_folder(dir/)` | Auto-discovers `test_*.cpp` and `*_test.cpp` in a directory, creates one executable per file |
| `monad_add_test_death(name FAIL_REGEX "..." SOURCES ...)` | Death test — passes if output matches regex |

New library/executable targets should call `monad_compile_options(target)` to apply the standard C++26 flags, warnings, and compile definitions. Most targets link against `monad_execution` — the aggregate library that bundles all of `category/`.

Test files live in two places:
- **Alongside source** in `category/` subdirectories (e.g., `category/core/hex_test.cpp`, `category/execution/ethereum/execute_message_test.cpp`)
- **In `test/`** for cross-cutting or suite-level tests (e.g., `test/ethereum_test/`, `test/vm/`)

Test data paths are available via generated header `test/test_resource_data.h`:
- `test_resource::test_data_dir` — `test/`
- `test_resource::vm_data_dir` — `test/vm/data/`
- `test_resource::build_dir` — build output directory

## Known Pitfalls

- **GCC + ASAN breaks the VM interpreter** — GCC's ASAN implementation is incompatible with the must-tail calling convention used by the interpreter. Use Clang for ASAN builds when working on VM code.
- **Submodules in worktrees** — Fresh clones and git worktrees need `git submodule update --init --recursive` before configuring.
- **Always use toolchain files** — Passing bare `-march=...` via `CFLAGS`/`CXXFLAGS` misses assembly sources (e.g., `keccak_impl.S`). Use `-DCMAKE_TOOLCHAIN_FILE=...` instead.
- **`MONAD_COMPILER_TESTING` needs the `monad-spec` opam switch** — create it with `scripts/ubuntu-build/install-ocaml.sh` (as yourself, not root), and re-run that when a spec bump changes `monad-spec.opam`.
