# Local Monad fixture rebuild

These scripts reconstruct the documented Phase 1 semantics at Monad commit
`3e01251d5df91144c1a8cd282bc3a53a44ed394a`. They do not claim to recover the
lost build manifest or exact historical ELF. A different ELF requires a freshly
derived program key and an explicit new registration.

Run under Linux/WSL. The root scheduler runs builds and proofs sequentially;
do not launch a second heavy job while another is active. Keep the work directory
outside Git repositories and preserve it privately: corpus manifests include
unblinded state roots. The seeds are public synthetic test values, not deployment
secrets. Commands and environment overrides are recorded per stage.

```bash
tools=/absolute/path/to/versioned/rebuild-tools
source=/root/zisk-wrapper-rebuild-2026-12-03/src/monad
work=/root/zisk-wrapper-rebuild-2026-12-03/phase1/monad-l2-fixture
dma=/root/zisk-wrapper-rebuild-2026-12-03/dma

python3 "$tools/monad_fixture.py" native --source "$source" --work "$work" --jobs 2
python3 "$tools/monad_fixture.py" finalize-native --work "$work"

bash "$tools/monad_fixture_dma.sh" fetch "$dma" "$source" 2
bash "$tools/monad_fixture_dma.sh" prepare "$dma" "$source" 2
bash "$tools/monad_fixture_dma.sh" build "$dma" "$source" 2

python3 "$tools/monad_fixture.py" guest --source "$source" --work "$work" \
  --toolchain "$dma/zisk-dma-gcc-15.2.0" --cargo-zisk /absolute/pinned/cargo-zisk \
  --rust-toolchain zisk-wrapper-4.0.0 --jobs 2
python3 "$tools/monad_fixture.py" emulate --work "$work" --ziskemu /absolute/pinned/ziskemu
```

The native helper produces `fixture-keys.json`; the compiled corpus generator
independently reproduces its public key and Poseidon2 salt commitment. The runner
checks the three-transaction spoke block 2, constructs the 209-byte statement
from its manifest, and compares native execution exactly. Emulation must match
that statement plus 47 zero bytes; exit status alone is insufficient.

The native CMake configuration uses GCC15, Release, the repository's AVX2
toolchain, MONAD_FOUR, chain1, spoke0x1001, pending slot1, ECDH-Poseidon2, and
Poseidon2 application/trie/signature hashes. Guest configuration adds the recorded
DMA and wide-memory switches and keeps the remaining pinned defaults explicit.
An external CMake include demotes `unused-function` only in `execute_witness.cpp`.
The source checkout remains unchanged.

`finalize-native` copies the corpus generator and native runner into `bin/`, saves
the compile commands/cache and helper inputs, and hashes them with the deployment
record. The portable private bundle may then omit `native-build/` objects.

The GCC14 DMA patch fails on pristine GCC15 in three files. The forward-port helper
checks exact GCC15 contexts, retains the original helper bodies and six DMA
instruction definitions, and emits the complete patch and source hashes. If an
earlier `prepare` attempt partially applied the original patches, run the
`forward-port` stage instead: it preserves the failed files, restores only the
five affected source files from the authenticated archive, and applies the same
transformation. It does not delete a source or build tree.

The GCC archive digest comes from the [primary release checksum](https://gcc.gnu.org/ftp/gcc/releases/gcc-15.2.0/sha512.sum).
The xPack archive and digest follow the maintainer's
[binary package metadata](https://github.com/xpack-dev-tools/riscv-none-elf-gcc-xpack/blob/xpack/package.json).
The digests are embedded in the runner, so subsequent changes to those pages do
not alter accepted downloads. The DMA compiler uses the available GCC15 host;
the lost build used GCC13, so binary identity is not assumed.

The guest runner uses the pinned CLI's `--toolchain-name` override. It fetches with
`--locked`, builds offline, checks that Cargo.lock stays unchanged, and supplies
target-only bindgen include paths and `stdint.h`. The selected Rust toolchain
must report Rust1.94.0-dev and LLVM21.1.8, matching the recorded ZisK4.0.0 archive.
