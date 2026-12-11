# Recovery after Peach deletion

Inventory date: 2026-12-03. The wrapper source, design work, tests, and exported
measurement reports survive locally. The accepted Phase 1 generated bundle and
the historical full-size proof binaries have not been recovered. The user
confirmed that Peach's disk is gone and directed a rebuild. Those artifacts
must be regenerated; the project does not need to be reimplemented.

This assessment used local files and archive member lists only. It made no
remote connection and ran no build, proof, or benchmark.

## What survives

| Asset | Local evidence and scope |
|---|---|
| Monad guest and workload source | The local Git object database contains the accepted commit `3e01251d5df91144c1a8cd282bc3a53a44ed394a`, including `zkvm/guest`, `zkvm/test/corpus`, guest build support, and the DMA compiler patches. |
| Wrapper implementation | `adapter/`, `tools/`, and the sibling `C:/Users/peter/repo/hypercat/hypercat` checkout are present. The current `plonky2_bridge/` work is also local. |
| Historical source snapshots | Wrapper result directories retain source overlays and `results/small-wrapper-full/sources.tar.gz`. `C:/Users/peter/AppData/Local/Temp/monad-phase2-transfer` additionally holds full Phase 2/3 Hypercat source and adapter transfer archives. These are source snapshots, not copies of the Phase 1 input bundle. |
| Registration and measurements | `results/phase1` preserves the profile, expected setup/program keys, circuit hashes, census, compiler provenance, input map, and flag alias map. Phase 2/3 and later directories preserve reports, source manifests, verification receipts, byte ledgers, and timing records. |
| Reusable frontend tooling | `tools/final_compressed` contains the frontend-only ProofMan patch and export script; `tools/proof_fixture` contains the pinned verifier/extractor and Cargo lockfile; `tools/raw_witness` contains the checked raw-witness generator. Mapping, census, and model tools also survive. |
| New local Plonky2 proofs | `results/plonky2-local` includes actual proof/verifier binaries and replay evidence for the arithmetic recursion fixture. These do not replace the missing ZisK fixture. |

The wrapper directory is currently untracked in the Monad checkout. Existing
files are preserved on this machine, but that is not evidence of a Git commit
or an off-machine backup. The historical Phase 2/3 source archives have also
been copied out of Temp to
`C:/Users/peter/Documents/zisk-wrapper-preserved/2026-12-03-peach-source-archives.zip`.
All 40 archived files were read back and checked against SHA-256 values computed
while copying. The archive SHA-256 is
`bedea66e54b18e4f1ae05341f05edbfa067fec2cf2ebab87b9ec09c4b401c9ae`.

The same private preservation directory contains a Git archive of Monad's
accepted source commit and a checksummed snapshot of the current Hypercat core,
workspace members, and Plonky2 source. Each archive has a receipt describing
its scope. Build/cache directories are excluded; these source snapshots are
not generated setup bundles, installed toolchains, or complete offline copies
of every dependency. The local preservation directory is not an off-machine
backup.

## What is missing, and what the scripts do not contain

[PHASE1_STATUS.md](PHASE1_STATUS.md) placed the accepted bundle under Peach's
`/home/prindal/.cache/zisk-wrapper-phase1`. No matching local copies were found
for:

- The accepted 20,315,608-byte guest ELF, generated synthetic input, framed guest
  input, native/expected statement, emulator output, and private
  `monad-zkvm-zisk.build.json` configuration manifest.
- The complete `poseidon2-key-parallel/provingKey` tree, its 1,262-file manifest,
  and the fresh program cache.
- The accepted inner proof, normalized generator input, raw verifier witness,
  and private receipts.
- The generated verifier Circom, extended R1CS, `.dat`, generated C++, and
  witness shared library. Their hashes survive; the files themselves were not
  found. The registered R1CS hash is
  `3e349d39d65704f43ea162f236b35e26614e5fc028183c17ed861a880b90fc4b`.
- Historical full-size Hypercat proof submissions and reusable verifier
  packages. [The Phase 3 archive description](results/phase3/README.md)
  explicitly says these remained on Peach; the exported files are reports.

The exact Phase 1 orchestration scripts were also documented as cache-local.
They were not found in the searched local directories or archives. This includes
`monad-l2-native-fixture.sh`, `monad-l2-guest-build-dma.sh`,
`monad-l2-prove.sh`, `build-poseidon2-setup-parallel.sh`, the frontend build/check
wrappers, and `run-final-raw-witness.sh`. The generic repository tools preserve
important operations, but do not constitute the complete original build recipe.
The Phase 3 command records still reference these missing Phase 1 inputs and
host-only scripts; they cannot replay by themselves.

The search covered current wrapper files, relevant task Temp directories,
Windows task caches, and member lists of the wrapper/transfer `.tar.gz`
archives. The earlier
[local fixture inventory](results/small-wrapper-full/local-fixture-search.json)
also records unsuccessful searches of both local WSL caches and additional
checkouts. This is a bounded search, not proof that no backup exists anywhere.

The inspected local records provide no evidence that AWS received a complete
accepted bundle. The retained
[connectivity record](results/small-wrapper-full/connectivity.json) records only
failed later connections to AWS and Peach, not an AWS disk inventory. An AWS
copy, retained disk, or provider snapshot remains unconfirmed; none was checked
remotely during this inventory.

## What can be rebuilt

The intended workload is recoverable from source. At the accepted Monad commit,
`zkvm/test/corpus/scenarios.cpp` defines the `spoke` scenario: block 1 deploys the
implementation; block 2 submits three outbound messages. Source provides corpus
seed `1`, operator test scalar `0xcafef00d`, and salt test value `0x5a1700d5`.
Phase 1 says it used the public synthetic test seeds; the missing build manifest
prevents independently checking the original command-line values. The Phase 1
report specifies `MONAD_FOUR`, chain ID 1, spoke
`0x0000000000000000000000000000000000001001`, pending slot 1, ECDH-Poseidon2,
and Poseidon2 application/trie/signature hashes. These identify a rebuildable
synthetic workload, not a lost external dataset or production secret.

Byte-identical reproduction is not yet established: the original complete
configuration, build adaptations, and host-only helper scripts are missing.
The accepted ELF hash remains available as a check:
`e69f8f7f1e94a4a9def66b94a2d46371344d9a0517b4370cb875c7550bf9609f`.

A recovery build should proceed in this order:

1. Restore the pinned Monad commit and its submodules in an isolated checkout.
   Reconstruct the native corpus/guest configuration and verify native versus
   emulator output, including all 209 statement bytes and 47 padding bytes.
2. Restore ZisK `306a9c934ba4947b1d586d69b67120f8b4c41466` and ProofMan
   `8db05c95d94d40ddb08547afc6b96d36a541a869`. Phase 1 records ZisK
   `1.3.1-alpha`, ZisK toolchain `4.0.0` / Rust `1.94.0-dev` / LLVM `21.1.8`,
   Circom `2.2.3`, and DMA-patched GCC `15.2.0`; archive/compiler hashes remain
   in the Phase 1 report and provenance. The repository includes the base DMA
   patches/build helper, but the accepted host-specific forward-port must be
   reconstructed and checked.
3. Rebuild and validate the Poseidon2 setup, then independently derive expected
   setup/program keys. Re-run the native/emulated fixture and produce a new
   accepted inner proof.
4. Use the retained extractor, frontend export patch/script, and raw-witness
   runner. Recheck the source equations, complete public mapping, and optimized
   flag alias before accepting the regenerated witness.
5. Compare regenerated circuit, key, and ELF identities with the registration.
   If they differ, investigate or register a new explicit fixture; do not
   silently bypass the existing hashes. Re-run the wrapper against the accepted
   regenerated inputs and save both private inputs and replayable public outputs
   outside the execution host.

Local bridge implementation and synthetic validation can continue immediately.
The next full ZisK run requires either recovery of the old generated bundle or
this regeneration work.

## Regeneration checklist: recover the R1CS first

The minimum frontend input is much smaller than the complete proving setup.
The pinned `setup-compressed-final` command reads only:

```text
provingKey/pilout.globalInfo.json
provingKey/zisk/vadcop_final/vadcop_final.verkey.json
provingKey/zisk/vadcop_final/vadcop_final.starkinfo.json
provingKey/zisk/vadcop_final/vadcop_final.verifierinfo.json
```

It consumes only `name` and `hash` from globalInfo, passes an empty
`verification_keys` array, generates Circom, and invokes Circom with
`--O2 --r1cs --prime goldilocks --c --verbose`. Our frontend-only patch returns
before `plonk2pil`; the standalone caller still waits for the witness library.
This path does **not** need the guest ELF, an execution proof, the guest input,
the full constant trees, or the complete proving-key directory.

The local reconstruction now contains two inputs under
[`results/peach-recovery/frontend-inputs`](results/peach-recovery/frontend-inputs):

| Input | Recovery status |
|---|---|
| `vadcop_final.verkey.json` | Reconstructed from the registered root. Its exact original bytes were recovered: numeric array, four-space indentation, trailing newline. SHA-256 matches `207e2555f4e92f3a7b49f38247ecb6b49dddc17fbdcd58da95b22cecdc3d26ad`. |
| `pilout.globalInfo.json` | A minimal `{"name":"zisk","hash":"Poseidon2"}` file sufficient for this standalone frontend. It is explicitly a replacement stub, not the original globalInfo or a usable proving-key registration. |
| `vadcop_final.starkinfo.json` | Still missing. Original SHA-256: `297e2acfcc8570c34723b58cab1f3118284d5f57d69b24a6ed8682fb66eed82d`. |
| `vadcop_final.verifierinfo.json` | Still missing. Original SHA-256: `c210b1d69bd0a1f928b65a35023854d11ebe91ea4b84109a68426b57ad5a581b`. |

The [input manifest](results/peach-recovery/frontend-inputs-manifest.json)
distinguishes the exact recovered file from the stub. Neither file contains a
private witness. The pinned published setup crate was copied out of Temp into
[`results/peach-recovery/sources`](results/peach-recovery/sources), with a
[source manifest](results/peach-recovery/source-manifest.json). Its checksum
matches the original lockfile identity and its VCS metadata names ProofMan
`8db05c95d94d40ddb08547afc6b96d36a541a869`. This archive preserves the inspected
setup Rust code, not the full ProofMan checkout or its native helpers/templates.

The next dependency is obtaining the two missing JSON files. Check a matching
pinned distribution or retained setup package for these files before paying
for a full setup rebuild. No such distribution was downloaded or inspected in
this local review. Verify the recorded hashes before treating retrieved files
as the original inputs.

If no copy exists, the smallest **identified upstream generation function** is
`src/proving_key/final_setup.rs::gen_final_setup` in the preserved setup crate.
It requires globalInfo/globalConstraints and, for every airgroup, these three
earlier-stage files:

```text
provingKey/zisk/<airgroup>/recursive2/recursive2.starkinfo.json
provingKey/zisk/<airgroup>/recursive2/recursive2.verifierinfo.json
provingKey/zisk/<airgroup>/recursive2/recursive2.vks.json
```

Those inputs have not been recovered either. There is no final-only CLI in
this pinned version. A small dedicated entrypoint could invoke this function
and stop after writing the final starkinfo/verifierinfo, before generating
the final constant tree, but it would still need the preceding metadata.
The ordinary `setup --recursive` command builds the preceding stages. Do not
mistake `setup-compressed-final` for a command that derives its own missing
final metadata.

The generated native Rust verifier is another possible reconstruction input,
but not an established shortcut: the inspected emitter writes reduced
`VerifierInfo` fields and compiled `q_verify` arithmetic, not the original
starkinfo/verifierinfo JSON. Reversing that representation into the exact
frontend inputs needs implementation and validation. No exact reconstruction
from it has been demonstrated.

Once the two JSONs and pinned source/toolchain are available, these existing
commands perform the export. The paths below are placeholders on a Linux
working tree; none was executed during this review.

```sh
git -C "$PROOFMAN" checkout --detach 8db05c95d94d40ddb08547afc6b96d36a541a869
git -C "$PROOFMAN" submodule update --init --recursive
git -C "$PROOFMAN" apply "$MONAD/zkvm/wrapper/tools/final_compressed/proofman-frontend-only.patch"
cargo build --release --locked --manifest-path "$PROOFMAN/Cargo.toml" \
  -p pil2-stark-setup --bin proofman-setup
cd "$MONAD"
python -B zkvm/wrapper/tools/final_compressed/export_frontend.py \
  "$PROOFMAN/target/release/proofman-setup" "$PROOFMAN" \
  "$MINIMAL_INPUTS/provingKey" "$NEW_FRONTEND"
python -B zkvm/wrapper/tools/r1cs_census.py \
  "$NEW_FRONTEND/build/vadcop_final_compressed.r1cs" > "$NEW_FRONTEND/census.json"
```

`NEW_FRONTEND` must not already exist. Provision the Circom binary and native
helpers first; `cargo build` alone does not provide all those dependencies.
The R1CS acceptance checkpoint is its registered SHA-256, 336,368 wires,
167,454 ordinary constraints, 18,202 custom applications, and 68 public outputs.
The metadata stub changes the export manifest's globalInfo hash by design;
it must not change the generated registered R1CS. A matching R1CS permits
actual circuit compilation and row-count measurement before a private witness
exists. It does not permit a valid full proof yet.

## Regeneration checklist: statement and actual witness

This second path needs the complete compatible Poseidon2 proving setup. The
minimal frontend directory above cannot prove an execution.

1. Reconstruct the native fixture build at the pinned Monad commit. Build
   `monad-zkvm-corpus-gen` and `monad-zkvm-x86-test-runner` with the recorded L2
   settings, generate the `spoke` scenario, and select its three-transaction
   second block. Use the generator's `--pubkey` and `--salt-commitment` helpers
   to obtain configuration values from the public test seeds; do not guess
   the compiled public key or commitment.
2. Reconstruct the guest build and its manifest. Preserve all CMake defines,
   compiler paths, bindgen include paths, and the narrow warning adjustment.
   Use the recorded ZisK target toolchain and DMA-patched GCC, including the
   existing wide-memory option. The L1-only official profile is unsuitable.
3. Derive the 209-byte expected statement independently from native execution,
   then compare every byte and all 47 padding bytes with emulator output.
   Frame the guest input exactly once as `u64_le(length) || payload || zero
   padding to an eight-byte boundary`.
4. Reconstruct the Poseidon2 setup command from the pinned ZisK PIL/fixed
   columns and settings. The pinned ProofMan CLI supports `setup --airout
   <pilout> --build-dir <dir> --fixed-dir <dir> --recursive --hash Poseidon2`
   plus recursive geometry/settings options; the exact accepted input paths
   and option values were in the lost setup scripts. Recover those before
   treating this generic invocation as the registered setup. Validate the
   rebuilt key, and derive the program key from the authorized ELF in a fresh
   cache before proving.
5. Produce an uncompressed leaf, then run the retained extractor with
   independently expected keys and statement:

```sh
cargo-zisk-dev prove --elf "$ELF" --inputs "$FRAMED_INPUT" \
  --proving-key "$FULL_POSEIDON2_KEY" --output "$PRIVATE/fixture.proof" --verify-proofs
cd "$MONAD"
cargo run --release --locked --manifest-path zkvm/wrapper/tools/proof_fixture/Cargo.toml -- \
  "$PRIVATE/fixture.proof" "$EXPECTED_SETUP_KEY_JSON" "$EXPECTED_PROGRAM_KEY_JSON" \
  "$PRIVATE/expected-statement.bin" "$PRIVATE/extracted"
python -B -m zkvm.wrapper.tools.raw_witness \
  "$NEW_FRONTEND/provingKey/zisk/vadcop_final_compressed/vadcop_final_compressed.so" \
  "$NEW_FRONTEND/provingKey/zisk/vadcop_final_compressed/vadcop_final_compressed.dat" \
  "$NEW_FRONTEND/build/vadcop_final_compressed.r1cs" \
  "$NEW_FRONTEND/circuit-artifacts.json" "$PRIVATE/extracted/report.json" \
  "$PRIVATE/extracted/generator-input.bin" "$PRIVATE/raw-witness.bin"
```

Do not pass `--minimal` or `--plonk`: those select different proof stages.
The extractor rejects an existing output directory and authenticates all 69
inner public words. The raw runner requires the receipt and exact artifact
hashes; it does not accept an arbitrary unverified generator input.

The raw runner does not replace the missing flag-alias acceptance wrapper.
With the exact registered R1CS, retain the public alias evidence and explicitly
check wire 85 equals 1. Revalidate the alias if compilation changes. Finish by
checking all ordinary/custom constraints, wire 0, flag 85, all 68 public outputs,
and the independent statement. Expected raw size is 2,690,944 bytes, containing
336,368 canonical little-endian Goldilocks words.

## Platform, resources, and missing orchestration

- Use little-endian Linux for the complete retained toolchain. The raw runner
  explicitly rejects other platforms and expects the Linux C++ `.so` ABI.
  Local WSL2 is a possible Linux environment once its dependencies and CPU
  instruction support are checked; a Windows build alone cannot run this step.
- The CPU path needs no GPU. Required components include the pinned Rust
  dependencies, Circom 2.2.3, native C++/Make/CMake, ProofMan templates and
  Goldilocks sources, and the ZisK CLI/emulator plus guest cross toolchain.
  Prior native witness provenance used Ubuntu GCC 15.2.0 and Make 4.4.1.
  Phase 1 also installed MPI libraries locally. Reconstruct the package/library
  list from pinned build requirements rather than assuming the archived crate
  contains these tools.
- No frontend-only or full ZisK setup peak-memory measurement survives in the
  inspected reports. Upstream's pinned setup CLI documents roughly 1–4 GB per
  concurrent recursive AIR pipeline, before other live allocations. Start with
  bounded setup concurrency and record memory. The later historical Hypercat
  run peaked at 44,414,992 KiB, about 42.4 GiB; this is not a measurement of
  ZisK setup or the new Plonky2 bridge. Disk requirements for the complete
  rebuilt setup still need measurement.
- Reconstruct and version the lost orchestration: DMA forward-port/build,
  native fixture/guest build/emulator comparison, complete setup/validation,
  independent-key generation/prove/verify, frontend host-helper provisioning,
  compiler diagnostic flag mapping, and the raw-witness acceptance receipt.
  The low-level exporter, extractor, raw runner, and census already exist and
  should be reused. The historical Phase 3 replay commands become useful only
  after their prerequisite artifacts have been restored.

The standing remote-disposable rule now requires an off-host, checksum-verified
copy before a stage is called complete. Apply it at each recovery checkpoint:
source and scripts, final metadata/frontend, guest and native fixture, validated
setup, accepted inner proof/raw witness, and complete outer proof/replay package.
Keep private artifacts outside Git, and record both successful transfer and
destination verification. A recovery directory on the next execution host is
not sufficient by itself.
