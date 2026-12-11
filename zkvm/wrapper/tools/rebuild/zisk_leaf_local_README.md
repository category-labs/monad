# Registered local ZisK leaf stages

`zisk_leaf_local.py` prepares commands for the pinned CPU developer CLI. It does
not build the CLI, generate the proving key, or change the registration. The
root scheduler must serialize it with every other proof or benchmark, including
Windows processes. The script also acquires `/tmp/hypercat-benchmark.lock` and a
work-directory lock. The Linux lock does not lock Windows byte ranges.

The work directory must be private, outside Git, and initially absent. For the
accepted Phase 1 layout, use `PHASE1/monad-l2-proof-poseidon2`. The following
variables are explicit paths to already-built or validated artifacts; they are
not automatic defaults or download instructions.

```sh
python3 -B "$TOOLS/zisk_leaf_local.py" prepare \
  --work "$LEAF" \
  --cli "$CPU_CARGO_ZISK_DEV" \
  --zisk-source "$PINNED_ZISK_SOURCE" \
  --zisk-home "$ZISK_INSTALLATION" \
  --proving-key "$POSEIDON2_PROVING_KEY" \
  --setup-key "$POSEIDON2_PROVING_KEY/zisk/vadcop_final/vadcop_final.verkey.json" \
  --setup-receipt "$VALIDATED_SETUP_RECEIPT" \
  --elf "$REBUILT_GUEST_ELF" \
  --guest-input "$PHASE1/monad-l2-fixture/guest-input.bin" \
  --statement "$PHASE1/monad-l2-fixture/expected-statement.bin" \
  --monad-source "$MONAD_WITH_WRAPPER_TOOLS" \
  --profile "$FROZEN_WRAPPER_PROFILE" --threads 2

python3 -B "$TOOLS/zisk_leaf_local.py" setup --work "$LEAF"
python3 -B "$TOOLS/zisk_leaf_local.py" prove --work "$LEAF"
python3 -B "$TOOLS/zisk_leaf_local.py" verify --work "$LEAF"
python3 -B "$TOOLS/zisk_leaf_local.py" extract --work "$LEAF" --extractor "$SDK_FIXTURE_EXTRACTOR"
python3 -B "$TOOLS/zisk_leaf_local.py" negative-bindings --work "$LEAF"
python3 -B "$TOOLS/zisk_leaf_local.py" raw-witness --work "$LEAF" \
  --library "$MATCHED_WITNESS_SO" --dat "$MATCHED_DAT" \
  --r1cs "$MATCHED_R1CS" --manifest "$MATCHED_CIRCUIT_ARTIFACTS"
```

Run the `setup` command through `bash "$TOOLS/zisk_build_limits.sh" python3 -B
"$TOOLS/zisk_leaf_local.py" setup --work "$LEAF"`. The upstream program setup
unconditionally builds three assembly helper binaries, including when later
proving uses the Rust emulator. The bounded build environment and inherited
`PATH` constrain those make processes; their outputs enter the cache inventory.

Each command is run separately. `prepare` copies the ELF, input, statement,
profile, and setup-validation receipt into private storage; it records the CLI
binary hash and selected source files. The CLI build receipt remains a separate
root-controlled provenance artifact. The setup receipt is retained verbatim;
the helper does not claim to validate an arbitrary receipt schema. It checks the
actual setup-key file inside the selected proving-key directory against the four
originally registered limbs. It also checks the Poseidon2 global-info setting.

`setup` calls `cargo-zisk-dev program-setup` with an explicitly fresh output
cache. It parses the new 32-byte Poseidon2 program-verification key and requires
the original registered program key. A different ELF file hash is recorded;
only an independently derived matching program key permits proving. There is
no key extracted from the proof and accepted as a new registration.

`prove` uses the Rust emulator with `--verify-proofs --minimal-memory
--max-witness-stored 1`. The backend treats the last value as a retained-witness
count; the CLI help calling it bytes is stale. Neither `--minimal` nor `--plonk`
is supplied. The original uncompressed Poseidon2 `VadcopFinal` is required by
the later SDK extractor.

`verify` starts a separate CLI process and supplies the independently validated
setup key explicitly. The CLI has no program-key parameter. `extract` therefore
uses the existing `monad-zisk-proof-fixture` binary, which verifies the same
proof against both trusted keys and checks all 69 public words against the
209-byte statement. Its expected SDK revision is pinned in the extractor source.
The three negative cases require their specific setup/program/statement
rejection text and exit code 1, rather than accepting an arbitrary process
failure as evidence.

`raw-witness` requires the registered R1CS hash and delegates matching-artifact
checks to the existing raw generator. This is witness generation, not source
equation validation. Run `phase1_acceptance.py` with the preserved source
acceptance binary afterward. That finalizer creates the compatible accepted raw
receipt only after the independent source-constraint checks succeed.

Every command retains the exact argument vector, selected environment,
executable hash, script snapshots, stdout, stderr, exit code, and GNU `time -v`
report through `run_local_stage.py`. Completed earlier stages can be resumed by
selecting the next stage. A stage with an existing command directory is never
rerun or overwritten automatically; inspect its preserved logs and schedule an
explicit recovery if it failed. Private artifacts must be copied to the Windows
preservation root and read-back hashed before discarding any reproducible build
cache. This helper performs no deletion.
