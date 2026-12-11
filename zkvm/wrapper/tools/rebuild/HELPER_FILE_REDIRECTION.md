# Redirecting only stock compressor helper files

This helper changes file placement, not the prover or serializer. The audited pinned writer uses `File::create`, scalar writes, and seek-back section-length patches (`setup/pil2-stark/src/io/bin_file_writer.rs:26,68`). Both compressor paths unconditionally invoke the expression and verifier writers (`proving_key/recursive.rs:680,685,817,824`). Future output directories are created unconditionally; their existence does not select compressor or cached-PIL branches. The four relevant source files are hash-guarded.

Use atomic symlink creation, not pre-created file bind-mount stubs. If the stock writer has already created a destination, `os.symlink` fails with `EEXIST` and the helper preserves/skips it. If symlink creation wins, the stock open follows it to the new ext4 regular file. The stock code does not unlink or rename these helper outputs. This avoids a check-then-replace race and supports truncation on retries. We do not rely on Rayon scheduling order or an earlier absence/FD snapshot.

The reviewed plan is the private `helper-redirection-plan-01.json`, SHA-256 `9cd07dc1d56cdffd2ee051c843367be67f7d88702cc31426823bfd375ed931ab`. It lists 40 exact outputs: `compressor.bin` and `compressor.verifier.bin` under each of these 20 AIR compressor directories:

```
BinaryAddHiHuge, BinaryExtensionLarge, ArithEq, ArithEqLarge,
Arith256X, Arith256XLarge, ArithSecp256K1, ArithSecp256K1Large,
ArithBn254, ArithBn254Large, ArithEq384, ArithEq384Large,
BabyJubJub, Keccakf, Sha256f, Poseidon, Blake2br, Blake3f,
Blake2s, Dma64AlignedLarge
```

The prefix is `phase1/poseidon2-key-parallel/provingKey/zisk/Zisk/airs/`. Main, MemAlignLarge, BinaryLarge, and BinaryHuge are excluded. Only the two helper filenames are eligible: no `.const`, tree, witness-library, R1CS, or full-directory redirection. Future configured compressors or files omitted from this plan remain unchanged.

The final helper source SHA-256 is `7b45adc5df339f70103e878f0ba42b5a8da7adc561c24fc3e9e3c1157fc38a4a`. The isolated private `helper-redirection-probe-02/probe.json` binds that revision and passed ext4-to-DrvFS symlink, truncation, scalar-write, seek-back, EEXIST preservation, inode-user scan, copy/fsync/hash, atomic replacement, and final regular-file readback checks. This is a 124-byte filesystem probe, not a stock proof run or a performance measurement. Probe01 is retained as the preceding implementation checkpoint.

## Explicit installation

Run only after the stock setup has started and passed its existing-provingKey startup guard. Do not install beforehand: creating its output directories would correctly make the frozen launcher refuse startup. For a fresh replay, create a fresh `plan` with the new build/recorder/ext4 paths and an explicit comma-separated `--airs` list, then run the helper's separate `probe` and `install` steps.

The root scheduler has installed the current-run plan: 40 redirected, zero skipped. These are the installation paths; **do not rerun this installation**:

```bash
python3 -B /mnt/c/Users/peter/repo/monad/zkvm/wrapper/tools/rebuild/redirect_helper_files.py install \
  --plan /mnt/c/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03/helper-redirection-plan-01.json \
  --probe-receipt /mnt/c/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03/helper-redirection-probe-02/probe.json \
  --state /mnt/c/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03/helper-redirection-installed-01
```

The unique ext4 root is `/root/zisk-wrapper-rebuild-2026-12-03/compressor-helper-files-01`. Installation must find it and the state directory absent. It records script/source snapshots, argv, the setup leader identity, captured recorder metadata, and a fsynced before/after journal. Existing destinations are never replaced. Pre-created directories or zero-length linked targets are not evidence that a stage started or completed; use logs and final receipts. Some helpers may remain on DrvFS because they won the creation race.

## Materialization after setup exits

Keep the links through all compressor retries. Do not stop/discard WSL or accept/index the final setup while artifacts still depend on these links. After the recorded setup session ends and all other writers/readers have stopped:

```bash
python3 -B /mnt/c/Users/peter/repo/monad/zkvm/wrapper/tools/rebuild/redirect_helper_files.py restore \
  --writers-finished \
  --state /mnt/c/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03/helper-redirection-installed-01 \
  --out /mnt/c/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03/helper-redirection-restored-01
```

Restoration validates every installation entry against the plan, the final recorder's process/command hashes, the original session's absence, and absence of matching open descriptors or memory mappings across `/proc`. Permission failures abort the check. It verifies parent directories and each exact symlink target, copies to a new same-directory temporary, fsyncs, checks source stability and both hashes, replaces only that symlink, fsyncs the directory, and rereads the regular file. Ext4 source files remain retained. A setup failure is reported as such; copying its artifacts does not imply setup success.

Each restored file receives a receipt before proceeding. A later restore attempt must use a new output directory; matching already-materialized regular files are verified without rewriting, and prepared-but-unlinked entries remain untouched. Empty sources, differing regular files, changed link targets, unknown inode users, or changed parents cause refusal. An installation killed before its final `install.json` requires journal review before recovery; never rerun installation over its state/target directory. Final setup acceptance should require the restoration receipt and independently confirm that no owned redirection links remain.

The operation adds only the finite helper files to ext4. Future sizes are not capped or benchmarked here. The index/receipts are local preservation evidence, not off-machine backup.
