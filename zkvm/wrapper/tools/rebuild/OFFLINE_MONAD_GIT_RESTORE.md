# Restore the pinned Monad checkout offline

The source-only archive remains useful, but the matching Git checkpoint is now
available at the Windows private path:

`C:/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03/checkpoints/monad-pinned-git-objects-20261203`

Its `manifest.json` identifies the original Monad commit and all 28 initialized
nested submodule commits. Each pack contains the original commit object and its
complete tree/blob closure. Parent history is intentionally omitted; restore
marks the preserved commit as a shallow boundary. No replacement commit is
created. This is sufficient for the real commit IDs, tracked files, recursive
submodule pins, and clean-checkout checks to survive loss of the active WSL
filesystem or upstream access.

To restore into an **absent** Linux directory, use the recipe preserved inside
the checkpoint itself:

```sh
SNAPSHOT=/mnt/c/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03/checkpoints/monad-pinned-git-objects-20261203
python3 -B "$SNAPSHOT/checkpoint_git_objects.py" restore \
  --output "$SNAPSHOT" --verify-checkout /root/recovered-monad
```

The restore checks pack SHA-256 digests, imports them into new repositories,
checks out the exact commits, runs `git fsck --full --strict`, and checks the
recursive submodule state. It performs no fetch, build, or proof. Git submodule
configuration is initialized locally; no `submodule update` is required.

Verification already succeeded in a separate local checkout at
`/root/zisk-wrapper-rebuild-2026-12-03/offline-restore-verification/monad`.
The Windows checkpoint's `restore-acceptance/receipt.json` records the stronger
comparison: all 11,078 files/links and executable modes matched the earlier
initialized-source archive, and the existing `monad_fixture.check_source`
function accepted the restored checkout. The exact checking scripts and all
29 strict Git-check logs are retained beside that receipt.

Four large, uninitialized test/spec submodules remain uninitialized, matching
the accepted build checkout: ethereum-tests, execution-specs,
monad-execution-specs, and yellowpaper. Their gitlink commit IDs and `.gitmodules`
entries are preserved, but their source objects were never available in this
checkout and are not claimed to be included. All initialized build dependencies
are present. This checkpoint is a local Windows recovery copy, not an
off-machine backup.
