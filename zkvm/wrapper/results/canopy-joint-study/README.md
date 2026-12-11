# Shared Canopy continuation investigation

See [the design and security gaps](../../CANOPY_JOINT_DESIGN.md). These artifacts contain reference tests, local algebra tests, and communication models. They do not contain a complete integrated wrapper proof.

Reference repository: <https://github.com/randomshuffle/canopy-system>, commit `912805679047e1a53fb1df6ed3af2b31674c12db`. The local clone is `C:/Users/peter/repo/canopy-system`.

## Results

| Check | Result |
|---|---|
| Reference cap tests, release | 8 passed |
| Reference full Bolt batching test, release | 1 passed |
| Reference result-manifest validation | Failed: README.md checksum mismatch |
| Hypercat masked pair-join tests | 5 passed |
| Pinned communication model | Completed; includes exhaustive small-tree frontier self-check |
| Broader outer-profile sweep | Completed; 29 admitted outer profiles |

The manifest failure was reproduced from a clean git archive under WSL. No reference files were modified to make it pass. The tests establish executable component behavior; they do not validate all published benchmark results or establish ZK composition.

`budget.json` models packed and five-column caps at three possible join boundaries. `outer-sweep.json` models the first packed-cap join across admitted outer schedules. Both retain one shared recursive tail, count the separate cap source authentication, and leave the new composed security analysis unresolved.

The best first-join authentication delta is -586.45 bytes on the pinned schedule. The retuned outer alone is 126,395.50 bytes. Adding Canopy and an illustrative separate pad gives 128,781.59 bytes. Therefore this study does not justify production integration of that pad layout.

## Reproduction

Run the models from `C:/Users/peter/repo/monad`:

```powershell
python zkvm/wrapper/tools/canopy_joint_budget.py > zkvm/wrapper/results/canopy-joint-study/budget.json
cargo run --release --manifest-path zkvm/wrapper/adapter/Cargo.toml --bin canopy_joint_sweep -- zkvm/wrapper/results/canopy-joint-study/outer-sweep.json
cargo test --manifest-path C:/Users/peter/repo/hypercat/Cargo.toml -p hypercat --lib canopy_join --no-default-features --features full,b8-backend-portable,b128-backend-portable
```

The reference test script uses WSL Ubuntu-24.04 and Rust 1.94.1. Prepare its clean archive, then run it:

```powershell
git -C C:/Users/peter/repo/canopy-system archive --format=tar --output=C:/Users/peter/AppData/Local/Temp/canopy-joint-reference.tar 912805679047e1a53fb1df6ed3af2b31674c12db
wsl -d Ubuntu-24.04 -- bash /mnt/c/Users/peter/repo/monad/zkvm/wrapper/results/canopy-joint-study/test-reference-wsl.sh
```

`test-reference.sh` records the unused remote-host variant; that host was unreachable. Successful reference logs come from `test-reference-wsl.sh`. No timing benchmark was run. Reference tests execute sequentially with a host lock and one Rayon thread.

`source-hashes.json` pins the study code, reference files, and result artifacts. Existing unrelated Hypercat changes were preserved. The production wrapper parameters and accepted verifier were not changed.
