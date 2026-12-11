# Linux proof resource observer

Launch this standalone observer before the scheduled `run_local_stage.py` creates its `process.json`. Use a new private output directory outside Git. The observer waits up to `--wait-seconds`, binds the fresh leader's PID/starttime/session, and samples every two seconds by default. It never signals or otherwise controls the target.

```bash
python3 -B /mnt/c/Users/peter/repo/monad/zkvm/wrapper/tools/rebuild/monitor_linux_resources.py \
  --pid-file /mnt/c/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03/LEAF-WORK/commands/prove/process.json \
  --out /mnt/c/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03/LEAF-WORK/resource-observer-01 \
  --wait-seconds 600 --interval-seconds 2 --max-seconds 172800
```

Wait for the observer's `ready: true` line, then launch the already scheduled proof separately. Replace `LEAF-WORK` with the actual new private work directory. This command does not launch a proof or change thread limits. Do not nest the observer inside the target session.

The retained receipt contains the executed script, argv/platform/boot metadata, PID-file and launcher-command snapshots, per-process samples, a summary, and SHA-256 hashes checked by rereading every output. Exit 0 means the session disappeared in two successive scans. Exit 2 covers separately labeled PID-file timeout, sampling timeout, stale/invalid identity, PID reuse, interruption, or observation error. A timeout/interruption leaves the target running. An uncatchable termination such as SIGKILL or power loss can leave an incomplete receipt; an absent final summary/manifest is not completion.

The scope includes every observed process in the leader's session, including its child process groups and descendants still in that session after the leader exits. Descendants creating another session escape this scope. Samples record summed VmRSS/VmSwap, their observed sum, and host MemAvailable/SwapFree. Sampled maxima miss between-sample peaks and can double-count shared RSS. Per-process reads are not atomic; disappearing processes and read errors are recorded. The aggregate observations are not synchronized bounds on a simultaneous total or physical peak. Retain `run_local_stage.py`'s GNU time `resources.txt` alongside them.

No frozen launcher, bundle, or proof source is modified. Run only the scheduled observer; this is not a benchmark and does not authorize concurrent proof runs.
