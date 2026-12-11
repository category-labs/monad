# Wrapper checkpoint — 2026-12-11

This checkpoint preserves the experimental wrapper implementation, research
notes, reproduction scripts and public measurement records. It is not a
security approval or a completed ZisK wrapper theorem.

Companion source checkpoints:

| Repository | Branch | Commit |
| --- | --- | --- |
| [Hypercat](https://github.com/ladnir/hypercat) | `rindal/zisk-wapper` | `1535fea99d310ac282f8c26821cc755033a8a64a` |
| [Plonky2](https://github.com/ladnir/plonky2) | `codex/zisk-terminal-zk` | `863e16522e52837204c4bf4fa0fa04efa7465f3d` |

The bridge uses sibling checkout paths: `monad/`, `hypercat/`, and `plonky2/`.
Historical source manifests continue to identify their original preserved
snapshots. Do not replace those pins with these commits: Git's text line-ending
normalization can differ from the byte-preserving private source archives.

Start with [Foundation v1](PLONKY2_FOUNDATION_V1.md) for the current standalone
construction and [the general theorem](PLONKY2_FOUNDATION_V1_GENERAL.md) for
its premises. Earlier experiments and measurements remain historical evidence;
their presence in this checkpoint does not endorse their security claims.

The actual direct ZisK foundation registration and its concrete security
instantiation remain unfinished. The worked 8,192-row registration does not
substitute for that application. Exact-input extraction retains a concrete
Poseidon binding term whose useful numerical bound at the full reduction cost
has not been established. The proof goal is paused.

The direct-source preflight scripts are work in progress. Their preserved
Linux build attempt failed in the BLST dependency before circuit construction.
This checkpoint does not claim a successful full-source foundation build.

Generated proof packets, private inputs, dependency archives and cached papers
are excluded from Git. Existing private baseline archives remain under
`C:/Users/peter/Documents/zisk-wrapper-private/baselines/`. Additional excluded
wrapper artifacts are copied with SHA-256 checks to
`C:/Users/peter/Documents/zisk-wrapper-private/sync-20261211/`.
Reports may reference those locally preserved files; Git alone is not the
complete private reproduction bundle.

Next: resume the mathematical obligations for concrete binding and the actual
registration. Keep protocol parameters fixed and performance tuning paused.
