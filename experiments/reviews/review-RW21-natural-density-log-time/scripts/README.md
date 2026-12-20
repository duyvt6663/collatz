# Scripts

Set `SCR` to the folder that holds the working folders of both reviews: `$SCR/mazur` from
[the RW23 review](../../review-RW23-predecessor-density/scripts/README.md) (Lean v4.30.0-rc2, the nine pinned
packages with Mathlib's cache, `lean4export`, nanoda, the replay tool and the sandbox profile) and `$SCR/c09`
for this one. In the copies here the local path is written `$SCR`; nothing else differs from what ran.

1. Unpack the archive named in `../INPUTS.sha256` into `$SCR/c09/x` and check its files against
   `proofatlas-source-manifest.json`.
2. `build_c09.py` compiles all 599 files in import order, each `lean` process in the sandbox.
3. Copy `Collatz/Statements.lean` of this repository, compiled with the same toolchain, to
   `$SCR/c09/collatzlib/Collatz/Statements.olean`, put `../lean/CollatzBridgeC09.lean` in `$SCR/c09/bridge/`
   and compile it with `lean430_c09.sh CollatzBridgeC09.lean $SCR/c09/bridge/lib/CollatzBridgeC09.olean`.
4. `export_and_check_c09.sh <tag> <module> <theorem names…>` exports and replays in both kernels. The three
   runs are in `../logs/export-and-replay.log`.

Tool versions are in the RW23 review's `VERSIONS.txt`.
