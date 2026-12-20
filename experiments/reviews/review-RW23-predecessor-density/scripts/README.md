# Scripts, in the order they were run

Set `WORK` to an empty working folder first. In the copies here the local working-folder path has been
replaced by `$WORK`, and in `build.sb` the account name by `YOUR_USER`; nothing else differs from what ran.
macOS on Apple silicon; `sandbox-exec` is the macOS sandbox.

1. **Toolchain.** Unpack the official `lean-4.30.0-rc2-darwin_aarch64.tar.zst` into `$WORK/lean-4.30.0-rc2`.
2. **Sources.** Download the two archives named in `../INPUTS.sha256`, check their hashes, unpack the
   supplement, and run its own `scripts/assemble.py --baseline-zip <baseline zip> --output $WORK/assembled`
   (read it first: it verifies hashes and copies files, nothing else). `check_assembly.py` then compares every
   assembled file with the two unpacked archives.
3. **Dependencies.** `fetch_deps.sh`: the nine pinned packages at the exact revisions of the package's
   `lake-manifest.json`, then Mathlib's prebuilt cache (`lake exe cache get`).
4. **Build.** `build_sandboxed.sh` (profile `build.sb`: no network, no home folder), then `audit_sandboxed.sh`
   for the publisher's `Verification/ReleaseAudit.lean`.
5. **Tools.** `lean4export` at tag v4.30.0-rc2, built with Lean v4.30.0-rc2 (`build_tools.sh`). nanoda release
   v0.3.2, which that script also builds, reads an older export format and was not used; the checks used
   nanoda `master` at commit `7aa17cf` (`cargo build --release`). `replay433/` is the replay tool for the
   newer kernel: put a checkout of `lean4export` at tag v4.33.0 beside it and run
   `lake build --keep-toolchain replay433` with a Lean v4.33.1 toolchain.
6. **Self-test of the checkers.** `checker_selftest.sh` with `CheckerTest.lean`: an honest proof, one using
   `sorry`, and an export with one number altered.
7. **Export and replay.** `export_roots.sh`, then `run_nanoda.sh` and `run_replay433.sh`.
8. **Bridge.** Copy `Collatz/{Statements,Parity,Cycles,Dense,Affine,Terras,Records,MeanCriterion,Fourier}.lean`
   from this repository into `$WORK/bridge/src/Collatz/`, apply the two `../lean/compat-*.diff`, add the three
   files of `../lean/`, and compile each in import order with `lean430.sh <file> <output .olean>`. Then
   `export_and_check_bridge.sh <module> <theorem names…>` exports and replays in both kernels.

`leanchecker_sandboxed.sh` is the same-version replay that was started and stopped unfinished; see the report.
