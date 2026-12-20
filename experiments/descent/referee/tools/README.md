# Tools for the two extra kernel replays

`Replay.py` in the main folder exports the named theorems with every declaration they depend on, then checks
the export in nanoda and, from an empty environment, in the Lean 4.33.1 kernel. It needs three programs.
`REPLAY_TOOLS` must name a folder laid out like this:

    lean4export-4.33/.lake/build/bin/lean4export
    nanoda_master/target/release/nanoda_bin
    replay433/.lake/build/bin/replay433

This is how the copies used for the recorded runs were built.

1. **lean4export**, the official exporter, at tag `v4.33.0` (commit
   `15f6055e299ad5b89345e533cc2192f4cc00f659`), built with Lean 4.33.1.

       git clone https://github.com/leanprover/lean4export lean4export-4.33
       cd lean4export-4.33 && git checkout v4.33.0 && lake build --keep-toolchain

2. **nanoda**, a type checker for Lean written in Rust, at commit
   `7aa17cf6d5aca6a298db935f5a317076db2d1e25` of its `master` branch (crate version 0.4.33).

       git clone https://github.com/ammkrn/nanoda_lib nanoda_master
       cd nanoda_master && git checkout 7aa17cf6d5aca6a298db935f5a317076db2d1e25 && cargo build --release

3. **replay433**, 52 lines of Lean kept in this repository at
   `experiments/reviews/review-RW23-predecessor-density/scripts/replay433/`. Copy that folder next to
   `lean4export-4.33`, which it uses for reading the export, and build it with Lean 4.33.1.

       cd replay433 && lake build --keep-toolchain

`--keep-toolchain` is needed because lean4export names Lean 4.33.0 in its own toolchain file. Both `lake`
commands were run with the `bin` folder of a Lean 4.33.1 toolchain first on `PATH`, without Elan; they were
not run in the form written here.

`Replay.py` calls `hashlib.file_digest`, so it needs Python 3.11 or later. `LEAN_EXPORT` may name a different
exporter executable.

Here the Lean replay uses the same kernel version that compiled the proofs. Nanoda is the independent
implementation.
