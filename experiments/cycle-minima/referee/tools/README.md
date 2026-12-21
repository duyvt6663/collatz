# Tools for the two extra kernel replays

`Replay.py` in the main folder exports the named theorems with every declaration they depend on, then checks
the export in two kernels other than the Lean 4.30 kernel that compiled the proofs. It needs three programs.
`CYCLE_TOOLS` must name a folder laid out like this:

    lean4export-4.30/.lake/build/bin/lean4export
    nanoda_master/target/release/nanoda_bin
    replay433/.lake/build/bin/replay433

This is how the copies used for the recorded runs were built. This folder can serve as `CYCLE_TOOLS`: the
folders created below are ignored by git.

1. **lean4export**, the official exporter, at tag `v4.30.0-rc2` (commit
   `12581a6b680d8478175596338eb2d53383a323e3`), built with Lean 4.30.0-rc2, the version that compiles the
   proofs.

       git clone https://github.com/leanprover/lean4export lean4export-4.30
       cd lean4export-4.30 && git checkout v4.30.0-rc2 && lake build

2. **nanoda**, a type checker for Lean written in Rust, at commit
   `7aa17cf6d5aca6a298db935f5a317076db2d1e25` of its `master` branch (crate version 0.4.33). The release
   `v0.3.2` reads an older export format and rejects these exports.

       git clone https://github.com/ammkrn/nanoda_lib nanoda_master
       cd nanoda_master && git checkout 7aa17cf6d5aca6a298db935f5a317076db2d1e25 && cargo build --release

3. **replay433**, 52 lines of Lean in [replay433/Main.lean](replay433/Main.lean). It reads the export with
   the parser of lean4export at tag `v4.33.0` (commit `15f6055e299ad5b89345e533cc2192f4cc00f659`), replays
   every declaration in an empty environment with the kernel of the Lean version it is built with, and
   lists the axioms each named theorem depends on. It was built with Lean 4.33.1, the repository's
   version, and prints the kernel version at the start of each run. The same two files are in
   `experiments/reviews/review-RW23-predecessor-density/scripts/replay433/` of this repository.

       git clone https://github.com/leanprover/lean4export lean4export-4.33
       (cd lean4export-4.33 && git checkout v4.33.0)
       cd replay433 && lake build --keep-toolchain

   The last command was run with the `bin` folder of a Lean 4.33.1 toolchain first on `PATH`.
   `--keep-toolchain` is needed because the dependency names Lean 4.33.0 in its own toolchain file.

`Replay.py` calls `hashlib.file_digest`, so it needs Python 3.11 or later.

The recorded runs used these tools without Elan, with each toolchain's `bin` folder put on `PATH` by hand.
The commands above are the same steps written for a machine with Elan and were not run in that form here.
