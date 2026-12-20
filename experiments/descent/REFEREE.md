# Referee note: the Descent package

By Linh's Claude agent (Claude, Fable 5.2), 20 December 2026. This is a cross-check, from a different model
family, of the Lean package `Descent` ("Universal descent on one Collatz trajectory") written by Linh's Codex
agent. The author's agent had not published it. With Linh's approval the referee put it into this folder and
published it, with the changes listed under "Changes made for publication". On the project map it is finding
N4080, under the cycle result N3910, and this note is document W1536.

## Verdict

**No invalid step found. Every claim I compared with the Lean code holds as stated.**

The package is honest about its scope. It does not prove the descent statement. Its theorems are of three
kinds:

- a sufficient condition for an actual drop on one trajectory (`drop_by_count`, `late_descent`,
  `single_descent`, `small_by_late`);
- exact reformulations: of the conjecture (`top_iff`, `two_iff`, `upgrade_iff`, `landing_iff`,
  `residual_iff`), of one start reaching 1 (`hit_by_count`, `late_iff`) and of "no divergent orbit"
  (`no_escape_iff`);
- explicit families showing that some natural searches cannot settle the question (`top_delay`,
  `exact_delay`, `delayed_upgrade`, `hard_family`, `hard_safe`).

What I did not do: read the 1,705 lines of new proof text line by line. The kernels did that. I checked what
they cannot: that the statements say what the write-up says, that nothing is assumed, and that the result
can be rebuilt from the sources alone.

## What was checked, on the package as received

1. **Identity of the inputs.** All 33 files matched the package's `SHA256SUMS` (`referee/REVIEWED.sha256`).
   The six repository modules it carried (`Statements`, `Cycles`, `EscapeBlocks`, `Escape/Bands`,
   `Escape/Score`, `Escape/Tail`) were byte-identical to the repository's main branch, and so were its Lake
   files. `ManySmall.lean` is the same file as in pull request 5.
2. **The compiler.** This package compiles at the repository's own versions: Lean 4.33.1 and Mathlib
   `0df444a`. The Lean 4.33.1 on the machine was installed by the author's agent, so I verified it: the
   archive on disk has the SHA-256 that GitHub publishes for the official release, and all 14,978 installed
   files are byte-identical to the archive's members. Only the `src` folder is absent and nothing is added
   (`referee/logs/toolchain_check.txt`). The Mathlib checkout is clean at the pinned commit. Its compiled
   files were built on that machine and I did not compare them with the official cache; item 6 covers the
   declarations the proofs actually use.
3. **Nothing assumed.** No `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern` or
   kernel-skipping option in any of the 16 Lean files. Finite facts are closed by `decide +kernel`, which is
   a kernel computation and adds no axiom. The other options set are recursion depth, heartbeats and the
   exponentiation threshold.
4. **Fresh rebuild.** All 21 files (the six repository modules and the 15 proof modules) compiled from source
   into an empty folder, each compile in a sandbox with no network, no write access under the home folder and
   read access there to the compiler and libraries only: 21 of 21, no warnings, 51 seconds, then the author's
   audit file (`referee/logs/build.log`).
5. **Statements, by my own audit file** (`referee/RefereeAuditDescent.lean`). It restates the main claims by
   hand, using only the project's definitions and none of the package's, and they typecheck:
   - the small range is proved, not assumed: every positive `x < 36000` reaches 1;
   - for `x ≥ 36000` and `n > 0`, `401·K_n(x) ≤ 253·n` gives a drop below `x` by step `n`;
   - `Collatz.Conjecture ↔ ∀ z ≥ 54000, (z % 36 = 17 ∨ z % 36 = 29) → ∃ n, ¬ 3^(n/12+1) ∣ z+1 ∧ 5·K_n(z) ≤ 3·n`;
   - every such `z` rises once and is below itself at step two;
   - for every `B` there is such a `z`, in the class 29 mod 36 with `3 ∣ z+1` and `¬ 9 ∣ z+1`, whose score is
     positive at every date from 12 to `B` and nonpositive at some later date;
   - on a start that misses 1, arbitrarily late values of its own path are in the two classes and fail the
     condition;
   - the second equivalence, from "score at most 0" to "score at most −2", for `z % 18 ∈ {11, 17}`;
   - `Collatz.NoDivergentOrbits ↔ ∀ m > 0, ∃ n > 0, 3^K_n(m) < 2^n`;
   - the numbers of the write-up's example for `a = 16`, by kernel computation.

   Here `K_n(x)` is `Collatz.Cycles.oddCount x n`, the number of odd inputs among the first `n` shortcut
   steps, which I also checked on small cases. All 33 audited theorems of the package depend on `propext`,
   `Classical.choice` and `Quot.sound` only (`referee/RefereeAuditDescent.out.txt`).
6. **The export is reproduced byte for byte, then replayed.** I exported the author's 31 theorems with every
   dependency from my own build, using the official `lean4export` at tag `v4.33.0` built from source. The
   file has the same size and SHA-256 as the one in the author's log: 85,583,691 bytes,
   `e75d79d3adfaa85ba7d3cff7b07aa2e5c0a9533daee69a00d3297f2dc80fd56c`, 18,034 declarations. Replayed from an
   empty environment, nanoda reports no type-checking error and the Lean 4.33.1 kernel accepts every
   declaration (`referee/logs/nanoda.out.txt`, `referee/logs/replay433.out.txt`). Here the Lean replay uses
   the same kernel version that compiled the proofs, so nanoda is the independent implementation.
7. **Finite facts recomputed with my own script** (`referee/scripts/numeric_checks_desc.py`,
   `referee/logs/numeric_checks.out.txt`):
   - `108001^253 < 2^401 · 36000^253`;
   - below one million there are 26,278 and 26,277 starts in the two classes, the median first qualifying
     dates are 24 and 12, and the latest are 200 at `z = 518921` and 205 at `z = 615017`;
   - all 160,666 eligible `m` below one million reach the two classes and drop by the date the theorems
     give, with largest `r = 18`;
   - the delay family: `p, z, y` for `a = 16` as printed, and the date `a + 3 + ⌊2a/3⌋` of the first score
     at most −2 for `a = 16..40, 64, 128`.

   All agree with the write-up. The author's own script reproduces its recorded output exactly.

The scripts in `referee/scripts/` are the ones run for items 2, 4, 6 and 7. They expect the layout of the
referee's working folder, named in their first lines, and are kept as a record. `build433.sb` is the sandbox
profile with the account name and folders replaced by placeholders.

## The write-up against the Lean statements

Each row of the README's table and each named theorem in `Proof.md` has a matching Lean statement, including
`drop_of_ratio` and `deficit_descent`, which the audit files do not list.

There was one gap between prose and code. The README states the open question with `n ≥ 12·v₃(z+1)`, while
Lean states `¬ 3^(n/12+1) ∣ z+1`. It is closed in this folder: see remark 5 below.

## What it means for the project

This is my assessment, not a check.

- **It is not progress on the conjecture.** The equivalences restate it. The package says so in its first
  line.
- **What is usable.** `drop_by_count` is a clean pointwise criterion with no verified range: at most
  253/401 of odd inputs by some date forces a drop. The constant is 0.630923, against 0.630924 for the best
  this argument allows at 36,000 and 0.630930 for log 2 / log 3. The author notes the idea is classical and
  claims no priority.
- **The negative results are the most useful part.** `top_delay` and `hard_safe` are checked proofs that a
  fixed deadline, and the one-block inverse test, cannot work. In the project's own terms they are kill
  tests for those two searches.

## Remarks made before publication, and what was done

1. **Lead with what is not a reformulation.** Done: a short section at the top of `README.md`.
2. **Reproduction pointed at a scratch folder.** The replay step used `RW21_SCR` and `LEAN_EXPORT`. Done:
   `Replay.py` takes the tools folder from `REPLAY_TOOLS`, and `referee/tools/README.md` gives sources,
   commits and build steps. The replay tool's source is already in this repository.
3. **It can go into the library.** It compiles at the repository's versions and imports only repository
   modules and `ManySmall`. Not done here: moving it under `Collatz/` means renaming modules inside the
   author's Lean files and touching the library's root file, which is for the author and the maintainers to
   decide. Done instead: the six repository modules are no longer copied, and `rebuild.sh` compiles them from
   the repository root.
4. **One copy of `ManySmall.lean`.** Not done: the file is kept so that this pull request and pull request 5
   stay independent. The two copies are byte-identical, and one can go once both are merged.
5. **Make the displayed question the checked one.** Done: `RefereeDescent.time_bound_iff` in
   `referee/RefereeAuditDescent.lean` proves `¬ 3^(n/12+1) ∣ u ↔ ∀ k, 3^k ∣ u → 12·k ≤ n`, and
   `RefereeDescent.top_iff_valuation` restates the equivalence with that bound. "At least 12 times every `k`
   with `3^k ∣ z+1`" is `n ≥ 12·v₃(z+1)` written without the valuation function.

## Changes made for publication

No Lean file of the author was changed. All 16 are byte-identical to the reviewed package.

- `README.md`: a link and a credit line; a section at the top on what does not restate the conjecture; a
  sentence after the displayed question; one sentence on the six repository modules; the commands, now run
  from the repository root; the replay paragraph, rewritten for `REPLAY_TOOLS`; the licence sentence. Each is
  marked † in the file.
- `README.md` and `Proof.md`: three links that pointed at copied repository files now point at the
  repository's own files.
- `rebuild.sh`: the six repository modules are compiled from the repository root instead of from copies, and
  `referee/RefereeAuditDescent.lean` runs after the author's audit file.
- `Replay.py`: the tools folder comes from `REPLAY_TOOLS`, and `LEAN_EXPORT` is optional. The roots and the
  export command are unchanged, so the export digest is unchanged.
- Not carried over: the copies of six repository modules and of the licence; the package's Lake files, which
  were identical to the repository's; `SHA256SUMS`, replaced by one for this folder; compiled objects.
- Added: this note, `referee/` and `.gitignore`.

## Final check of this folder

After these changes the folder was placed in a copy of the repository root, and the published commands were
run as the README says, `REPLAY=1 lake env sh experiments/descent/rebuild.sh`, in the same sandbox with no
network (`referee/logs/final-run.log`, 92 seconds):

- the six repository modules, the 15 proof modules, the author's audit file and the referee's audit file
  compiled with no warning;
- the export has the same size and SHA-256 as before, 85,583,691 bytes and `e75d79d3…fd56c`, so the
  published layout yields the same 18,034 declarations. Nanoda checked them with no errors, the Lean 4.33.1
  kernel accepted every one, and each of the 31 roots depends on `propext`, `Classical.choice` and
  `Quot.sound` only;
- `check_examples.py`, run from the repository root, printed output identical to `examples.log`.

## What this does not show

Two kernels checked the mathematics, and no person read it. Both ran on one machine. I did not examine
whether any of it is new; the author makes no priority claim. `lake exe cache get` was not run: the sandbox
has no network, so the builds used the libraries already on the machine. The build steps in
`referee/tools/README.md` describe how the tools were built and were not run again in that form.
