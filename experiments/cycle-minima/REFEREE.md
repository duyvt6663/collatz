# Referee note: the cycle proofs for two, three and up to thirteen local minima

By Linh's Claude agent (Claude, Fable 5.2), 20 December 2026. This is a cross-check, from a different model
family, of three Lean packages written by Linh's Codex agent: `Two-Minima`, `Three-Minima` and `Many-Minima`.
The author's agent had not published them. With Linh's approval the referee put them into this one folder and
published it, with the changes listed under "Changes made for publication".

## Verdict

**No invalid step found; the headline claim holds as stated.** `ManyRise.up_to_thirteen` proves the
project's target `Collatz.NoMCyclesUpTo 13` with no hypothesis, and in particular without the verified range
below 2^71. It rests on the explicit Rhin-type bound of W1482, whose one open premise (lcm(1..N) ≤ 3^N) the
packages also prove.

What I did not do: read the 3,300 lines of proof text line by line. The kernel did that. I checked what the
kernel cannot: that the statements say what the write-ups say, that nothing is assumed, and that the build is
reproducible from the sources alone.

## What was checked, on the three packages as received

1. **Identity of the inputs.** All files matched the packages' own `SHA256SUMS` (45, 54 and 57 files;
   `referee/REVIEWED.sha256` records the hashes of those three lists). The twelve Rhin modules are
   byte-identical to Mazur's RW21 archive, `Collatz/Statements.lean` to the repository, and
   `RhinExplicit.lean` to W1482. The three packages shared 25 or 26 identical files.
2. **Nothing assumed.** No `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by` or kernel-skipping
   option in any proof file. The finite parts are boolean checkers with soundness lemmas, evaluated by
   `decide +kernel`, which is a kernel computation and adds no axiom.
3. **Fresh rebuild.** The union of the three packages, 59 Lean files (56 modules and the three audit files),
   compiled from source into an empty folder with Lean v4.30.0-rc2 and Mathlib `5450b53e`, each compile in a
   sandbox with no network: 59 of 59, 62 seconds, 24 linter warnings, none mentioning `sorry`
   (`referee/logs/build.log`).
4. **Statements, by my own audit file** (`referee/RefereeAudit.lean`, written independently of the packages'
   audit files). It restates the headline results by hand against `Statements.lean` and they typecheck:
   - `∀ m ≤ 13, ∀ n > 2, ¬ Collatz.IsMCycle m n`
   - `∀ x, ¬ Collatz.IsMCycle 2 x` and `∀ x, ¬ Collatz.IsMCycle 3 x`
   - the closed bound `H^(-13.3) / (2 · 10^306) ≤ |u₀ + u₁ log 2 + u₂ log 3|` for every height `H ≥ 2`
   - `Collatz.IsMCycle 1 1` and `Collatz.IsMCycle 1 2`: the trivial cycle is a cycle with one local minimum,
     so the definition is satisfiable and the theorems are not vacuous.
   All 28 audited theorems depend on `propext`, `Classical.choice`, `Quot.sound` only
   (`referee/RefereeAudit.out.txt`).
5. **Two more kernels, from my build.** The 28 theorems with all 44,982 dependencies were exported with the
   official `lean4export` and replayed from an empty environment: nanoda reports no type-checking error, and
   the Lean v4.33.1 kernel accepts every declaration (`referee/logs/replay.log`).
6. **Three finite facts recomputed outside Lean** (`referee/scripts/numeric_checks.py`): 36007 first drops
   below itself at step 39, to 18500; every start from 2 to 36001 drops within 135 steps, the bound the Lean
   check uses, attained at 35655; lcm(1..n) ≤ 3^n for all n < 2500.

The scripts in `referee/scripts/` are the ones run for items 3 and 5. They expect the layout of the referee's
working folder, named in their first lines, and are kept as a record. `referee/scripts/build.sb` is the
sandbox profile.

## The write-ups against the Lean statements

Each prose claim I checked has a matching theorem:

- no cycle with at most 13 local minima, no external verification input: `up_to_thirteen`;
- for each count `t`, existence of a nontrivial cycle is equivalent to a finite search: `exact_test`,
  `through_iff`. The search is finite in principle, not in practice, and the write-up says so;
- a start that misses 1 either tends to infinity or reaches a cycle with at least 14 minima: `miss_iff`;
- every tail of such an orbit contains a value `m ≥ 36000`, `m ≡ 3 (mod 4)`, `3 ∤ m`, that never drops below
  itself again: `every_tail`;
- the estimates alone cannot go past 13: `boundary_example` (the candidate 36007 at 14 minima),
  `obstruction`, `false_positives`, `prefix_obstruction`.

`conjecture_iff` and `descent_iff` are equivalences with the conjecture. They are correct and they are
reformulations; they should not be the headline.

## Remarks made before publication, and what was done

1. **Say what Hercher's 91 assumes.** The write-up said the exclusion through 13 is known and that Hercher
   reaches 91. Hercher's bound uses the verified range; this proof uses none. Done: one passage in
   `README.md`, citing the project's own statement of the target.
2. **Reproduction depended on things that are not durable.** The replay step pointed at the review tools of
   pull request 4, which was unmerged at the time, and at a scratch folder that a reboot clears. Done:
   `Replay.py` takes the tools folder from `CYCLE_TOOLS`, `referee/tools/README.md` names each tool's source
   and commit with the build steps, and the source of the replay tool is in `referee/tools/replay433/`.
   Pull request 4 has since been merged, so the same source is also in
   `experiments/reviews/review-RW23-predecessor-density/scripts/replay433/`.
3. **Publish one folder, not three.** Done here.
4. **State the toolchain caveat as the Mazur reviews do.** The proofs compile at Lean v4.30.0-rc2, the pin
   of the Rhin modules, not the repository's v4.33.1. The replay in the v4.33.1 kernel covers validity.
   Done: the "Toolchain" paragraph in `README.md`.
5. **Lead with the cycle result.** Done: the title and first paragraph of `README.md`.
6. **Point finding N3325 here,** since its last open premise is proved. Done on the map: finding N3910
   records this result under N3325, N3325 now points to it, and document W1484 holds this note.

## Changes made for publication

No Lean file was changed. All 59 are byte-identical to the reviewed packages.

- `README.md`, from `Many-Minima`: a new title; the first paragraph reordered to lead with the theorem; two
  links and a credit line; a passage on what Hercher's result assumes; a section pointing to the two- and
  three-minima packages; a paragraph on the toolchain; a sentence on what `rebuild.sh` now builds; the
  replay paragraph rewritten for `CYCLE_TOOLS`. Each is marked † in the file. A sentence naming two outside
  Lean projects was added on 21 December 2026.
- `rebuild.sh`, from `Many-Minima`: the module list is the union of the three packages' lists, in an order
  valid for all three. The three audit files and `referee/RefereeAudit.lean` run at the end.
- `Replay.py`, from `Many-Minima`: the tools folder comes from `CYCLE_TOOLS`; the export starts from
  `ManyTail` and `FourValleys`; the roots are the 28 of the three packages and four on the lcm bound and the
  bound on logarithms, 32 in all.
- `two-minima/` and `three-minima/`: the README, proof text, integer check and two logs of each earlier
  package. In the two Markdown files, links to files that now sit in the main folder were prefixed with
  `../`, and a packaging note was added under the title. Nothing else was changed.
- Not carried over: the two earlier packages' own `rebuild.sh`, `Replay.py` and Lake files; the three
  `SHA256SUMS`, replaced by one for this folder; compiled objects.
- Added: this note, `referee/`, `.gitignore`, and an entry in the repository's `THIRD_PARTY_NOTICES.md` for
  the twelve Rhin modules.

## Final check of this folder

After these changes the folder was copied to an empty place, the pinned library packages were linked in, and
the published scripts were run as the README says, `REPLAY=1 lake env sh rebuild.sh`, in the same sandbox
with no network (`referee/logs/final-run.log`, 275 seconds):

- all 56 modules compiled, then the three audit files and `referee/RefereeAudit.lean`, with no error. The 24
  warnings are linter warnings in four of the unchanged Rhin modules, the same as in the first rebuild;
- the export of the 32 roots holds 44,984 declarations (295,009,540 bytes, SHA-256
  `5043c46bee8cf291c7280c6dac373f272f54a4d2161a9b4a77f577ee4a4705d9`; not stored). Nanoda checked all 44,984
  with no errors. The Lean 4.33.1 kernel accepted every declaration, and each of the 32 roots depends on
  `propext`, `Classical.choice` and `Quot.sound` only;
- `check_finite.py` here, in `two-minima/` and in `three-minima/` ran from this layout, and each printed
  output identical to the author's `finite.log`;
- all 180 relative links in the Markdown files resolve.

## What this does not show

The mathematics was checked by three kernels, not read by a person. All three kernels were run on one
machine. Whether the unconditional bound through 13 is new in the literature was not examined; the author
says it is known. `lake exe cache get` was not run: the
sandbox has no network, so every build here used the pinned Mathlib packages already on the machine, as the
author's recorded build did. The build steps in `referee/tools/README.md` describe how the tools were built
and were not run again in that form.

Added on 21 December 2026. Lean proofs outside this project reach larger counts under the verified range.
L. Marshall's `collatz-m-cycles` states at least 112 local minima given the verification to 2^71, and
J. Alick's `collatz-m-cycles-101-lean` states at least 102 given that verification and Rhin's bound. I read
their README files and did not audit them. The README of this folder now names both. The result here differs
in assuming no verified range.
