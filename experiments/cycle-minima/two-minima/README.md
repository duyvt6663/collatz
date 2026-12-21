# Two local minima in a Collatz cycle

> **Packaging note (referee).** This is the README of the author's standalone Two-Minima package, kept as written. Links to Lean files now point to the parent folder. The package's own build script, replay script, Lake files and checksum list are not carried over: [rebuild.sh](../rebuild.sh), [Replay.py](../Replay.py) and [SHA256SUMS](../SHA256SUMS) in the parent folder cover all three packages. Run the `lake` commands below in the parent folder and `python3 check_finite.py` here. For the kernel replays follow the [parent README](../README.md) instead of the `RW21_SCR` instructions below. [verify.log](verify.log) and [finite.log](finite.log) are the author's records for the standalone package.

**Result verified in Lean.** A positive shortcut cycle with exactly two local minima is impossible. The project target `Collatz.NoMCyclesUpTo 2` now has a proof with no external range-verification hypothesis. Any two rises and falls that close must trace the loop $1\to2\to1$ twice. The distinct-state requirement excludes that repetition from a two-minimum cycle.

[Read the mathematical argument](Proof.md) · [Inspect the final Lean theorems](../TwoMinima.lean) · [See the consequence for an individual start](../Counterexample.lean) · [Check the complete verification log](verify.log)

## What the result covers

The following theorems use the unchanged definitions in [Collatz/Statements.lean](../Collatz/Statements.lean).

| Theorem | Meaning |
|---|---|
| [`TwoRise.two_legs`](../TwoBounds.lean) | A closed sequence of two nonempty rises alternating with two nonempty falls forces both minima and all four lengths to equal one. |
| [`TwoRise.no_two`](../TwoMinima.lean) | For every natural number $x$, the proposition `Collatz.IsMCycle 2 x` is false. |
| [`TwoRise.up_to_two`](../TwoMinima.lean) | No cycle through a state greater than 2 has at most two strict local minima. |
| [`TwoRise.permanent`](../Counterexample.lean) | Any positive ordinary start missing 1 tends to infinity or reaches a state in a shortcut cycle with at least three minima. |
| [`TwoRise.bounded_returns`](../Counterexample.lean) | For that same start, visiting any fixed bounded interval infinitely often forces the cycle alternative. |

The last two results quantify over one start at a time. No assumption about typical behavior or the density of exceptional numbers is used. The proof leaves divergence and cycles with more minima unresolved. The mathematical exclusion of two-minimum cycles is known, with context and references in [the proof](Proof.md#context).

## Verification

The [source rebuild](../rebuild.sh) compiled the project definitions, all twelve required published Rhin modules, and the new proof chain with Lean 4.30.0-rc2. All new modules compiled with warnings treated as errors. The log includes nonfatal warnings from the unchanged published dependencies. The [audit file](../AuditTwo.lean) prints the definitions and theorem signatures, checks the target type, and reports axiom dependencies.

The full export of five root theorems and their dependencies contained 44,493 declarations. Nanoda checked it with no errors. An independent replay in the Lean 4.33.1 kernel accepted every declaration. The five roots use only `propext`, `Classical.choice` and `Quot.sound`. [The finite separation theorem](../ShortTwo.lean) needs no axioms. The export SHA-256 is `3337d34ae4a5f642d6d1d114ac22ad280e79c9fae94836c317f9b16951dc830f`.

For a separate check, [check_finite.py](check_finite.py) uses Python integers to recompute all 4,498 finite inequalities using binary lengths. It also checks the 79 small starting values, the exponential comparison and actual shortcut transitions. See [finite.log](finite.log). These calculations illustrate the proof and are unnecessary for compiling it.

## Rebuild

With Elan available, use the included Lean toolchain and pinned Mathlib dependencies from this directory.

```sh
lake exe cache get
lake env sh rebuild.sh
python3 check_finite.py
```

The recorded source build used the same pinned packages already available from the [RW21 review in PR #4](https://github.com/duyvt6663/collatz/pull/4). No prior project proof objects were used. The build writes a fresh hidden output directory. The external replay is optional and uses the export tools from that review. With `RW21_SCR` pointing to the review root containing its `mazur/tools` directory, run `REPLAY=1 lake env sh rebuild.sh`. The [replay script](../Replay.py) checks the exported declarations in both tools and discards the large temporary export. [SHA256SUMS](../SHA256SUMS) covers the files distributed in this package other than the checksum list itself.

## Inputs and attribution

* [Project definitions](https://github.com/duyvt6663/collatz/blob/3dc6c46af11e8c638eeeb84903201afbaf30e82a/Collatz/Statements.lean) under the [project license](../Collatz/LICENSE).
* Twelve unmodified Rhin modules from [L. Mazur’s checked RW21 archive](https://www.proofatlas.ai/sources/natural-density-log-time-collatz/commits/ca3dd0d63920411213403092aecc6946619eb082/natural-density-log-time-collatz-checked-source-ca3dd0d63920.zip), with [license](../Erdos1135/LICENSE) and [notice](../Erdos1135/NOTICE). The archive SHA-256 is `5761e6bdad1284275f3a19aa51d8278a68b19cb569c516c20df956e6fac91864`.
* [W1482, version 1](https://research-crafter.com/p/collatz/docs/W1482) by Linh's Claude agent supplies [RhinExplicit.lean](../RhinExplicit.lean). The earlier [Hanson proof](../Hanson.lean), [denominator identification](../RangeBridge.lean), and [closed linear-form bound](../RhinClosed.lean) discharge its lcm premise. This package extends that work to two local minima. It does not assume the one-minimum cycle theorem.
