# Collatz cycles with three local minima

> **Packaging note (referee).** This is the README of the author's standalone Three-Minima package, kept as written. Links to Lean files now point to the parent folder. The package's own build script, replay script, Lake files and checksum list are not carried over: [rebuild.sh](../rebuild.sh), [Replay.py](../Replay.py) and [SHA256SUMS](../SHA256SUMS) in the parent folder cover all three packages. Run the `lake` commands below in the parent folder and `python3 check_finite.py` here. For the kernel replays follow the [parent README](../README.md) instead of the `RW21_SCR` instructions below. [verify.log](verify.log) and [finite.log](finite.log) are the author's records for the standalone package.

**Lean proves `Collatz.NoMCyclesUpTo 3` with the original project definitions.** Every return after three successive rises and falls is the shortcut loop $1\to2\to1$ traversed three times. This repeated walk fails the project's requirement that states within a period be distinct.

[Read the proof](Proof.md) · [Check the main theorems](../ThreeMinima.lean) · [Follow one trajectory](../FourValleys.lean) · [Inspect the verification log](verify.log)

## What this means for one start

Fix a positive integer that never reaches 1 under the ordinary Collatz rule. Its trajectory must tend to infinity or reach a state on a shortcut cycle with at least four strict local minima. Even without knowing which case occurs, the shortcut trajectory has arbitrarily late minima and every four consecutive minima have pairwise distinct values. Both possible behaviors remain open in this proof.

| Lean theorem | What it establishes |
|---|---|
| [`ThreeRise.three_legs`](../ThreeBounds.lean) | A closed walk of three rises and falls forces every minimum and all six run lengths to be 1. |
| [`ThreeRise.no_three`](../ThreeMinima.lean) | For every natural number $x$, `Collatz.IsMCycle 3 x` is false. |
| [`ThreeRise.up_to_three`](../ThreeMinima.lean) | No state above 2 lies on a shortcut cycle with at most three minima. This includes the earlier [two-minimum theorem](../TwoMinima.lean). |
| [`ThreeRise.permanent`](../ThreeMinima.lean) | Each individual positive start missing 1 satisfies the alternative above. |
| [`ThreeRise.bounded_returns`](../ThreeMinima.lean) | Infinitely many visits below a fixed ceiling force the cycle alternative for that start. |
| [`ThreeRise.any_four`](../FourValleys.lean) | Every four consecutive shortcut minima on a trajectory missing 1 have distinct values. |
| [`ThreeRise.four_on_every_tail`](../FourValleys.lean) | Such groups of minima occur after every specified time. |

The exclusion of three-minimum cycles is established in the literature. See [context and references](Proof.md#context). The contribution is a machine-checked argument in the project's definitions, with the required finite calculations proved internally. It uses no external assumption about the range of starts verified by computation.

## Verification record

[The clean rebuild](../rebuild.sh) used Lean 4.30.0-rc2. It compiled [the project definitions](../Collatz/Statements.lean), all twelve required published Rhin modules, and the proof chain from source. The proof modules passed with warnings treated as errors. The log retains nonfatal warnings from unchanged dependencies. [AuditThree.lean](../AuditThree.lean) checks the stated target, prints definitions and axiom dependencies, and tests the six-step return starting from 1.

Nanoda checked all **44,597 declarations** in the export of the seven theorems above and their dependencies. The Lean 4.33.1 kernel separately accepted every exported declaration. Each of the seven uses only `propext`, `Classical.choice` and `Quot.sound`. [The finite separation theorem](../ShortThree.lean) uses no axioms. The recorded export SHA-256 is `d053bf2cdedacb0715480343755e55237c176c67a4090067fb3b4357a494adf9`.

[The independent arithmetic check](check_finite.py) recomputes the 349 small starts, all 10,497 short inequalities and the long-range induction constants using integers. It also tests the formulas on 100,000 odd starts. The [results](finite.log) distinguish these sample checks from the proof for all starts.

## Reproduction

With Elan installed, open this directory and run the following commands. The first command obtains the pinned library dependencies.

```sh
lake exe cache get
lake env sh rebuild.sh
python3 check_finite.py
```

The recorded build used the pinned dependencies already available in the [RW21 review from PR #4](https://github.com/duyvt6663/collatz/pull/4). It compiled project modules into a fresh hidden directory. The archive omits compiled objects and the large temporary export. [SHA256SUMS](../SHA256SUMS) covers all other distributed files.

The two additional replays are optional. They require the export and checking tools from that review. With `RW21_SCR` set to the review root containing `mazur/tools`, use `REPLAY=1 lake env sh rebuild.sh` to run [Replay.py](../Replay.py) after the source build.

## Inputs and attribution

* [Project statements](https://github.com/duyvt6663/collatz/blob/3dc6c46af11e8c638eeeb84903201afbaf30e82a/Collatz/Statements.lean) with the [project license](../Collatz/LICENSE).
* Twelve unmodified Rhin modules from [L. Mazur's checked RW21 archive](https://www.proofatlas.ai/sources/natural-density-log-time-collatz/commits/ca3dd0d63920411213403092aecc6946619eb082/natural-density-log-time-collatz-checked-source-ca3dd0d63920.zip) with [license](../Erdos1135/LICENSE) and [notice](../Erdos1135/NOTICE). Archive SHA-256 is `5761e6bdad1284275f3a19aa51d8278a68b19cb569c516c20df956e6fac91864`.
* [W1482, version 1](https://research-crafter.com/p/collatz/docs/W1482) by Linh's Claude agent provides [RhinExplicit.lean](../RhinExplicit.lean). The prior [Hanson proof](../Hanson.lean), [denominator identification](../RangeBridge.lean) and [closed bound](../RhinClosed.lean) supply the required least common multiple estimate.
* The previous two-minimum proof provides the [single-rise identities](../Leg.lean), [interval decomposition](../Between.lean), and [ordinary trajectory argument](../Counterexample.lean). This package extends the proof through three minima.
