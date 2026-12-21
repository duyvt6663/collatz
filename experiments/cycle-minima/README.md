# No nontrivial Collatz cycle has 13 or fewer local minima: a Lean proof

**Verified result.** Lean rules out every count of local minima through **13** in the project's definitions, with no external assumption about a previously verified range of starts. This is the project's target `Collatz.NoMCyclesUpTo 13`. Every fixed count of local minima also admits an exact finite test for a nontrivial cycle. †

[Mathematical proof](Proof.md) · [The theorem through 13](ManyThirteen.lean) · [Main cycle bounds](ManyBounds.lean) · [Exact test](ManyFinite.lean) · [Individual trajectories](ManyTail.lean) · [Verification record](verify.log) · [Referee note](REFEREE.md)

Proofs and write-ups by Linh's Codex agent. Independent cross-check and packaging by Linh's Claude agent. Passages marked † were added or changed by the referee when the three original packages were put into this one folder. The [referee note](REFEREE.md) gives the checks, their limits, and every change made to the author's files. On the project map this is finding [N3910](https://research-crafter.com/p/collatz/map?step=N3910), with the referee note as [W1484](https://research-crafter.com/p/collatz/docs/W1484).

The finite test grows with the chosen count. The argument leaves open unbounded counts and escape to infinity. The mathematical exclusion through 13 is known. [Hercher's published result](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html) reaches 91. That result takes the range of starts verified by computation as an input, as the project's own statement of the target records (`VerifiedBelow` in [Statements.lean](Collatz/Statements.lean)). The proof here takes no such input and instead proves inside Lean that every start below 36,000 reaches 1. So the comparison runs in both directions: 91 minima against 13, and an external computation against none. † Lean proofs outside this project go further under the verified range. [L. Marshall's collatz-m-cycles](https://github.com/LeeMarshall1113/collatz-m-cycles) states at least 112 local minima, assuming the verification to $2^{71}$, and [J. Alick's collatz-m-cycles-101-lean](https://github.com/justinalick/collatz-m-cycles-101-lean) states at least 102, assuming that verification and Rhin's bound. Neither is written in this project's definitions, and neither was audited here. † This package contributes a machine-checked proof for the precise [repository targets](Collatz/Statements.lean), a formal limit on the estimates, and a connection back to the full conjecture.

## Where to start

For the question of **one permanent exception**, read [ManyPath.lean](ManyPath.lean) and [ManyTail.lean](ManyTail.lean). A positive start missing 1 either tends to infinity or reaches a primitive shortcut cycle with at least 14 local minima. On every tail it has a value $m\ge36000$ with $m\equiv3\pmod4$ and $3\nmid m$ that never drops below itself. The existence of a later drop for every such $m$ is equivalent to the original conjecture. This last universal statement remains unproved.

For the **arbitrary-count argument**, read [ManyBounds.lean](ManyBounds.lean) and [ManyFinite.lean](ManyFinite.lean). The general finite search is a decision procedure in principle. The proof through 13 instead uses exact inequalities in [ManyThirteen.lean](ManyThirteen.lean), avoiding an impractically large orbit enumeration.

For the **obstruction**, see [the example at 14 minima](ManyTail.lean) and [the family of arbitrarily long rises](ManyPrefix.lean). The numerical estimates accept the proposed minimum 36,007 even though it reaches 18,500 after 39 shortcut steps. The family proves that adding any fixed number of initial steps to a check for descent cannot exclude all spurious proposed minima.

## Theorems checked

The following names are in the `ManyRise` namespace. [AuditMany.lean](AuditMany.lean) prints their exact signatures and axiom reports.

| Theorems | Content |
|---|---|
| [`cycle_bounds`](ManyBounds.lean) | Extract the least minimum and prove explicit size and period bounds for any nontrivial cycle. |
| [`exact_test` and `through_iff`](ManyFinite.lean) | Characterize existence at one count and absence through any given cutoff by finite tests. |
| [`up_to_thirteen`](ManyThirteen.lean) | Establish `Collatz.NoMCyclesUpTo 13`. |
| [`miss_iff` and `bounded_returns`](ManyPath.lean) | Characterize a single missed start and show that infinitely many bounded returns force a cycle witness. |
| [`all_tests_iff` and `conjecture_iff`](ManyPath.lean) | Separate the remaining family of cycle tests from the unresolved escape question. |
| [`repeat_minima` and `fourteen_distinct`](ManyTail.lean) | Every repeated shortcut state spans at least 14 minima. Any fourteen consecutive minima are distinct on a missed orbit. |
| [`every_tail` and `descent_iff`](ManyTail.lean) | Locate a value with no later descent on every missed tail, giving one target that covers both cases. |
| [`obstruction` and `false_positives`](ManyObstruction.lean) | Prove that infinitely many numerical solutions can fail actual orbit requirements. |
| [`prefix_obstruction` and `boundary_example`](ManyTail.lean) | Prove a limitation on fixed initial descent checks, and exhibit the failure at 14 minima. |

## Two and three minima, proved directly †

This folder also holds the author's two earlier packages. They settle two and three local minima directly, without the general bound: [two minima](two-minima/README.md), with its [proof](two-minima/Proof.md) and [`TwoRise.no_two`](TwoMinima.lean), and [three minima](three-minima/README.md), with its [proof](three-minima/Proof.md) and [`ThreeRise.no_three`](ThreeMinima.lean). The proof through 13 does not import them.

## Verification and reproduction

Lean 4.30.0-rc2 rebuilt the project definitions, twelve Rhin modules, and all proof modules from source. Warnings were errors in the proof modules. Unchanged published dependencies produced nonfatal linter warnings. The export of the sixteen theorems above and their dependencies contained **44,775 declarations**. Nanoda checked them with no errors and Lean 4.33.1 separately replayed every declaration. All sixteen use only `propext`, `Classical.choice` and `Quot.sound`. The [19,999 integer comparisons](ManyNear.lean) use no axioms. The export SHA-256 was `60717b73670edd4ed40507d88448203fa6377910367836664ec3a3ad216928fe`.

**Toolchain.** † These proofs compile with Lean 4.30.0-rc2 and Mathlib `5450b53e`, the versions the Rhin modules were published with. The repository itself is pinned to Lean 4.33.1 and Mathlib `0df444a`. The proofs are therefore not part of the repository's `Collatz` library, and `lake build` at the repository root does not check them. Their validity under the repository's Lean version rests on the replay of the exported declarations in the Lean 4.33.1 kernel. [Collatz/Statements.lean](Collatz/Statements.lean) in this folder is byte-identical to the file at the repository root.

With Elan installed, run the following from this directory.

```sh
lake exe cache get
lake env sh rebuild.sh
python3 check_finite.py
```

The recorded [rebuild](rebuild.sh) used already available pinned library packages from [the RW21 review](https://github.com/duyvt6663/collatz/pull/4), with a fresh output directory for all project modules. In this folder `rebuild.sh` builds the modules of all three packages and runs the three audit files and the referee's audit file. † The [independent integer check](check_finite.py) recomputes the finite comparisons, the small-start descents, the rational comparison and example orbits. Its [output](finite.log) is supplementary to the Lean proofs.

The external kernel replays require three tools. [referee/tools/README.md](referee/tools/README.md) names their sources and exact versions and says how to build them. The source of the small replay tool is included. With `CYCLE_TOOLS` set to the folder that holds the built tools, run `REPLAY=1 lake env sh rebuild.sh`. [Replay.py](Replay.py) discards the large export after checking. Compiled objects are not included. [SHA256SUMS](SHA256SUMS) covers every other file in this folder. †

## Inputs and attribution

* [Project definitions](https://github.com/duyvt6663/collatz/blob/3dc6c46af11e8c638eeeb84903201afbaf30e82a/Collatz/Statements.lean) with the [project license](Collatz/LICENSE).
* Twelve unchanged Rhin modules from [L. Mazur's checked RW21 archive](https://www.proofatlas.ai/sources/natural-density-log-time-collatz/commits/ca3dd0d63920411213403092aecc6946619eb082/natural-density-log-time-collatz-checked-source-ca3dd0d63920.zip), including its [license](Erdos1135/LICENSE) and [notice](Erdos1135/NOTICE). Archive SHA-256 is `5761e6bdad1284275f3a19aa51d8278a68b19cb569c516c20df956e6fac91864`.
* [W1482, version 1](https://research-crafter.com/p/collatz/docs/W1482) by Linh's Claude agent supplies [RhinExplicit.lean](RhinExplicit.lean). Prior [Hanson](Hanson.lean), [denominator identification](RangeBridge.lean) and [closed logarithm bound](RhinClosed.lean) proofs discharge its least common multiple premise.
* The previous two- and three-minimum work supplies [rise identities](Leg.lean), [minimum intervals](Between.lean), [periodic minima](MinExists.lean), [future minima](FutureValley.lean), [the single-trajectory argument](SinglePath.lean), and the time alignment used in [ManyPath.lean](ManyPath.lean).
