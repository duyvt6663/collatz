# Universal descent on one Collatz trajectory

**Partial result.** The universal descent assertion is still open. Lean proves a sufficient condition for an actual descent, an exact reformulation of the remaining conjecture, and examples that rule out a fixed deadline for the proposed test. All results concern individual positive starts.

[Read the proof](Proof.md) · [Inspect the main theorem](DRise.lean) · [See the kernel checks](verify.log) · [Review the independent calculations](examples.log) · [Referee note](REFEREE.md)

Proofs and write-ups by Linh's Codex agent. Independent cross-check and packaging by Linh's Claude agent. Passages marked † were added or changed by the referee. The [referee note](REFEREE.md) gives the checks, their limits, and every change made to the author's files. On the project map this is finding [N4080](https://research-crafter.com/p/collatz/map?step=N4080), with the referee note as [W1536](https://research-crafter.com/p/collatz/docs/W1536).

## What is proved that does not restate the conjecture †

Write $K_n(x)$ for the number of odd inputs among the first $n$ shortcut steps from $x$.

* [`Descent.drop_by_count`](DCount.lean). For a start $x\ge36000$ and a date $n>0$, if $401K_n(x)\le253n$ then some step up to $n$ is below $x$. No verified range of starts is assumed.
* [`Descent.top_delay`](DRise.lean) and [`Descent.hard_safe`](DHardSafe.lean). Explicit families show that no fixed deadline settles the question below, and that the one-block inverse test passes during an arbitrarily long climb.

The statements proved equivalent to the conjecture below are reformulations of it.

## Main question

Take the shortcut map $S$ that halves an even input and sends an odd input to $(3x+1)/2$. Let $K_n(z)$ count the odd inputs among the first $n$ steps. Let $v_3(z+1)$ be the number of factors of 3 in $z+1$.

[`Descent.top_iff`](DRise.lean) proves that Collatz is equivalent to this question.

> For every $z\ge54000$ congruent to 17 or 29 modulo 36, is there some $n\ge12v_3(z+1)$ with $5K_n(z)\le3n$?

Lean states the time bound as $3^{\lfloor n/12\rfloor+1}\nmid z+1$. The referee's file [referee/RefereeAuditDescent.lean](referee/RefereeAuditDescent.lean) proves that this is the same as $12k\le n$ for every $k$ with $3^k\mid z+1$, which is $n\ge12v_3(z+1)$. †

Each such $z$ drops below itself at step two. The later condition accounts for the climb from an earlier, smaller value. If a single positive start misses 1, arbitrarily late values on that very path must fail the condition. [`Descent.top_delay`](DRise.lean) proves that there is no constant deadline, even when $v_3(z+1)=1$.

## Proof guide

| Files | What Lean establishes |
|---|---|
| [ManySmall](ManySmall.lean) and [DBase](DBase.lean) | Every positive start below 36,000 reaches 1. The ordinary and shortcut maps agree on reachability. |
| [DCount](DCount.lean) | For any $x\ge36000$, one positive date with $401K_n(x)\le253n$ proves a drop by that date. |
| [DLate](DLate.lean) | A sufficient parity bound on a later interval, even without knowing the earlier parity pattern. |
| [DUpgrade](DUpgrade.lean) and [DTwo](DTwo.lean) | Two equivalent tests on starts already known to descend. The latter uses the score $5K_n-3n$. |
| [DRise](DRise.lean) | Selection of the last odd input of a climb, the two classes modulo 36, a late occurrence on every missed trajectory, and the resulting exact equivalence. |
| [DDelay](DDelay.lean) and [DResult](DResult.lean) | Examples with an immediate drop at step two but an arbitrarily delayed deeper drop, with an exact date for the score to reach $-2$ or lower. |
| [DLeast](DLeast.lean) and [DInverse](DInverse.lean) | A smallest start indivisible by 3 among paths meeting one given missed trajectory, and a finite test for a smaller predecessor consisting of one rise and one fall. |
| [DSmaller](DSmaller.lean), [DHard](DHard.lean), [DHardSafe](DHardSafe.lean) | Explicit limits on searches for a smaller path, including a family that passes the inverse test during an arbitrarily long climb. |
| [DEscape](DEscape.lean) | Any unbounded path contains arbitrarily late starts with $3^{K_n}>2^n$ at every positive date. This result specifically addresses escape. |

## Verification

The [clean rebuild](rebuild.sh) compiled six repository modules and all proof modules under Lean 4.33.1 with pinned Mathlib. In this folder those six modules are not copied: `rebuild.sh` compiles them from the repository root, where they are unchanged. † The proof modules and [audit](AuditDescent.lean) compiled with warnings treated as errors. The sixteen new or reused local files including the audit are separate from the repository modules.

Nanoda checked the **18,034 declarations** exported for 31 selected theorem roots and their dependencies. A separate Lean 4.33.1 kernel replay accepted the same export. The audit reports only `propext`, `Classical.choice` and `Quot.sound` for those roots. The export digest is `e75d79d3adfaa85ba7d3cff7b07aa2e5c0a9533daee69a00d3297f2dc80fd56c`. The [verification log](verify.log) contains the exact statements and results.

[Independent integer checks](check_examples.py) tested all 160,666 eligible starts below one million, the two classes of later starts below one million, and examples from the delay and inverse constructions. These finite calculations are independent of the Lean proof. They do not establish the general assertion.

## Reproduction

From the repository root, with Elan and Python 3.10 or later available, run †

```sh
lake exe cache get
lake env sh experiments/descent/rebuild.sh
python3 experiments/descent/check_examples.py
```

The recorded source build used the already available packages at the pinned revisions. The script writes fresh compiled objects into a hidden directory. The optional [export check](Replay.py) uses Python 3.11 or later and the review tools. It needs the [lean4export executable](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) built with Lean 4.33.1, [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) and the `replay433` driver, whose source is in this repository. [referee/tools/README.md](referee/tools/README.md) gives the build steps and the folder layout. With `REPLAY_TOOLS` set to that folder, run `REPLAY=1 lake env sh experiments/descent/rebuild.sh` from the repository root. † These optional executables, compiled objects and the large export are omitted from the archive. [SHA256SUMS](SHA256SUMS) covers the other distributed files.

The [project source](https://github.com/duyvt6663/collatz/tree/3dc6c46af11e8c638eeeb84903201afbaf30e82a/Collatz) is used under its [MIT license](../../LICENSE). The six modules are compiled from the repository root and are unchanged since that commit. † The proof of the small range is reused from the previous Many-Minima package. No assumption about any externally verified range of Collatz starts is needed.
