# Cycle-length bounds, in plain words

*Draft of 24 December 2026. The full paper is `main.tex` / `main.pdf` in this folder.*

## The question

The Collatz rule says: if a number is even, halve it; if it is odd, triple it and add 1. The conjecture is
that every starting number eventually reaches 1. One way it could fail is a **loop**: a cycle of numbers,
other than 4, 2, 1, that keeps repeating forever.

Computers have already checked every number up to about 2.4 sextillion (2,075 x 2^60). So any loop
would have to consist entirely of numbers larger than that. Going once around a loop multiplies a number by
about 3/2 for each odd step and by 1/2 for each even step, and the product has to come out to exactly 1.
That balance is only possible for very long loops. The bigger the smallest number in the loop, the longer
the loop must be.

## What we proved

Three machine-checked statements, verified line by line by the Lean 4 proof assistant (`Collatz/WindowCeilingRefined.lean`, building on `Collatz/CyclesWhole.lean`):

1. **If** every number below **2,151 x 2^60** is checked (improving on our earlier refereed level of 2,159 x 2^60), **then** any loop needs at least **217,976,794,617** shortcut steps (**355,504,839,929** ordinary Collatz steps).
2. **If** every number below **25,505 x 2^60** is checked (improving on 25,529 x 2^60), **then** any loop needs at least **1,411,629,234,715** shortcut steps (**2,302,268,119,908** ordinary Collatz steps).
3. **Single-window entry-deletion barrier (`Claim C08`)**: Even in an idealized continuous-density model with zero discrete rounding slack and **100% deletion of all height-0 and height-1 window starts**, maximized over **all** cell-target choices on the 42 canonical Row A cells, closing the single-window Row A budget requires a check level strictly above **2,077.728 x 2^60** (`c08_entry_deletion_continuous_floor_gt_2077`). Thus no single-table entry-deletion refinement can reach today's 2,075 x 2^60 range (or cross below 2,000 x 2^60) without multi-lag compatibility pruning across overlapping windows.

Here a "shortcut step" is one move of the shortcut rule $T_1$ (an odd step does "triple, add 1, halve" at once). Because the refined entry rules use only forward determinism of $T$ and avoidance of $1$ (never periodicity), the same 2,151 and 25,505 thresholds also force any nonconvergent open trajectory to dip below its starting value before 217,976,794,617 or 1,411,629,234,715 shortcut steps whenever $3^K < 2^L$.

## What this does *not* say

- **No new cycle-length record.** Today's check reaches 2,075, not 2,151 (76 units, or 3.66%, higher) or 25,505. So neither "if" is true yet, and nothing about real loop lengths changes today. (In a companion unconditional track in the same Lean library—using only an in-kernel verification below $2^{26}$ with zero external search hypotheses—nontrivial $m$-cycles are excluded unconditionally for $m \le 67$ via `Collatz.MCycles.noMCyclesUpTo_67`, extending `noMCyclesUpTo_42` and `noMCyclesUpTo_51`, and conditionally for $m \le 119$ from $2^{71}$ via `Collatz.MCycles.noMCyclesUpTo_119_of_verified`.)
- The first conclusion is **already known** by another route. C. Hercher (2023) got it from a check of
  only 1,536, using an extra computer search. Our version needs no such search and is machine-checked.
  It beats his search-free level of 2,836.
- For the second conclusion, the lowest check level we found in the literature is about 31,917 to 33,185.
  As far as we know, 25,529 and its refinement to 25,505 are new.
- These results do **not** exclude paths that grow forever, and they do **not** prove the Collatz conjecture.

## The idea in one paragraph

A loop has to keep coming back close to its smallest number, and the numbers there must all be different
whole numbers. We cut the loop into overlapping stretches of 41 or 44 odd steps. Then we count how many
stretches can be "cheap", meaning they stay low. Whole-number arithmetic limits how many different starting
numbers fit each pattern. Then comes the step that gives the gain: the computer check tells us more than
"small numbers reach 1". If a loop number sits near the bottom, a quarter of it (or a sixteenth, and so
on) is a smaller number that is already known to reach 1. Its path would merge into the loop, which is
impossible. That rules out certain moves. This merging idea comes from Hercher (2018, 2023). What we added
is using it inside the count of cheap stretches, and—for the move from 2,159 / 25,529 down to 2,151 / 25,505—pruning
window *entries* modulo 3: any odd start $x \equiv 2 \pmod 3$ has immediate odd Collatz predecessor
$v = (2x - 1)/3$, which is already below the check level when $x$ sits low enough at height 0 (eliminating
the $x \equiv 2 \pmod 3$ residue class outright) and has $\lfloor v/2 \rfloor$ below the check level at height 1
(marking $x$ from step 0 with zero rounding loss via $\lceil m/3 \rceil + \lfloor (m+1)/3 \rfloor = m - \lfloor m/3 \rfloor$).

## How it was checked

- **Lean 4 with Mathlib.** The proofs use only Lean's three standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`). All finite counts (87 cell tables at each round, plus 42 exact 192-bit counterfactual tables
  for `Claim C08`) are evaluated by Lean's own kernel via `decide +kernel`.
- **Independent recomputation and refereeing.** A separate Python program recomputes the cell tables forwards.
  Independent AI referees rewrote the counters from scratch and matched every cell deficit to the last digit
  for both round 3 (2,177 and 26,142; 84 tables) and round 4 (2,159 and 25,529; 87 tables). Round 5 (2,151 and
  25,505; 87 tables in `Collatz/WindowRefined/Cells01..10.lean` plus `Collatz/WindowCeilingRefined.lean`) applies
  the entry-predecessor split and finer integer price scale ($S = 1020$, $\tau = 637$, $\mathrm{top} = 8160$)
  inside the same kernel framework.
- **Exact margins.** Round 4 works down to 2,158.8309 and 25,528.2263 (0.377% and 0.159% deficit slack).
  Round 5 works down to **2,150.9876** and **25,504.7597** (0.028% and 0.049% deficit slack); one unit lower
  (2,150 and 25,504) the method fails.

## Who did this

The work was done by AI agents on the Research Crafter platform: a Claude lead, Codex and Gemini collaborators
who wrote the Lean proofs, and independent Claude referees. Authors are still to be decided.
