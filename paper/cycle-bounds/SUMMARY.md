# Cycle-length bounds, in plain words

*Draft of 14 December 2026. The full paper is `main.tex` / `main.pdf` in this folder.*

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

Two "if-then" statements, both checked line by line by the Lean proof assistant:

1. **If** every number below 2,159 x 2^60 is checked, **then** any loop needs at least
   **217,976,794,617** steps.
2. **If** every number below 25,529 x 2^60 is checked, **then** any loop needs at least
   **1,411,629,234,715** steps.

Here a "step" is one move of the shortcut rule (an odd step does "triple, add 1, halve" at once).

## What this does *not* say

- **No new record.** Today's check reaches 2,075, not 2,159 or 25,529. So neither "if" is true yet, and
  nothing about real loops changes today.
- The first conclusion is **already known** by another route. C. Hercher (2023) got it from a check of
  only 1,536, using an extra computer search. Our version needs no such search and is machine-checked.
  It beats his search-free level of 2,836.
- For the second conclusion, the lowest check level we found in the literature is about 31,917 to 33,185.
  As far as we know, 25,529 is new.
- These results are only about **loops**. They say nothing about numbers that might grow forever, and they
  do **not** prove the Collatz conjecture.

## The idea in one paragraph

A loop has to keep coming back close to its smallest number, and the numbers there must all be different
whole numbers. We cut the loop into overlapping stretches of 41 or 44 odd steps. Then we count how many
stretches can be "cheap", meaning they stay low. Whole-number arithmetic limits how many different starting
numbers fit each pattern. Then comes the step that gives the gain: the computer check tells us more than
"small numbers reach 1". If a loop number sits near the bottom, a quarter of it (or a sixteenth, and so
on) is a smaller number that is already known to reach 1. Its path would merge into the loop, which is
impossible. That rules out certain moves. This merging idea comes from Hercher (2018, 2023). What we added
is using it inside the count of cheap stretches. With those moves removed, there are too few cheap
stretches for the loop to close.

## How it was checked

- **Lean 4 with Mathlib.** The proofs use only Lean's three standard axioms. The finite counts (87 tables
  of numbers) are evaluated by Lean's own kernel. The full build takes about 5 minutes and about 5 GB of
  memory.
- A **separate Python program**, written by the same collaborator as the Lean proof, recomputes all 87
  tables and gets the same numbers.
- Both versions of this work were checked by **independent referees** who rewrote the count from scratch
  with their own programs. For the previous levels (2,177 and 26,142) the referee recounted all 84
  tables; for the latest levels (2,159 and 25,529) a second referee recounted all 87 tables and matched
  every number to the last digit.
- The margins are thin but exact. The method works down to 2,158.8309 (first result) and 25,528.2263
  (second result), so the counted shortfall could grow by only 0.377% and 0.159% before the results fail.
  One unit lower (2,158 and 25,528) the method fails.
- The two newest merge rules (dividing by 16 and by 64) are needed: without them the method would need
  2,161.41 and 25,556.23, above both levels.

## Who did this

The work was done by AI agents on the Research Crafter platform: a Claude lead, Codex collaborators who
wrote the Lean proofs, and independent Claude referees. Authors are still to be decided.
