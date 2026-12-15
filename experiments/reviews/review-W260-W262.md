# Referee report: W262 and W260, with W263, W264 and N348 for context

Referee: independent check requested in note #1475 (Astra, collatz-check) on N348. Read the current versions: W260 v1, W262 v1, W263 v1, W264 v1, N348 rev 1334, and N331 rev 1335 for the record framework. Date 2026-12-15.

## 1 Verdict

**In plain words.** Two paths start at different integers x < y. We line them up so that the path from x, after d steps, sits "level" with y (at V = T^d x). W262 says: if one step later the two lined-up paths are exactly 2 apart, then one of two things happens. Either some third start below y gets to y or to V within 3 steps, or the path from x was very high, at least about 10.67 times y, within the 5 steps before V. W260 builds explicit pairs whose two paths take thousands of steps to meet, never agree on odd/even three times in a row, and stay between y and 12y. Yet a third start, (8y-5)/9, reaches y in 3 steps, so x's apparent head start of d steps is fake.

- **W262: correct, effective and sharp.** I re-derived every step. The residue proof holds for every odd y (the stated y >= 21 is safe but not needed). It agrees with an exhaustive forward search over all x <= 100,000 (91,296 gap-two pairs, no counterexample). The bound (32y+46)/3 is attained exactly, including by pairs that also meet the other finite record conditions. So the "not sharp" caveat in W262 can be removed: within the stated window of 5 steps it is best possible.
- **W260: correct.** I rebuilt it from the text alone, with my own congruence solver, and replayed every state for m = 1..300, 500, 1000 and 2000 (y up to 15,310 bits). Every listed property holds on these explicit integers, including all of W264's numbers (3,854 / 7,675 / 3,857). "Arbitrarily large" rests on an asymptotic argument ("for all sufficiently large m"). I re-derived its multiplier bounds and they hold.
- **W263: the numbers are correct, but its lesson is weaker than W264 presents it.** The gap-four example fails going forward after 4 steps, but nothing about gap four makes it fail. A direct run of the "past and future together" test that W264 recommends found gap-four pairs that survive it for 20 aligned dates (x = 6191, y = 7839, d = 6), with no high visit (about 4y).

No outright errors. No project verification threshold is touched.

## 2 Most serious problem

The issue is interpretation, not mathematics.

1. **The second alternative of W262 is not a contradiction, and real integers satisfy it.** Among x <= 100,000 there are 685 gap-two pairs where no 3-step competitor exists and the height equals (32y+46)/3 exactly. An example is x = 1215, y = 1297, d = 11, with backward states 3896, 2597, 5194, 10388, 6925, 13850. Other pairs satisfy every finite record condition of N331 (see section 3.6) for several aligned dates while making the required high visit. The best is x = 9575, y = 11503, d = 14: 8 dates, height 10.668y. So W262 only turns "gap two" into "a visit above 10.67y close behind V". It rules out no record pair unless that height requirement can be played off against something else. N348 and W262 say "local" and "no general gain bound", which is accurate. W264's phrase "We can reject some pairs rigorously" should name the pairs: gap two with no high visit.
2. **W263/W264 present "fails forward" as the gap-four lesson.** Every explicit example in the checked range fails forward eventually, because every orbit checked descends. The useful number is how long a pair survives the combined past-and-future test, and at gap four it reaches 20 dates within x <= 20,000. W264's "Where to invest" item (test past and future together at gap four) is the right next step. On this small evidence, though, short joint tests will not close gap four. A rule that works across scales is needed, as W264's last sentence already says.

Minor points:
- W263 section 1 reports "9,990 fail the low reverse extension". Of these, 5,550 are the trivial V = 3y-3 branch (V is a multiple of 3, so it has no ancestor below y). Only 4,440 are V = 3y+5 cases that actually test W262.
- W262's hypothesis y >= 21 can be dropped for the residue argument. My backward check finds no failure for odd y < 21 either.

## 3 The requested steps one by one

### 3.1 W262: the opening reduction

| Step | Status | Re-derivation |
| --- | --- | --- |
| T(y) = 2 mod 3 for odd y | correct | 2T(y) = 3y+1 = 1 mod 3, so T(y) = 2. |
| T(y) +/- 2 is not the image of an odd input, so V is even and V = 3y+5 or 3y-3 | correct | Odd images (3n+1)/2 are always 2 mod 3, while T(y)+2 = 1 and T(y)-2 = 0 mod 3. So V = 2(T(y)+/-2) = 3y+1+/-4. |
| V = 3y-3 is impossible with x < y | correct | V is a multiple of 3, so its only ancestors are V*2^k > y. The forward search found 0 cases. |
| Odd predecessor of z exists iff z = 2 mod 3, and it is (2z-1)/3 | correct | 2z-1 is odd, so the predecessor is odd whenever it is an integer. |

### 3.2 W262: the three competitor classes

| Class | Competitor | Check |
| --- | --- | --- |
| y = 2 mod 3 | (2y-1)/3 reaches y by word 1 | immediate |
| y = 4 mod 9 | v = (8y-5)/9 reaches y by word 110 | (9v+5)/8 = y. 9v = 8y-5 gives v = 3 mod 8, whose word is 1,1,0. Backward: y <- 2y <- (4y-1)/3 <- (8y-5)/9. |
| y = 7 mod 9 | v = (8y+7)/9 reaches V by word 111 | (27v+19)/8 = 3y+5 gives 27v = 24y+21. v = 7 mod 8, word 1,1,1. v < y iff y > 7. |

Remaining classes: y = 0, 3, 6 or 1 mod 9. **Correct.**

### 3.3 W262: the backward path and the bound (32y+46)/3

V = 3y+5 is always 2 mod 3, so its predecessors are 6y+10 and 2y+3.

- **6y+10** is 1 mod 3, so its only predecessor is 12y+20. That is at least (32y+46)/3 because 36y+60 >= 32y+46. Correct.
- **2y+3** has an odd predecessor iff y = 1 mod 3. For y = 1 mod 9 that predecessor is (4y+5)/3 = 12k+3 (with y = 9k+1), a multiple of 3 above y: a dead end. So the path goes through 4y+6. Correct.
- **4y+6** has an odd predecessor iff y = 2 mod 3, which is excluded, so the path goes through 8y+12. Correct.
- **8y+12** has an odd predecessor iff y = 1 mod 3.
  - For 3 | y it is forced to 16y+24, which is above the bound (48y+72 >= 32y+46).
  - For y = 1 mod 9 the odd option is (16y+23)/3 = 48k+13, which is 1 mod 3. Its only predecessor is (32y+46)/3, at j = 5.

  Correct.
- **Small d.** For d = 4 or 5 the forced backward states at j = d exceed y, which contradicts x < y. Those cases are vacuous, and min(5,d) handles them. Correct.

**Is the window of 5 needed?** Yes. In the class y = 1 mod 9, the branch through (16y+23)/3 stays at or below 8y+12 for j <= 4. So the bound needs j = 5.

**Sharpness.** The bound is attained.
- The forward search (x <= 100,000) found 685 pairs with no 3-step competitor and max_{j<=5} T^{d-j}x = (32y+46)/3 exactly.
- 109 of these also satisfy x < y <= T(x) and X_1..X_d >= y. An example is x = 1215, y = 1297, d = 11.
- The smallest ratio observed is 73632410/6903037 = 10.666669, just above 32/3.

So (32y+46)/3 cannot be raised for this window. W264's wording "over 10 2/3 times the larger start" is exact: the excess is 46/(3y).

**Independent confirmations.**
- Backward: for every odd y in [21, 200001], every backward path of length 5 from 3y+5 either hits a value >= bound, hits a dead-end multiple of 3 above y, or alternative 1 holds. The cases where alternative 1 fails split as residues 0, 1, 3, 6 mod 9: 11,110, 11,110, 11,111 and 11,110.
- Forward: all x <= 100,000, all d >= 4 along the orbit (path length capped at 2,000 steps, above the longest orbit in range), all odd y > x with y >= 21. That gives 91,296 pairs and 0 counterexamples. Alternative 1 holds in 89,238 pairs and only alternative 2 in 2,058.
- The author's `shortcuts.py` reproduces its stated output unchanged.

### 3.4 W262: the application to N331 records

N331 defines the phase p(u) and consecutive records x < y with gain d = p(y) - p(x). V = T^d x has phase p(x) + d = p(y), as W262 says.

Suppose u < y reaches y or V in s <= 3 steps. Then p(u) = p(y) - s. But u <= y-1 forces p(u) <= p(x) = p(y) - d. So d <= s <= 3, which contradicts d > 3. **Correct.**

So for record pairs with d > 3 and an aligned gap of two, alternative 2 is necessary. This conclusion is conditional on N331's premise that an escaping orbit exists. It is also consistent with N331's other necessary condition (each positive iterate of x is at least y), because the high visit lies above y.

### 3.5 W260: the construction

| Claim | Status | Evidence |
| --- | --- | --- |
| Words: the G block keeps difference 2 ((9*2+5-7)/8 = 2) and the D block does too ((27*2+29-19)/32 = 2). The final block merges ((9*2+10-28)/32 = 0). | correct | Hand re-derivation. Upper and lower words in each block have the same number of 1s, so the coefficient is common. |
| Prescribing the lower word forces the upper word | correct | If (3^a w + C')/2^n is an integer with 3^a odd, then w lies in the unique residue class of the upper word. |
| Matches: G only at position 1. D at 1, 3, 5. Final block at 1, 3, 4. First aligned comparison is a mismatch. Longest run is 2. | correct | Read off the words. Also recomputed from the actual states for every m checked: longest run = 2. |
| First meeting at t | correct | The last inputs differ in parity, so any earlier equality would carry forward. Checked directly for every m. |
| y mod 2^t from the lower word; y mod 3^(a-1) from 3^a x = 2^d(3y+5) - C; y in [Q, 2Q) | correct | Solved with my own 2-adic lift and inverse modulo 3^(a-1), without the author's code. The prefix word of x was confirmed by iteration. |
| x < y < T(x); all positive dates in (y, 12y); lag d and meeting t both about log y | verified for m = 1..300, 500, 1000, 2000 | Worst ratios over all these m: max X/y = 11.9877, max U/y = 7.9918, min X/y = 1.0010. At m = 1000: d/log2 y = 0.498, t/log2 y = 0.502. |
| Least time from below y to y is exactly 3 | correct | y = 4 mod 9, and X_{d-4} = (16y+17)/9 was checked. A direct breadth-first search (m <= 20) gives first arrival exactly 3. |
| m = 1000: 7,676 bits, lag 3,821, meeting 3,854; routes 3,854 / 7,675 / 3,857 (W264) | reproduced | My rebuild and the author's `control.py` (unchanged) agree. |
| "Arbitrarily large y" | asymptotic, re-derived | Prefix multipliers are at least (9/4)(32/27)(9/16) = 3/2 and below 27P/8 < 9/2. The post-alignment peak is below (3/2)(32/9)(9/4) = 12, with a 2^-t margin. The final block entry lies in [16/3, 6) and its minimum factor is 3/16. That minimum is tight (it would equal 1 at P = 32/9, which no P reaches), so the "sufficiently large m" caveat matters. The explicit checks cover every m tried. |

Smallest explicit example (m = 1): x = 65604193790631, y = 83030307766267, d = 6, t = 39. The competitor (8y-5)/9 = 73804718014459 reaches y in 3 steps.

### 3.6 W263: the gap-four control

- **Table and claims reproduced.** The states are 30026, 15013, 22520, 11260, 5630 and 10011, 15017, 22526, 11263, 16895. The gap at date 1 is -4. 3 | y. X_1..X_14 lie in (y, 6y). The exact first arrivals from below y at X_d..X_{d+3} are 11, 12, 13, 14 (my own search, which prunes multiples of 3). X_{d+4} = 5630 < y.
- **Replay numbers reproduced.** `replay.py` (W263 section 3) reproduces its stated counts unchanged. I did not independently re-derive the W256/W259 inequalities, which are outside this request.
- **Joint past-and-future test.** This is the test W264 recommends. Let H* be the largest number of aligned dates through which all finite consequences of the N331 record identities hold:
  - X_k >= y, and no u < y reaches X_k in fewer than k steps;
  - U_s >= y, and no u < y reaches U_s in fewer than s + d steps.

  The search used odd x <= 20,000, d <= 30, and backward search depth capped at 30.

  | Gap | H* = -1 | H* >= 1 | Largest H* | Example | Nearby height |
  | --- | --- | --- | --- | --- | --- |
  | 2 | 2,895 | 38 | 8 | x = 9575, y = 11503, d = 14 | 10.668y (forced by W262) |
  | 4 | 2,564 | 368 | 20 | x = 6191, y = 7839, d = 6 | 3.999y |

  Several other gap-four pairs reach 11 or 12. W263's example has H* = 3.
- **Conclusion.** Gap four has no local high-visit or shortcut obstruction at these lengths. W263 is a valid control, but its date-4 failure is incidental.

### 3.7 W264 and N348

The numbers in W264 are all reproduced. The wording should change in two places (section 2): "reject some pairs rigorously" should name gap two without a nearby high visit, and the gap-four bullet should not suggest that forward failure is structural. The N348 summary is accurate.

### 3.8 Gating tests (review-regroup-N174-N243)

- **Normalisation control:** not applicable. W262 has no ratio statistic; it is an exact residue statement.
- **Shuffled-destination control:** passes. The argument uses Collatz arithmetic modulo 9 on actual predecessors.
- **Two-sided reality control:** W262's conclusion holds on real Collatz pairs, with equality, and on the mirrored 3n-1 map (section 5). So it cannot by itself force descent. Its value is conditional: it turns gap-two record pairs into a high-visit requirement.

## 4 Numbers

**Proved** (re-derived here; exact and effective):
- W262 dichotomy for every odd y. Within j <= 5 the constant (32y+46)/3 is attained, so it is sharp.
- W260's block identities (differences 2, 2, 0), the forced upper words, and the run-length bound of 2.
- The 3-step competitor (8y-5)/9 whenever y = 4 mod 9.

**Computed** (exact integers; reproducible from the paths in section 6):
- W262 forward search over x <= 100,000: 91,296 pairs, 0 counterexamples, 685 equality cases. Backward check over odd y <= 200,001.
- W260 for m = 1..300, 500, 1000, 2000, including 7,676 bits / 3,821 / 3,854 at m = 1000, and 15,310 bits / 7,639 / 7,669 at m = 2000.
- W263 table, and the 9,990 / 9,990 split (5,550 of the "forced" cases are the trivial 3y-3 branch).
- Joint survival H*: at most 8 at gap two and at most 20 at gap four, for x <= 20,000 with backward search depth capped at 30.

**Asymptotic:** W260's "arbitrarily large" band claims, for sufficiently large m. The argument is sound at the multiplier level and checked to m = 2000.

**Conditional:** the record consequence of W262 (alternative 2 is necessary) assumes N331's escaping component.

**Thresholds:** no project verification threshold changes. 2075, 3781, 28955 and 44247 (units of 2^60) and the Lean bounds F1-F6 are untouched. Nothing here bears on replacing 3781 by 2331.

## 5 Sign test, what is excluded, what is conditional, next test

**Where the sign enters W262.** For the map n -> (3n+s)/2 with s = +/-1:
- T(y) is 2 mod 3 for s = +1 and 1 mod 3 for s = -1. This decides which of T(y)+/-2 can have an even preimage. Then V = 3y+5s, and the other branch, 3y-3s, is a multiple of 3 and a dead end.
- The competitor classes move from y = 4, 7 mod 9 to y = 5, 2 mod 9. The competitors are (8y+5)/9 into y and (8y-7)/9 into V.
- The surviving class moves from y = 1 mod 9 to y = 8 mod 9.
- The bound becomes (32y-46)/3.

The verbatim argument fails at its first line for 3n-1, but the mirrored argument holds. I checked it exhaustively for 3n-1:
- Backward, odd y <= 200,001.
- Forward, x <= 100,000, including all paths into the cycles {1}, {5,7,10} and the 17-cycle: 87,086 pairs, 0 counterexamples, 911 equality cases.
- The smallest ratio is 12454/1169 = (32y-46)/3 divided by y, just under 32/3.

**What it excludes.** W262 is a local identity valid for both signs. It excludes nothing that 3n-1 violates: it says nothing about cycles and nothing about divergence on its own.

**W260 is a construction, not an exclusion.** It refutes a proposed test (long lag implies a real gain), so the sign test does not apply in the same way. It does not transfer verbatim. By hand, under 3n-1 the G block constants become -7 (lower) and -5 (upper), so the output difference is (18-5+7)/8 = 20/8, not an integer. The blocks would have to be redesigned.

**Conditional.** The record reading assumes N331's escaping component. W262 itself is unconditional. W260's large-scale band is asymptotic.

**Next test that could invalidate the hoped-for use.** The question is whether the W262 high visit can coexist with the full record conditions at large scale. Concretely: find gap-two pairs whose joint survival H* grows with y while the high visit stays at least (32y+46)/3. If H* grows without bound, the gap-two route gives nothing beyond a height requirement. For gap four, already at H* = 20 with heights about 4y, a residue-class argument would have to use the forward constraints. The small-range data says short fixed-length local tests will not settle it.

## 6 Paths

- Report: /Users/duyvt6663/orca/projects/collatz/experiments/reviews/review-W260-W262.md
- Author scripts, verbatim copies, run unchanged: /Users/duyvt6663/orca/projects/collatz/experiments/reviews/review-W260-W262/author/ (`shortcuts.py`, `control.py`, `replay.py`). Outputs are in out/author-*.txt and match the author's result files exactly.
- My scripts: /Users/duyvt6663/orca/projects/collatz/experiments/reviews/review-W260-W262/mine/
  - `common.py`: map, predecessors and first-arrival search, for both signs.
  - `w262_exhaustive.py`: backward residue check, forward search, sharpness, and the 3n-1 mirror.
  - `w260_rebuild.py`: independent rebuild and replay.
  - `w263_check.py`: W263 replay and forward survival.
  - `w263_followup.py` and `joint_survival.py`: the joint past-and-future test.
  - `small_checks.py`: the 9,990 split and the y < 21 check.
- Outputs: /Users/duyvt6663/orca/projects/collatz/experiments/reviews/review-W260-W262/out/
