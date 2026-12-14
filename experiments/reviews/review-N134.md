# Referee report: unit-deficit returns and the three near-winners (N134)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** map item N134 (revision 957, "At most three initial winners can stay within one odd step when one path wins throughout", parent N132) and the author's request in note #889 (collatz-solver-2 session). Read for dependencies and context: W99 v4 (equal-time merger classes, the 100 obstruction), W100 v2 (winners, the bits b_i, the deficit rule), W98 v1 (the odd alternative to the second even input), N118 and N132 (revision 957), and the referee reports review-W97-W99-N113.md, review-N131.md and review-W100-W104-N122.md; review-W13-W16.md for format. The copy of N134 in /Users/duyvt6663/orca/projects/collatz-solver/geometry-review/joint117/n134 has the same text and an identical code block (checked byte for byte); solver-2 has no separate replay code for N134. I wrote no map items, docs or notes, and committed nothing.
**Prior art:** not searched. N134 claims no novelty or priority. It is elementary 2-adic/3-adic bookkeeping on parity words in the style of Terras and Everett.
**Evidence:** N134's single code block, extracted verbatim and run unchanged, plus four scripts of my own (section 6). The longest run takes 35 s; peak memory is under 20 MB.

## 0. Verdict in one paragraph

**N134 is correct. I found no error, every number reproduces exactly, and one sentence of the extension argument needs a missing step written out. It proves a true finite statement about integers. It moves no threshold, and it is sign-blind: the 3n−1 mirror satisfies the mirror statement word for word, and a 3n−1 cycle realizes its infinite corollary.** In plain words: fix an end point X and a number of steps N, and call a starting number a *winner* if no other start reaches X in N steps with more odd (×3) steps. Suppose one start y stays a winner at every step of its way to X. N134 shows that any other start that is a winner at the beginning and never falls more than one odd step behind the best possible must be y+1 or y+2, and it says exactly when each appears. The core is a *replacement criterion*: if a path drops one odd step behind and then catches up, and a winning path reaches the same point, then the two parity patterns must be 1 1^k 00 and 0 1^k 01, and the winning path starts exactly one below. Both steps the author asked about hold. **The reverse-offset exit** (undoing the common word from z = 1 can only stop at 2, and any route through 4 and 8 forces three zeros in a row, which two adjacent winners rule out) is right. My symbolic walk over all 409 admissible common words up to length 18 confirms that every other exit ends in 000 1^k 01. **The extension argument** (a last excursion starts at position 0 or 1) is right in all three cases. But the sentence "a state following an odd step can never be divisible by three" needs the missing link: every predecessor of a multiple of three is its double. So a multiple of three at date s forces only even steps before s, and the original path wins up to s. Written out, the hypothesis holds for **every** initial winner, not only the deficit-at-most-one ones. My exhaustive brute force (all endpoints up to 512, all horizons up to 30, and 400 random endpoints below 2^64) checks the **exact** set, not just the inclusion the author's script asserts, on 7,551 + 5,496 cases. It checks the replacement criterion on 1,183,822 excursions and the extension lemma on 25,705 excursions, with no failure. The counts 6,683 / 536 / 170 / 162 match the author's output exactly. The examples (36, 37, 38 for X = 11; 516 and 523 with deficits 0,1,2,1,2,1,1,1,1,0 for X = 83) are right. Allowing deficit two lets the offset grow (the largest I saw is 121 for X ≤ 512, N ≤ 30, and the first is already 5 at X = 1, N = 11). **Most serious caveat (meaning, not correctness):** the W99 corollary (on an escaping winning path: only y at odd dates, exactly y and y+1 at even dates) also holds, mirrored, on the 3n−1 cycle 5 → 7 → 10. That cycle has a continuously winning path, and its near-winners are {y} at odd dates and {y, y−1} at even ones for every horizon from 5 to 30. So N134 describes the "one path wins forever" branch of W99 without excluding it. Any contradiction must still come from the sign, through height or the reciprocal budget. **Thresholds:** N134 proposes none. The Lean levels (2075, 3781, 28955, 44247 units of 2^60) are unchanged, and **3781 → 2331 has no support here**.

## 1. Inputs and status

| Ingredient | Where used | Status |
|---|---|---|
| W100 setting: c_i, b_i = c_i − c_{i+1} ∈ {0,1}, d_{i+1} − d_i = (actual parity) − b_i | everything | **Correct** (re-derived; reviewed in review-W100-W104-N122.md). |
| Backward uniqueness: two paths that follow the same parity word to the same endpoint coincide | classification | **Correct** (each step is injective for a fixed parity). |
| "b_{j−1} = b_{j−2} = 0 ⇒ every winner at j is ≡ 0 (mod 3)" | reverse-offset exit, extension case 2 | **Correct** (re-derived below; checked on 95,342 dates). |
| W98 / W99 100 obstruction (a winning path never follows 1 0 0) | extension case 3, W99 corollary | **Correct** (review-W97-W99-N113.md; also asserted in my brute force for every continuously winning path). |
| W99 equal-time merger classes, corrected height H, all-time deficit = log₃(H/h) | W99 corollary only | **Correct** (reviewed). The corollary is **conditional on an escape**; it is vacuous otherwise. |
| Verification cutoff, W85, N131 sums | — | **Not used.** I confirm N134's independence claim. |

## 2. N134: the replacement criterion ("What counts as a return", "Proof of the criterion")

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | A unit excursion [s,r] (d_s = d_r = 0, interior deficits 1, r − s ≥ 2) has original word 1 C 0 and winning word 0 C 1, with C the common interior bits | **correct** | d rises at s only by an odd step at b_s = 0, and falls at r−1 only by an even step at b_{r−1} = 1. Constant deficit means actual parity = b. |
| 2 | z = x − 3y: z_{r−1} = 1; backward, a common 0 doubles z and a common 1 gives (2z+2)/3 (needs z ≡ 2 mod 3); 2z_{s+1} = 3(x_s − y_s) + 1, so z_{s+1} ≡ 2 (mod 3) | **correct** | Re-derived: x_{r−1}/2 = (3y_{r−1}+1)/2 gives z = 1; (3x+1)/2 − 3(3y+1)/2 = (3z−2)/2. An empty C would stop at 1 ≢ 2, so C ≠ ∅ (this also rules out 10 against 01 directly: 3(x−y) = 1). |
| 3 | **Reverse-offset exit:** from 1 the first undo is a 0 (→ 2); ones keep 2; stopping gives C = 1^k 0 and x_s − y_s = 1. A further 0 gives 4, which forces another 0 (→ 8). At 8 a 1 gives 6, which is dead (≡ 0 forever). So the bit left of 8, in C or the leading 0 of the winning word, is 0, and the winning word contains 000 1^k 01 | **correct** | *Symbolic test* (criterion.py): every common word C of length ≤ 18 whose backward walk ends at z ≡ 2. There are 18 of the form 1^k 0, all with offset +1, and 391 others, **every one** ending in 000 1^k 01. Their offsets are 5, 21, 29, …: these are the offsets the triple argument removes. |
| 4 | Forward identity: if 2u follows 0 1^k 01 then 2u+1 follows 1 1^k 00, and they meet after k+3 steps with equal odd counts; the converse holds | **correct** | (2u+1) → 3u+2 and 2u → u; v ↦ 3v+2 preserves parity and commutes with odd steps; v ≡ 2 (mod 4) gives (3v+2)/4 on both tails. The converse holds because 3v+2 ≡ 0 (mod 4) ⇔ v ≡ 2 (mod 4). *Test:* 20,000 random lifts with u up to 2^200 and k ≤ 25, for each sign. |
| 5 | Triple exclusion: at the last zero of 000 the identity gives adjacent winners 2u, 2u+1; after two zero bits every winner is ≡ 0 (mod 3) | **correct** | A winner ≡ 2 has the odd predecessor (2w−1)/3 with one more odd step, which contradicts b_{j−1} = 0. A winner ≡ 1 doubles to a winner ≡ 2 one date back, which contradicts b_{j−2} = 0. Both zeros lie at dates ≥ s ≥ 0, so the dates exist. *Test:* 95,342 dates after a 00 in b, all winners ≡ 0. |
| 6 | Sufficiency: the replacement x_s − 1 follows b on [s, r−1], ends at x_r and wins throughout | **correct** | b on [s, r−1] is 0 1^k 01 because the interior bits equal x's. Following b backward from a winner keeps the deficit 0. |
| 7 | The criterion as an "exactly" statement | **correct** | *Exhaustive test* (brute.py, part B): every unit excursion of every path in every tested tree. A winning path to the same x_r exists ⇔ the word is 1 1^k 00, and then it starts at x_s − 1. This holds on 871,485 replaceable and 312,337 non-replaceable excursions (X ≤ 512, N = 30), plus 281,622 for random X < 2^64. |

**First invalid implication:** none.

## 3. N134: how far back the replacement goes, and the classification

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | If s ≥ 2 and (x_s ≢ 0 mod 3 or x wins at s−1), the replacement does not extend as a winning path to s−2. Case b_{s−1} = 1: the extension arrives by an odd step, y_s ≡ 2, x_s ≡ 0, and x cannot win at s−1 | **correct** | Image of an odd number ≡ 2 (mod 3). If x won at s−1 it would also arrive by an odd step and be ≡ 2, not 0. |
| 2 | Case b_{s−1} = b_{s−2} = 0: the adjacent winners y_s, x_s = y_s + 1 cannot both be ≡ 0 (mod 3) | **correct** | Section 2 row 5. This case needs no extension at all. |
| 3 | Case b_{s−2} = 1, b_{s−1} = 0: the extension would follow 1 0 0, impossible for winners | **correct** | y_{s−1} ≡ 2, y_s ≡ 1, y_{s+1} ≡ 2 (mod 3), and y_{s+1}'s odd predecessor beats b_s = 0. |
| 4 | "The hypothesis always holds for a last excursion of an initially winning path. If there is an earlier excursion, its first step is odd, and a state following an odd step can never be divisible by three" | **correct with fix** | As written the sentence skips a step: x_s follows an **even** step when an earlier excursion ends at s. *Fix:* every predecessor of a multiple of three is its double, so x_s ≡ 0 forces x_i = 2^{s−i} x_s for all i ≤ s. Then no odd step occurs before s, so no earlier excursion exists, and d_0 = 0 with c nonincreasing gives d_i = 0 up to s. So x wins at s−1. This holds for **every** initial winner, whatever its other deficits. *Test:* asserted for all 25,705 replaceable excursions at s ≥ 2 of initial winners (all horizons, both endpoint sets), and the two-step extension never exists. |
| 5 | Classification: a near-winner (d_0 = 0, all d ≤ 1) is y, or its last excursion ends where it rejoins y (backward uniqueness), is replaceable by y, starts at s ∈ {0,1}, and has no earlier excursion | **correct** | An excursion needs ≥ 2 steps from d = 0, so nothing fits before s ≤ 1. s = 1 needs b_0 = 0 (with b_0 = 1, x_1 − y_1 = 3(x_0 − y_0)/2 ≠ 1), so x_0 = y_0 + 2. |
| 6 | y+1 ⇔ b begins 0 1^k 01; y+2 ⇔ b begins 00 1^k 01; converses by the forward identity | **correct** | *Exact-set test* (brute.py, part A): the near-winner set **equals** the predicted set in all 7,551 cases with a continuous winner (X ≤ 512, N ≤ 30) and 5,496 cases at random X < 2^64. The author's script asserts only ⊆; I recommend asserting equality. Offset patterns {0}, {0,1}, {0,2}, {0,1,2}: 6,683 / 536 / 170 / 162, identical to the author's Counter. {0,2} without y+1 happens exactly when b begins 0001; the triple is harmless there because only one date precedes the replacement. |
| 7 | Sharp at X = 11, N = 5: 36, 37, 38 | **correct** | Recomputed by a separate method (memoized maxima, examples.py): deficits 0/0,1,1,0,0,0/0,0,1,1,1,0; the initial winners are exactly 36, 37, 38. |
| 8 | Deficit ceiling essential: X = 83, N = 9, 516 wins throughout, 523 has deficits 0,1,2,1,2,1,1,1,1,0 and offset 7 | **correct** | Reproduced by both methods; the initial winners at depth 9 are 516, 517, 518 (deficit ≤ 1) and 523 (deficit 2). *Note:* this is not the first such case. X = 1, N = 11 gives offset 5 (y = 2, x = 7), and offsets up to 121 occur with deficit 2 for X ≤ 512, N ≤ 30. "Already occurs" is fair wording. |
| 9 | W99 corollary: on a continuously winning escaping path, initially tied class members with all-time deficit ≤ 1 are y, y+1, y+2 as above; after the first odd step only y at odd dates, exactly y and y+1 at even dates | **correct, conditional on an escape** | Apply the finite result with X = the meeting point. Every finite competitor to that point lies in the W99 class, so H-minimizing ⇔ maximizing the odd count, and all-time deficit = finite deficit up to the meeting. After the first 1, the 100 obstruction makes zeros isolated and runs of ones are finite, so b from an even date reads 0 1^k 0 1 with k ≥ 1 and never 00. N134 correctly says other winners may later lose by two or more. |

**First invalid implication:** none. The one elliptical sentence is row 4.

## 4. Sign-blindness test

- **The finite result is sign-blind.** Under x ↦ −x, 3n−1 on positive integers is 3n+1 on negative integers, and nothing in N134 uses positivity except that predecessors stay positive. Redone for 3n−1, the walk starts at z_{r−1} = −1 and stops at −2, giving **the same words 1 1^k 00 / 0 1^k 01 with offset −1**. The near-winners are y, y−1, y−2 with the same prefix patterns. brute.py minus checks this exactly on 7,537 + 5,559 cases, with the same replacement and extension tests passing.
- **Where the sign enters:** only in the direction of the offset (+1 and +2 for 3n+1, −1 and −2 for 3n−1), through z_{r−1} = e for the map (3x+e)/2. The W99 corollary also inherits W99's H, which is defined only on an escaping orbit.
- **Decisive consequence:** the 3n−1 cycle 5 → 7 → 10 → 5 is a continuously winning path for endpoint 7 at every horizon up to 30 (it is the unique stable winner). Its near-winners are exactly {y} at odd dates and {y, y−1} at even dates (mirror_cycle.py), which is the mirror of N134's corollary. N134 therefore asserts nothing false about the mirror. It also **cannot by itself exclude** W99's "one path wins forever" branch: a bounded 3n−1 orbit realizes all the local structure N134 describes. Any contradiction on that branch has to use the +1 through height or the reciprocal budget, as the earlier reports (review-W97-W99-N113.md, review-N131.md) already said.

## 5. Thresholds and numbers

| Number | Status |
|---|---|
| Offsets {y, y+1, y+2}; patterns 0 1^k 01 and 00 1^k 01 | **PROVED** (finite, unconditional) and checked exactly. |
| Counter 6,683 / 536 / 170 / 162 (X ≤ 512, N ≤ 30) | **correct**, reproduced exactly by independent code. It describes this grid only. |
| X = 11 (36, 37, 38); X = 83 (516, 523, offset 7, deficits 0,1,2,1,2,1,1,1,1,0); X = 5 (24, 26) | **correct** |
| W99 corollary ({y} at odd dates, {y, y+1} at even dates) | **PROVED conditional on an escaping orbit** (W99). Vacuous otherwise. |
| Lean cycle thresholds (2075, 3781, 28955, 44247 units of 2^60) | **unchanged.** N134 proposes no threshold. Nothing here supports 3781 → 2331 or any other replacement. |

## 6. Reproduction

All files are in experiments/reviews/review-N134/. outputs.txt holds every output in full (one run of everything, 147 s in total).

**Author's code, verbatim (author/):**
- n134_checks.py: the single code block of N134 revision 957, extracted unchanged (identical to the joint117 copy). It runs in 0.07 s and prints Counter({(0,): 6683, (0, 1): 536, (0, 2): 170, (0, 1, 2): 162}) and the four verify lines (523/516, 26/24, 37/36, 38/36) with the deficits stated in N134. All assertions pass.

**My scripts (mine/):**
1. brute.py [plus|minus] XMAX NMAX [seed]: builds the whole inverse tree of each endpoint (asserting that no start appears twice) and computes every deficit from the definition. It checks (A) the **exact** near-winner set against the prefix patterns, (B) the replacement criterion on every unit excursion, (C) the extension lemma and its hypothesis for every initial winner, (D) divisibility by three after 00, and (E) no 100 on a continuous winner. Runs: plus 512 30 (A 7,551; B 871,485 / 312,337; C 16,327; D 95,342; 35 s); minus 512 30 (A 7,537; C 16,826); plus and minus with 400 random X < 2^64 at N ≤ 26 (A 5,496 and 5,559; C 9,378 and 9,647). All assertions pass. The largest offset with all deficits ≤ 1 is 2 in every run. With deficit 2 the largest offsets are 121 (plus, X ≤ 512) and 7 (the other three runs).
2. criterion.py: the symbolic reverse-offset walk for both signs: 18 exits of the form 1^k 0 (offset ±1) and 391 others, all ending in 000 1^k 01. It also checks the forward identity on 40,000 random 2-adic lifts up to 2^200.
3. examples.py: the X = 11, 83 and 5 examples by memoized maxima, a method independent of brute.py.
4. mirror_cycle.py: the 3n−1 cycle 5 → 7 → 10 as the unique continuous winner for endpoint 7 at every horizon 1–30, with near-winners {y} or {y−1, y} as predicted.

## 7. Requested changes (none affect correctness)

1. In "How far back can the replacement go?", replace the sentence about earlier excursions with the explicit step: predecessors of multiples of three are their doubles, so x_s ≡ 0 (mod 3) forces even steps throughout [0, s] and a win at s−1. Say that the hypothesis then holds for every initial winner.
2. Make the finite check assert **equality** with the predicted set (y; y+1 iff b starts 0 1^k 01; y+2 iff b starts 00 1^k 01), since N134 claims "exactly".
3. Note that the X = 83 example is not minimal (X = 1, N = 11 gives offset 5) and that offsets grow quickly with deficit two (121 within X ≤ 512, N ≤ 30).
4. Record the sign test: the statement mirrors to y, y−1, y−2 for 3n−1, and the cycle 5 → 7 → 10 realizes the W99 corollary. So N134 constrains, but cannot exclude, the continuously winning branch.

## 8. Plain-language summary

1. Imagine every starting number that reaches the same end point in the same number of steps, and rank them by how many odd (×3) steps they take. N134 asks: if one path stays at the top all the way, who else can start at the top and never fall more than one odd step behind?
2. The answer is that only its two upper neighbours, y+1 and y+2, can. The first few odd/even steps decide exactly which of them appear. I checked this by brute force on about 13,000 cases, including huge random end points, and it always held exactly.
3. The two steps the author asked about (why the offset cannot be larger, and why the detour must start in the first two positions) are right. One sentence skips a small step, which is easy to fill in.
4. The same statement holds word for word for the twin rule 3n−1 (with y−1 and y−2), and a real 3n−1 loop shows exactly this behaviour. So this result alone cannot rule out a runaway Collatz path. That still needs the "+1".
5. Nothing here proves Collatz or changes any of the project's verified thresholds.
