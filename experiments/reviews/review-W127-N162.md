# Referee report: what a computable last meeting date would decide (W127, N162), with a rerun of W126's finite mask check

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W127 v1 ("What a computable last meeting date would decide") and map item N162 (revision 992, parent N155), as asked in note #969 from the collatz-check session. Read first, as asked: W99 v4, W125 v1, W126 v1, N156 and N157 (revision 992). Also read: N155 and N160 (revision 992), review-W13-W16.md for format. W99 was refereed in review-W97-W99-N113.md; W125, W126, N156 and N157 are used here only for their definitions and the one finite check named in note #969, and are **not** refereed as a whole in this report. I wrote no map items, docs or notes, and committed nothing.
**Prior art:** not searched. W127 claims no novelty and no undecidability; it is an equivalence between three promise problems.
**Evidence:** W127 contains no script. **The W126 finite check named in note #969 is not published** (not in W126, N160, note #969 or this repo), so it could not be rerun unchanged; I rebuilt it independently from W126's text. Four scripts of my own in `experiments/reviews/review-W127-N162/` (section 4), each under 25 s and under 100 MB.

## 0. Verdict in one paragraph

**I found no invalid step in W127 or N162. Every implication holds as stated, including the time-zero cases and the promise handling in both directions, and every number checks out.** In plain words: suppose some Collatz path never repeats ("escapes"). For a start w on such a path, a "rival" is another number whose path joins w's path from a different previous state, and a rival "beats" w if it got there with a better growth factor. W125 showed that only finitely many rivals beat w, but gave no way to compute when the last one arrives. W127 shows that a general method for computing that last arrival date (task 1) is exactly as powerful as a general method for deciding whether two escaping paths ever meet (task 2). The trick in one direction is to start from 2^k·a, a padded copy of a so large that any small rival, in particular b or a number right next to b's path, must beat it. Its arrival date then bounds where a and b can first meet. If b already lies on a's path, the rival is the even number 3u+1 that joins right after the next odd state u. In the other direction one lists the finitely many candidates below U·C·w and uses the meeting test on each, with a repetition search as a safety net when a candidate is not escaping. I checked both directions by hand and the combinatorial steps by computer on 3x+1, on the 3x−1 mirror and on 5x+1 (where many paths seem to escape). The explicit constant C = 2^512 is valid; it is loose, and C ≤ e^85 already follows. **Most serious caveat (scope, not correctness):** all three tasks are promise problems about escaping paths. If no Collatz path escapes, all three are solved by any program, so W127 says nothing about whether divergent paths exist and gives no evidence either way about decidability. The author says this. **Sign test:** the argument holds word for word for the 3n−1 mirror, with 3u−1 in place of 3u+1 and the correction factor H ≤ y in place of H ≥ y (a constant on the other side). W127 states nothing about cycles, so nothing false about the mirror follows. **No threshold is claimed or moved:** 3781 → 2331 is not supported by anything here. W126's finite check reproduces exactly: 1,398,080 = Σ_{h=3}^{10} 4^h (word, mask) cases, each pair fixing the exit difference mod 2^h, and at most one class of a mod 2^(h−2) for each of four odd signed offsets (5,592,320 triples in all).

## 1. Inputs and what each step uses

| Ingredient | Where used | Status |
|---|---|---|
| W99 corrected height H(y) = y∏(1+1/(3u)) over odd states, H(T^n y) = P_n(y)H(y), y ≤ H(y) ≤ Cy on escaping paths | W127 throughout | **Correct** (refereed in review-W97-W99-N113; re-derived here). Needs only that the states of one escaping path satisfy W99's injectivity condition: T^k(x_i) = T^k(x_j) gives x_{i+k} = x_{j+k}, so i = j. |
| W125 definition of a new meeting (e, s ≥ 1, different penultimate states) and its finiteness | W127 tasks 1 and 3 | **Correct**. Task 1 asks for a well-defined finite number for each escaping w (only rivals y ≤ H(w) ≤ Cw can beat w, and each has at most one new meeting). The question is only whether it is computable uniformly. |
| Dovetailing a promise algorithm with a repetition search | both reductions | **Correct.** A positive-integer orbit either repeats or escapes, so off-promise inputs are exactly repeating ones, and the search halts on them. |

## 2. W127 claims

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | Bases 3^(3/5)/2 = 0.96659, 3/4, 3/2^(8/5) = 0.98963 are all below 99/100; the shell sum is ≤ 594; ln C ≤ 198 < 512 ln 2, so C = 2^512 works | **Correct** | Re-derived the shell count (outputs of low-odd inputs below 3^(3n/5)+(3/2)^n; other inputs ≤ 3^n/2^(3n/5); divide by 2^(n−1)). Checked the two counting facts by brute force for n ≤ 16. Loose: the three series sum to 254.75, so ln C ≤ 84.92 (C ≤ e^85 ≈ 2^123). Only effectiveness matters. |
| 2 | A meeting has ratio H(w)/H(y) | **Correct** | Both sides equal H of the common state. Uses that y escapes, which holds because y joins an escaping path. |
| 3 | With p = 2^k a > C(3b+1), any rival y ≤ 3b+1 at a new meeting with p has ratio > 1 | **Correct** | H(p)/H(y) ≥ p/(Cy) > 1. Checked exactly on finite prefixes (exact rational multipliers) in 2,000+ cases per map. |
| 4 | First intersection indices e, s exist simultaneously | **Correct** | If e is least with T^e(a) on b's path and T^s(b) = T^e(a), a smaller s' would give a smaller e by the common tail. Asserted in every meeting case (4,758 in total). |
| 5 | Time zero, e = 0 (including a = b) | **Correct** | Bound is trivial. The symmetric case s > 0 is handled by swapping starts (case 7 applied to (b, a)). Tested: 1,441 cases with e = 0, 21 with a = b. |
| 6 | e, s > 0: b is a new rival of p at date k+e, so e ≤ B(p) − k | **Correct** | Penultimate states differ by minimality of (e, s); b ≤ 3b+1. Tested: 1,922 cases, each with T^(k+e)(p) = T^s(b), different penultimates, exact ratio > 1. |
| 7 | e > 0, s = 0 (b on a's path): fork with the even rival 3u+1, u = b/2^(v₂(b)), at date k+e+v₂(b)+1 | **Correct** | T(3u+1) = T(u), 3u+1 ≠ u, 3u+1 ≤ 3b+1. Also 3u+1 is never on p's path, since that would repeat T(u). Tested: 1,395 cases (plus the 3u−1 version on the mirror). |
| 8 | Checking the two finite lists through F(a,b), F(b,a) decides task 2 | **Correct** | Lists are exact orbit segments, so a reported meeting is always real. A missed meeting needs a bound below the first intersection, which items 5–7 rule out under the promise. |
| 9 | Promise only on a: the test still works after making the cutoff algorithm total | **Correct** | F(a,b) is computed on p = 2^k a, which escapes. If b escapes, F(b,a) is valid too. If b repeats, the paths cannot meet (otherwise b escapes), and no garbage bound on b's side can produce a false positive (demonstrated on 5x+1: 100 apparently escaping a against 30 cycling b, random b-side bounds, 0 meetings reported). |
| 10 | Further consequence: a computable time after which an escaping path stays above any height Y | **Correct** | Case 7 with b = T^e(a) ≤ Y; b's first occurrence is at e because the path does not repeat. |
| 11 | Converse: every rival with ratio ≥ 1/U lies in 1 ≤ y ≤ UCw | **Correct** | H(w)/H(y) ≥ 1/U gives y ≤ H(y) ≤ UH(w) ≤ UCw. |
| 12 | Converse step 1: discard a negative answer | **Correct** | If y joined w, y would escape, the promise would hold, and the answer would be positive. |
| 13 | Converse step 2: on a positive answer, the joint search halts | **Correct** | If y escapes the answer is true and the meeting is found; if not, y repeats and the repetition is found. A repeating y can never meet the escaping w. |
| 14 | Converse step 3: backtracking common final steps reaches the first pair; a zero index gives no later new meeting | **Correct** | Every common pair is (e₀+t, s₀+t) with t ≥ 0, and t > 0 has equal penultimates. So each y has at most one new meeting, equal to its first pair when both indices are ≥ 1. Asserted in all 4,758 meeting cases on three maps. |
| 15 | The procedure returns the exact last qualifying date; task 3 gives task 1 with U = 1 | **Correct** | Exact rational test P_s(y)/P_e(w) ≥ 1/U. Ratio exactly 1 is possible (equal times and odd counts), which is why task 1 is stated with strict > 1 and the padding makes the inequality strict. |
| 16 | "What to aim for instead": the reduction needs padded seeds, which break W99 prefix growth | **Correct** (observation) | P₁(2^k a) = 1/2 < 1, so padded seeds are never W99 minimizers. This shows only that **this** reduction does not apply to the restricted problem. The author says so and claims nothing more. |

## 3. N162 claims

| Claim | Verdict | Note |
|---|---|---|
| Summary of W127: padding to 2^k a > C(3b+1), the alternate even predecessor after the next odd input, swapping starts, the converse via a repeat check | **Correct** | Faithful to W127. |
| "No undecidability claim, no construction of such a cutoff and no escape claim" | **Correct** | Accurate scope statement. |

## 3a. W126 finite check from note #969 (rebuilt, not rerun)

| Claim | Verdict | Decisive test |
|---|---|---|
| 1,398,080 mask cases for h = 3..10 | **Correct** | 1,398,080 = Σ_{h=3}^{10} 4^h, i.e. every actual word W and every mask M of length h. Per h: 64, 256, …, 1,048,576. |
| A word and a mask determine the exit difference z_out mod 2^h | **Correct** | For each h and W, the map z mod 2^h ↦ mask is a bijection (signed rivals allowed). The W126/N156 recursion (A ≡ B − z, d′ = d+B−A, 2z′ = 3^B z + B − 3^(d′)A) agrees with integer simulation exactly (checked with rationals for h ≤ 8). |
| With z_out = 3^a u, u odd, each mask fixes at most one class of a mod 2^(h−2) | **Correct** | Order of 3 mod 2^h is 2^(h−2) for h = 3..10. At most one class for u = ±1, ±3 in all 4 × 1,398,080 = 5,592,320 cases. Exactly 2^(h−2) masks per word admit a class. |
| Binomial class mass ≤ 1/m + 2·max pmf, and E[e^(−J)] ≤ e^(−h/10) for large R | **Correct** | Worst observed (class mass − 1/m)/(2·max pmf) is 0.494 over n ≤ 3000, m ≤ 256. The exact auxiliary-model E[e^(−J)] for one long run is 0.012–0.18 for h = 3..10, below both 4((1+e^(−1))/2)^h and e^(−h/10) at every h tested. |
| Constant 450000 · 5 ln 2 < 2,000,000 | **Correct** | 1,559,581. |

**Process gap:** the author's script for this check is not published, so "rerun unchanged" was impossible. Attach it to W126 so the 1,398,080 figure can be replayed. Its offsets are not named either; I used ±1, ±3. The check confirms only the finite residue fact; it does not test W126's asymptotic bookkeeping, which this report does not referee.

## 3b. Sign-blindness

W127 holds word for word for the 3n−1 mirror, T(x) = (3x−1)/2 for odd x. The sign enters in exactly two places, and neither affects the logic. (i) The correction factor becomes ∏(1−1/(3u)), so y/C′ ≤ H(y) ≤ y; the padding then needs 2^k a > C′(3b−1) instead of C(3b+1). (ii) The alternate even predecessor of T(u) is 3u−1 instead of 3u+1. My reduction script runs the same assertions on the mirror (1,176 meeting cases) and they all pass. The mirror has cycles through 1, 5 and 17, but W127 says nothing about cycles: its tasks are promise problems on escaping inputs, which are vacuous for whichever map has no divergent orbits. So the test does not catch W127 out, and for the same reason W127 cannot separate Collatz from the mirror or help rule out cycles or divergence.

## 3c. Thresholds and numbers

No verification threshold is proposed. **Nothing here lets the project replace 3781 by 2331 or change any F1..F6 bound.** The numbers W127 states: 99/100 bases, 594, 198 < 512 ln 2 and C = 2^512 are all correct (C is loose). The bounds F(a,b) = max(0, B(p) − k) and k + e + v₂(b) + 1 ≤ B(p) are correct. W126's 1,398,080 is correct.

## 4. Reproduction

All scripts are in `experiments/reviews/review-W127-N162/`, each with a saved `.out`. Run with `python3` (no dependencies). W127 has no script of its own, and W126's script is unpublished.

| Script | What it checks | Output |
|---|---|---|
| `w127_constants.py` | Bases < 0.99; 594 bound; 198 < 512 ln 2 = 354.89; exact series sum 254.75 (ln C ≤ 84.92); brute force for n ≤ 16: additive maximum = 3^n − 2^n, Σ 2^A = 3^n, low-odd outputs below 3^(3n/5)+(3/2)^n | all True |
| `w127_reduction.py` | On 3x+1, the 3x−1 mirror and 5x+1 (seeds whose paths do not repeat within 3000 steps), 3000 random pairs each, including time-zero pairs and rivals grown backwards from a's path. Checks: simultaneity of the first pair; backtracking; uniqueness of the new meeting; padding with C = 2^512; the e,s > 0 witness b and the s = 0 witness 3u±1 / 5u+1 at the claimed dates with exact ratio > 1; the promise-only-on-a demonstration | 3x+1: 1,385 meetings (465 with e=0, 303 with s=0, 617 with both > 0); mirror: 1,176 (503/238/435); 5x+1: 2,197 (473/854/870); 0 false meetings; all assertions passed (14 s) |
| `w126_masks_indep.py` | Independent rebuild of the W126 mask check, h = 3..10, all (W, M), offsets ±1, ±3 | 1,398,080 cases = Σ 4^h; 5,592,320 with offsets; all checks passed (21 s) |
| `w126_bounds_indep.py` | Binomial class mass, exact E[e^(−J)] in the auxiliary model, W126's constant 450000·5 ln 2 | ratio 0.494 ≤ 1; E[e^(−J)] from 0.18 (h=3) to 0.012 (h=10); 1,559,581 < 2·10⁶ |
