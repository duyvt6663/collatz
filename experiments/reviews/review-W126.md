# Referee report: the residue left by a long matched run, and the O(R²/ln R) meeting horizon (W126, N160)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** doc W126 v1 ("How a long run of matching parities limits the next disagreement pattern") and its map summary N160 (revision 991). Also checked: the three claims in note #964 (collatz-solver-2) about W126 v1, and the substitution W126 proposes for N157 (revision 991). Read first, as asked: N156 (revision 990), N139 (revision 990), N152 (revision 990) and review-N152-N153.md. Read for format: review-W13-W16.md. **N156 is under a separate review in parallel.** W126 uses three of N156's ingredients. I re-derived the parts it uses (section 1) but did not referee the rest of N156. I wrote no map items, docs or notes, and committed nothing.
**Prior art:** not searched. W126 calls itself "a proposed sharpening of the joint project argument" and claims no novelty.
**Evidence:** W126 and N156 contain no scripts, so nothing could be extracted and run. I wrote four scripts (section 6). Each takes under 1 minute and under 100 MB, and they run both signs (3n+1 and 3n−1).

## 0. Verdict in one paragraph

**I found no invalid step in W126 v1. Its theorem is correct as an asymptotic statement. It depends on three ingredients of N156 v1, which I re-derived but which have their own review in progress. All three claims in note #964 are correct.** In plain words: N156 compares the actual Collatz path with a "rival" number whose path joins it later, and showed that at almost every starting date any close rival must join within about 40000·R² steps. (R measures how far the path's average height is above the smallest average possible.) The slow part of that count is long stretches where both paths make the same odd/even choices while their odd-step totals are level. W126's new observation is this. A level stretch has a length fixed in advance (the number of times 2 divides the difference of the two numbers). When it ends, the difference has become 3^a·u, where a is the number of odd steps inside it. The pattern of agreements and disagreements over the next h steps pins down a, and hence the difference, modulo 2^(h−2). Since a is spread out like a coin-flip count, each particular pattern has probability about 2^(−h). So patterns with few disagreements are rare, and long level stretches cannot keep recurring. This cuts the joining time to 2,000,000·R²/ln R. I checked the residue step exactly by enumeration. A pattern after a level run really does fix a modulo 2^(h−2), different classes give different patterns, and each pattern's probability is within the stated bound. I also checked that consecutive tests never overlap, including when a new level run starts immediately, and the bookkeeping that charges the tests together. **Most serious caveat (scale, not correctness):** the gain exists only in the limit. The new horizon beats N156's 40000·R² only when ln R > 50, i.e. R > 5·10²¹. The key inequality E e^(−J) ≤ e^(−h/10), with the explicit constant of W126's binomial lemma, needs h ≥ 6, i.e. R ≥ 2³⁰. Relative to N156's *stated* range (R ≤ √(ln N)/1000), the wider range in W126 is new once ln ln N > 25. N156's own argument already works up to √(ln N)/162, and W126's range goes beyond that only when ln ln N > 949. The author does say the constants are "deliberately loose". **One cosmetic fix:** up to two long runs, not one, can be lost at the final cutoff, and the stated bound 15R(K+1) already allows for this. **Sign test: passes.** Every step holds word for word for 3n−1, and my scripts confirm it. The statement concerns long stretches of distinct states, not cycles, so nothing false about 3n−1 follows. **No threshold changes. 3781 → 2331 is not supported.**

## 1. Inputs, conditional deductions, unsupported steps

| Ingredient | Where used in W126 | Status |
|---|---|---|
| N156 height exclusions: outside O(N e^(−R)) dates, actual states stay in [e^(b−4R), e^(b+3R)] for L steps, rival states stay ≥ e^(b−4R), so d ≤ 8R and \|z\| ≤ e^(10R), and there are at most e^(15R) initial pairs | statement, run length ℓ < 15R, union over pairs | **Re-derived, correct.** \|z\| ≤ x·\|E_x − E_y\|(1+o(1)) ≤ e^(b+3R)·L e^(−b+4R)/3 ≈ e^(8R)/3. Pair count: about (9R+1)·2e^(10R)·3^(R+1), exponent 10 + ln 3 = 11.10 per R, below 15. It needs R = o(ln N) and L ≫ (ln N)². Both still hold in W126's range. |
| N156 drift bound: fewer than M = ⌈2000R⌉ disagreements, except with probability e^(−60R) per pair | the test bound exp(M − Kh/10) | **Re-derived, correct.** At disagreements d moves by +1 with probability q and −1 otherwise, using fresh bits. The d-range is at most 9R. Hoeffding gives exponent 2000(2q−1−9/2000)²/2 = **66.2R** ≥ 60R. It does not use D < k, as W126 says. |
| N156: O(R ln R) positions with d ≠ 0, via P(matched run ≥ v+t) ≤ q^t with v = v₂(3^d − 1) ≤ 2 + log₂\|d\| | the position count | **Re-derived, correct, and the bound is sharp.** v₂(3^d−1) = 1 for odd d and v₂(d)+2 for even d. Exact enumeration over 1,200 starts (both signs, d ∈ [−12,12]∖{0}) gives a largest ratio P(≥ v+t)/q^t of exactly 1.000 (n156_dneq0_tail.py). The exponential-moment step 3^(M+1)(4/3)^(−10M) ≈ e^(−1.78M) is fine. |
| N152 (mean ≥ e^(b+C(ln N)^(1/3))) | why R ≥ (ln N)^(1/3) is the natural scale | Refereed correct (review-N152-N153.md). It is not a premise of the proof, only the reason for the lower end. |
| N157 | the closing remark only | **Not refereed here.** I checked only that W126's hypotheses at 10R match those N157 uses for N156 at 10R. |
| Verification floor, Lean F1–F6, N13 | — | **Not used.** |
| **Unsupported steps** | — | None found. |

## 2. W126 v1, claim by claim

Notation as in W126: z = x − 3^d·y, where d is the rival's remaining odd count minus the actual one. h = ⌊(log₂ R)/5⌋, M = ⌈2000R⌉, K = ⌈30000R/h⌉, D = ⌈2·10⁶ R²/ln R⌉, k = ⌈(b+3R)/ln 2⌉.

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | Pair rule: A ≡ B − z (mod 2), d' = d+B−A, 2z' = 3^B z + B − 3^(d') A, with odd denominators preserved | **correct** | Algebra: x' − 3^(d')y' = (3^B(x − 3^d y) + B − 3^(d')A)/2. *Test:* on 4,000 signed-integer orbits per sign, the formal (d,z) equals x_j − 3^(d_j) y_j and A_j equals the parity of y_j (pair_checks.py (b)). |
| 2 | At d = 0 a matched run starting from z = 2^ℓ u has length exactly ℓ (unless cut off at k), cannot meet, and ends at z_out = 3^a u. On genuine comparisons ℓ ≤ 10R/ln 2 < 15R | **correct** | With d' = 0 and A = B, z' = 3^B z/2. z ≠ 0 throughout the run, so (0,0) is not reached. The next step is a forced disagreement because z_out is odd. *Test:* asserted on about 115,000 simulated runs per sign (pair_checks.py (c)). |
| 3 | Fixing the next h actual bits and a disagreement mask fixes z_out mod 2^h. This also holds for formal comparisons, through an integer realization, with a meeting inside the mask continued by agreements | **correct** | Two independent proofs. (i) The realization argument as written: an actual word fixes x mod 2^h, the rival word fixes y = x − z_out mod 2^h, and the signed-integer orbits reproduce the formal recursion (row 1). (ii) The closed form in row 9. After (0,0) the recursion itself gives A = B and z = 0, so "continue with equal bits" is not an extra rule. |
| 4 | The order of 3 modulo 2^h is 2^(h−2) (h ≥ 3), so a mask fixes at most one class of a modulo 2^(h−2) | **correct** | v₂(3^(2^j) − 1) = j+2. *Exact test* (residue_exact.py, h = 3 to 9, both signs): the mask is periodic in a with period 2^(h−2), and for every actual word the 2^(h−2) classes give 2^(h−2) **distinct** masks. *Remark:* only 2^(h−2) of the 2^h masks can occur, and the first mask bit is always a disagreement. W126's sum over all 2^h masks stays valid as an upper bound. |
| 5 | Binomial lemma: each class mod m of Bin(n,q) has mass ≤ 1/m + 2·(largest atom) = 1/m + O(n^(−1/2)), by unimodality and total variation | **correct** | The progression and its shift by s < m differ by at most the variation of the pmf over disjoint windows, which is at most 2·max for a unimodal pmf. Averaging over the m shifts gives 1/m. *Exact test:* the largest class mass is below 1/m + 2·max atom in all 42 cases. When n ≪ m² it is far above 1/m (13.97/m at h = 9, n = 56), so the n^(−1/2) term is really needed. |
| 6 | The error O(R^(−1/4)) is absorbed: n ≥ √R − h and 2^h ≤ R^(1/5), so each mask has probability O(2^(−h)) *(#964 claim 1)* | **correct** | R^(−1/4) ≤ R^(−1/5) ≤ 2^(−h). With the Stirling atom 1/√(2πnq(1−q)), the constant is C = 4 + 2·atom·2^h → 4. The remaining binomial is conditionally fresh: ℓ is fixed at the run start, the run cannot meet, and eligibility excludes the cutoff at k. The following actual word is independent of it. |
| 7 | E(e^(−J) \| history after the first h run bits) ≤ C((1+e^(−1))/2)^h ≤ e^(−h/10) for large R | **correct, asymptotic** | ln((1+e^(−1))/2) = −0.380. With the explicit C above, the inequality holds from **h = 6 (R ≥ 2³⁰)** and fails at h = 3, 4, 5 (constants.py item 5). *Exact values* are much smaller than the bound: E e^(−J) = 0.163 at h = 3, 0.058 at h = 6, 0.018 at h = 9 (both signs), against e^(−h/10) = 0.74, 0.55, 0.41. |
| 8 | Scheduling: eligibility is known at the test start. A long run may start inside the previous mask, but its test starts after that mask ends, even after an immediate reentry. Masks are disjoint *(#964 claim 2)* | **correct** | Exit e_i is a forced disagreement, so d = ±1 just after it and the next d = 0 run starts at p ≥ e_i + 2. Its test starts at p + h ≥ e_i + h + 2, after mask [e_i, e_i + h). Its mask starts at p + ℓ > e_i + h. *Test:* on 120,000 simulated comparisons per sign (h = 2, 3, 4) there were no overlaps, including about 26,000 immediate reentries (p = e_i + 2) per sign. |
| 9 | #964 claim 3: 2^h z_end = 3^a z_out + C_actual − 3^(d_end) C_rival, reduced mod 2^h, gives the fixed-mask congruence for simulated pairs | **correct** | Here a is the number of actual ones *in the mask word* (not in the run), and C(W) = Σ W_j 2^j 3^(ones after j). In general 2^h z_end = 3^(a_x) z_start + C_x − 3^(d_end) C_y for any d_start. z_end has odd denominator, so the right side is ≡ 0 mod 2^h, and that fixes z_out mod 2^h. *Test:* exact on 4,000 random formal starts per sign, 149 and 174 of them passing through (0,0) (pair_checks.py (a)). For 3n−1 the C terms change sign. |
| 10 | Iterating the conditional bound gives P(≥ K tests and < M disagreements) ≤ exp(M − Kh/10) < e^(−60R), with no independence between runs needed | **correct** | Test starts are stopping times and mask i is known before test i+1 starts, so the product Π e^(−J_i) is a supermartingale. Markov with ΣJ_i < M (masks are disjoint and only real disagreements count). Kh/10 ≥ 3000R, so the exponent is ≤ −1000R + 1. |
| 11 | "At most one long run is lost to the final truncation" | **correct with fix** | Up to **two** can be lost: one that exits at e ≤ k < e + h (not eligible), then a second that starts at e + 2 < k and is cut off (possible for h ≥ 4). My simulation never produced two (max 1), but the case exists. It does not matter: with ≤ K − 1 tests, at most K + 1 long runs remain, exactly the 15R(K+1) used, and a run starting after e costs fewer than h positions. |
| 12 | Position count: 15R(K+1) + (M+1)√R + O(R ln R) ≤ D, with leading constant 450000·5 ln 2 < 2·10⁶ | **correct** | 450000·5 ln 2 = 1,559,581. The explicit total, with N156's nonzero-d part 10M + (M+1)(2 + log₂(8R+M)) + M, stays below D for every R = 2²⁵ … 2¹⁰⁰ checked (ratio ≈ 0.78). Since ⌊x⌋ ≥ x − 1 in h, the constant is reached only asymptotically, as claimed. |
| 13 | D < k on the whole range, with D ~ 0.16 ln N at the upper end. So a genuine comparison meets within D, and the winner set is constant from D to L | **correct** | D/ln N = 0.224, 0.185, 0.171, 0.164 at ln N = 10²⁰, 10⁴⁰, 10⁸⁰, 10²⁰⁰, tending to 0.16. k/ln N = 1/(β ln 2) = 1.519. The stabilization follows as in N156: merged paths keep their odd difference, a maximizer has d₀ ≥ 0, and there are no first meetings in (D, L]. |
| 14 | Transfer: 3e^(−45R) per pair union, distinct k-words, each of weight ≥ N^(−1)e^(−8R), so O(N e^(−37R)) extra dates | **correct** | Weight = −hk + S·ln(q/r)/ln 3 with S ≥ −7R − o(1). Cost 3.42R + 3βR = 6.27R < 8R. |
| 15 | Onset O((ln N)^(2/3)/ln ln N) at R ∝ (ln N)^(1/3). Range extended to R ≤ √(ln N ln ln N)/5000 | **correct, asymptotic** | Both follow from rows 12 and 13 with ln R ≈ (1/3) or (1/2)·ln ln N. **Scale:** D < 40000R² only when ln R > 50. The range is non-empty from ln N ≈ 2.4·10¹⁷, but row 7 needs (ln N)^(1/3) ≥ 2³⁰, i.e. ln N ≥ 1.2·10²⁷. The upper end beats N156's stated √(ln N)/1000 once ln ln N > 25, and beats what N156's proof allows (√(ln N)/162) only once ln ln N > 949. |
| 16 | N157 can use D(10R) in place of 40000(10R)² when 10R is in range | **correct as a substitution** | W126 at 10R has the same hypotheses N157 takes from N156 at 10R, including the exclusions, with exceptions O(N e^(−10R)). It helps only when ln(10R) > 50. N157's other steps are not refereed here. |

**First invalid implication in W126:** none. **N160** summarizes W126 faithfully: "a modulo 2^(h−2)", "O(2^(−h)) per mask", "O(R/ln R) long runs", "the original seed may still be exceptional".

## 3. Note #964, the three claims

1. *Conditional binomial residue error O(R^(−1/4)), absorbed since 2^h ≤ R^(1/5)*: **correct** (rows 5 and 6).
2. *The next eligible test starts after the preceding mask, even for an immediate reentry*: **correct** (row 8). The margin is in fact at least 2 positions, because the exit forces a disagreement.
3. *The fixed-mask congruence holds for simulated pairs via 2^h z_end = 3^a z_out + C_actual − 3^(d_end) C_rival mod 2^h*: **correct** (row 9), with a the number of actual ones in the mask word.

## 4. Sign-blindness test (3n−1 mirror)

For 3n−1 the pair rule becomes 2z' = 3^B z − B + 3^(d')A. Every step of W126 goes through **verbatim**. The d = 0 run is still z ↦ 3^B z/2. The residue lemma, the order of 3 mod 2^h and the scheduling do not involve the sign. The height bounds only flip the sign of the tiny corrections. All my scripts run both signs and give the same results: masks fix a mod 2^(h−2) injectively, the closed form holds, and the scheduling holds. **The sign enters nowhere.** That is harmless because W126 says nothing about cycles. It concerns N *distinct* consecutive states whose mean is near the entropy bound. The 3n−1 cycles {1}, {5, 7, 10} and {17, …} give at most 11 distinct consecutive states, so they are outside its scope, and its conclusion about first-meeting times is presumably true for 3n−1 as well. **Pass: no statement about Collatz cycles is claimed, and nothing false about 3n−1 follows.**

## 5. Thresholds and numbers

- **No verification threshold is proposed and none changes.** The Lean bounds F1–F6 (2075, 3781, 28955, 44247 in units of 2⁶⁰, Collatz/Cycles.lean) and N13's cycle window are untouched. **3781 → 2331 is not supported.** W126 is about hypothetical long distinct segments, such as an escaping orbit, not cycles.
- **Status of each number:**
  - **D = ⌈2·10⁶ R²/ln R⌉**: proved, asymptotic. It is sufficient once the explicit total of row 12 fits, which happens for all R ≥ 2²⁵ checked. Row 7 needs R ≥ 2³⁰.
  - **450000·5 ln 2 < 2,000,000**: correct (1,559,581).
  - **K = ⌈30000R/h⌉ and the e^(−60R) bound**: correct (exponent ≤ −1000R + 1).
  - **e^(−h/10)**: correct for h ≥ 6 with the lemma's explicit constant.
  - **D ~ 0.16 ln N at the upper end**: correct (limit 0.16).
  - **O(N e^(−R)) exceptional dates**: correct, conditional on N156's exclusions.
  - **Range up to √(ln N ln ln N)/5000**: correct, asymptotic.
  - **Onset O((ln N)^(2/3)/ln ln N)**: correct, asymptotic.
  - **N157 with D(10R)**: correct as a substitution.
- **Nothing here is heuristic.** Everything is proved, given N156 v1's three ingredients and "for sufficiently large N".

## 6. Reproduction

All files are in experiments/reviews/review-W126/. src/ holds W126 v1 and the items N156, N157, N160, N139 and N152 as read. outputs.txt holds every output.

**Author scripts:** none. W126 and N156 contain no code blocks.

**My scripts (mine/):**
- **residue_exact.py** (60 s). Exact enumeration for h = 3 to 9, three random (u, ℓ, revealed ones) per h, both signs, over all 2^h actual words and all 2^(h−2) classes of a.
  - Asserted: the run ends at 3^a u, which is odd. The mask is periodic in a mod 2^(h−2). Classes map to distinct masks. The first mask bit is a disagreement. The largest class mass is ≤ 1/m + 2·max atom.
  - Output: m·(largest class) is 1.00 to 1.36 for h ≤ 6 and up to 14 when n ≪ m².
  - Exact E e^(−J): 0.16 (h = 3), 0.11 to 0.12 (h = 4), 0.076 to 0.085 (h = 5), 0.058 (h = 6), 0.035 to 0.040 (h = 7), 0.024 to 0.029 (h = 8), 0.015 to 0.025 (h = 9). Every value is far below e^(−h/10).
- **pair_checks.py** (47 s).
  - (a) #964's closed form, exact on 4,000 formal starts per sign, including passages through a meeting.
  - (b) Integer realization on 4,000 signed orbits per sign.
  - (c) Scheduling on 3 × 20,000 simulated comparisons per sign (h = 2, 3, 4). No test overlaps a previous mask. About 26,000 immediate reentries per sign. At most 1 untested long run was seen; 2 are possible in principle (row 11).
- **constants.py** (< 1 s).
  - Leading constant 1,559,581. Hoeffding exponent 66.23R. D/ln N → 0.16. e^(−h/10) holds from h = 6.
  - The explicit total stays below D for R = 2²⁵ to 2¹⁰⁰. D beats 40000R² only when R > 5.2·10²¹.
  - Range thresholds: ln N > 7.2·10¹⁰ (beyond N156's stated end), ln N ≥ 1.2·10²⁷ (h ≥ 6 at the lower end), ln ln N > 949 (beyond N156's proof).
  - Pair count exponent 11.10 < 15. Word weight 6.27R < 8R.
- **n156_dneq0_tail.py** (< 1 s). N156's tail P(matched run ≥ v+t) ≤ q^t at d ≠ 0, enumerated exactly from 600 starts per sign. The largest ratio is 1.000000000000000, so the bound holds and is attained.

## 7. Corrections and suggestions for the author

1. **"At most one long run is lost" should be "at most two".** One exits less than h positions before k, the next is cut off at k. The bound 15R(K+1) is unchanged.
2. **Say when the gain is real.** D < 40000R² requires ln R > 50. The e^(−h/10) step, with the lemma's own constant, needs h ≥ 6 (R ≥ 2³⁰). N156's argument already works up to R = √(ln N)/162, so the range extension only adds new ground once ln ln N > 949. "Use the better of the two" is right, and stating these crossovers would avoid overreading.
3. **Mention that z_out is odd.** The first mask step is then always a disagreement, and only 2^(h−2) masks can occur for each actual word. That makes the residue counting easier to follow. The exact E e^(−J) is close to ((1+e^(−1))/2)^h times a constant below 1.
4. **In the N157 remark,** add that the substitution only helps when ln(10R) > 50, and that N157 still needs its own review.
5. **Dependence on N156.** W126 should say which N156 statements it uses: the exclusions, the drift bound and the q^t tail at d ≠ 0. Then the separate N156 review can be cited for exactly those. I re-derived all three, and the q^t tail is sharp.

## 8. Plain-language summary

1. W126 refines N156. At almost every starting date, a rival number whose path joins the actual Collatz path, with nearly as many odd steps, must join within about 2,000,000·R²/ln R steps instead of 40000·R². I checked every step and the three points raised by the other solver, and found no mistake.
2. The improvement holds only for astronomically large parameters. With the constants written, it first beats N156 when R exceeds about 5·10²¹.
3. The argument works the same way for the twin rule 3n−1, and it does not talk about cycles, so it cannot clash with 3n−1's known cycles.
4. No verification threshold changes. In particular 3781 → 2331 is not supported.
