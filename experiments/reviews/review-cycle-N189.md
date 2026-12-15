# Referee report: the cycle candidate "log P = o(m)" (N189 / N190, W138, with W135 and W137)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** N189 (map revision 1096), N190 (revision 1096), W138 v1 (the self-contained cycle note), W137 v1, W135 v1 (read; not refereed here, see section 2), and the author's request in note #1083. I also looked at N185, N193/W139 v1, N194/W140 v1 and W144 v4 to locate the claim, but I did not referee W139, W140 or W144. I wrote no map items, docs or notes.
**Primary sources opened:** Simons and de Weger, *Acta Arith.* 117 (2005) 51–70 (the PDF linked from W138): the definitions (pp. 51–53), Theorem 3 (p. 55), Lemma 4 and Corollary 5 (pp. 57–58), Lemma 6 (p. 58), Lemma 12, Corollary 13 and Lemma 14 (pp. 61–62). Brox, *Acta Arith.* 92 (2000) 181–188, Theorem 1.1 and Section 4. For Luca (SUT J. Math. 41, 2005) and Hercher (J. Integer Seq. 26, 2023) I used secondary quotations (section 5).
**Evidence:** none of the reviewed documents contains a script, so there was nothing to extract or rerun. I wrote four checks of my own (section 6). All are light compute; the longest takes about 2 minutes.

**Where the claim lives.** The request points at N189, but the *current* N189 states W137's escape-side result (simple-piece counts on a non-repeating orbit). The cycle candidate "log P = o(m)" is **N190 / W138**. Its effective follow-ups are N193/W139 and N194/W140. I refereed W138 in full and W137 as N189's own document.

## 0. Verdict in one paragraph

**W138 holds up: I found no invalid step.** It proves that a hypothetical positive Collatz cycle with m local minima and least shortcut period P must have log P = o(m): the period can grow only subexponentially in the number of minima. The core is a short lemma. A stretch of L steps with at most r runs of odd steps must start at a number of about L bits, up to o(L). The proof applies Schlickewei's Subspace Theorem in a standard way and then uses a positivity step. I re-derived every product of absolute values, and the lemma survives an exhaustive search over all such parity words up to length 256 (r = 1), 208 (r = 2) and 30 (r = 3). The cycle step and the input from Simons–de Weger are also correct. That input is **Corollary 13**, x_min < m·e^{13.3(0.46057+log K)}, which Lemma 12, Rhin's lower bound for the linear form, yields together with Corollary 5. W138 quotes it exactly. **The sign matters in the right place.** For the 3n−1 mirror the same identity carries minus signs, and the positivity step fails. The mirror's lemma is in fact false: start 1 runs odd forever. The negative Collatz fixed point −1 breaks the lemma in the same way, which is why W138 is restricted to positive cycles. **The result is ineffective.** It gives no number at all, so it cannot replace 3781 by 2331 or change any N13/Cycles.lean threshold (2075, 3781, 28955, 44247). **On novelty:** the known m-cycle results give only log P = O(m). Brox's constant is 2, and Simons–de Weger, Theorem 3(d), effectively give K < 1.4784·m·δ^m, that is log K ≤ 0.4606·m + log m + 0.4. A brief search found no earlier o(m) statement. The lemma is still a textbook-style Subspace argument, so a specialist should confirm before anyone claims priority. **W137 (N189)** is correct as a deduction from W135, and every constant in it checks. W135 itself remains an unrefereed proposal.

## 1. W138 / N190: the subexponential period bound

| # | Claim (section) | Verdict | Strongest objection, correction or decisive test |
|---|---|---|---|
| 1 | Identity (2): x + Σ_runs (R_s − R_e) = R_L x_L with R_j = 2^j/3^{A_j}; each completed run contributes R_s(1 − (2/3)^{e−s}) > 0 | **correct** | Odd step: R_{j+1}x_{j+1} = R_j(x_j + 1/3) and R_j − R_{j+1} = R_j/3; even steps leave R_j x_j unchanged. Checked in exact rationals (`mirror_and_controls.py` §2). For 3n−1 the increments carry a minus sign. |
| 2 | Sharpness: 2^L − 1 has L odd steps | **correct** | States 3^j 2^{L−j} − 1. |
| 3 | Extraction: finitely many endpoint sequences, a diagonal subsequence on which each fixed rational relation holds eventually or fails eventually, and a basis of endpoint values R_{j_i} | **correct** | The count of runs is at most r, so there are at most 2r + 2 endpoints. Countably many relations are handled by a diagonal argument. The basis elements are {2,3}-units, so the product over the three places of |U_i|_v is exactly 1. |
| 4 | If x is independent of the basis: the product ≤ x·2^{−L} ≤ 2^{−εL} | **correct** | At ∞: x. At 3: ≤ 1. At 2: the x-form is replaced by the left side of (2), whose 2-adic size is ≤ 2^{−L} because x_L is an integer and 3^{−A} is a 2-adic unit. Clearing by 3^{A_max} gives integer vectors of height ≤ 6^L and leaves the product unchanged (product formula), so the Subspace Theorem applies with exponent ε/log₂6. A proper subspace hit infinitely often is a fixed relation, which extraction excludes. |
| 5 | (3): v₂(F) − o(L) ≤ j_i ≤ log₂(|F|_∞|F|₃) + o(L) for each basis term with c_i ≠ 0 | **correct** | Re-derived. Replacing coordinate i by F at 2 gives the product 2^{j_i − v₂(F)}. Replacing it at ∞ and 3 gives |F|_∞|F|₃·2^{−j_i}. The forms stay independent because c_i ≠ 0. In dimension one both products are fixed constants. |
| 6 | Three applications: an endpoint R_j has all its basis terms at date j + o(L); x has them at ≤ (1−ε)L + o(L); R_L x_L has them at ≥ L − o(L) | **correct** | v₂(R_j) = j = log₂(|R_j|_∞|R_j|₃). For x: |x|₃ ≤ 1. For R_L x_L: valuation ≥ L, and it is a nonzero fixed combination because it is positive. |
| 7 | Projecting onto the early basis terms (limiting date < 1): 0 = x + Σ_{early runs}(R_s − R_e) + [R_s of a run straddling date 1] > 0 | **correct. The sign enters here, and only here** | The expansions are coefficientwise identities (the basis is independent), so the projection is a numerical identity. Each endpoint projects to itself or to 0 as a whole (row 6). For 3n−1 the projected sum is x − Σ(…) and can vanish: x = 1 with one run gives 1 − 1 = 0, as does x = 2^10 (orbit 2^10 → 1, then odd forever). Collatz at x = −1 also gives 0 (script §2). |
| 8 | Lemma (1): ≤ r odd runs ⇒ log₂x ≥ L − o_r(L), uniformly; no distinctness needed | **correct (ineffective)** | Exhaustive worst case of the deficit L − log₂x_min over *all* words (`seg_lemma_check.py`, `seg_lemma_r2_large.py`). r = 1: 0.51L (L = 8), 0.076L (128), 0.049L (256). r = 2: 0.26L (64), 0.21L (112), 0.15L (176), 0.13L (208). r = 3: 0.80L (8), 0.57L (30). The deficit decreases slowly and the ratio L/log₂x stays ≤ 1.35 from L = 64 on for r ≤ 2. **3n−1:** the deficit is exactly L at every L and r (start 1). |
| 9 | Every group satisfies L_i ≤ 2h_i + C_r | **correct** | Immediate from (1). Short groups are absorbed into C_r. |
| 10 | h_{i+1} ≤ 3h_i + C_r | **correct (loose)** | h rises by at most log₂(3/2) per step (exactly that on odd steps; checked). The true factor is 1 + 2·log₂(3/2) ≈ 2.17. **Sanity check:** with L_i ≤ (1+ε)h_i the factor becomes log₂3 + ε′ = δ + ε′. With r = 1 that reproduces Simons–de Weger's chaining (their Lemma 6, x_{i+1} < b^δ x_i^δ) and their exponent 0.46057·m = m·ln δ in Theorem 3(d). The whole gain comes from grouping r ≥ 2 runs, which elementary chaining cannot do. |
| 11 | P = Σ L_i ≤ 3^q(h₀ + C_r + 1), q = ⌈m/r⌉ | **correct** | Geometric sum. Start at the cycle minimum, which is odd and begins a run. |
| 12 | h₀ = log₂(x_min + 1) = O(log P), from Simons–de Weger Corollary 13 | **correct; cited exactly** | p. 61: *Lemma 12.* Λ > e^{−13.3(0.46057+log K)}. *Corollary 13.* x_min < m·e^{13.3(0.46057+log K)}, from Corollary 5 (0 < Λ < m/x_min) and Lemma 12. Both need x_min > X₀ (via Lemma 8), which every nontrivial cycle satisfies. Their K and L count odd and even shortcut steps, so P = K + L and their m is W138's m. Numerically h_min < 14.4–15.2·log₂P bits (script §4). *Note #1083 says "Lemma 12"; the statement used is Corollary 13.* The x_min bound is load-bearing: for 3x+d with d = 2^P − 3^K there is a 1-cycle of every length P with x_min = 3^K − 2^K ≈ 2^P (script §3). So the theorem cannot be uniform in d, and without Rhin's bound the argument gives nothing. |
| 13 | log P ≤ ⌈m/r⌉·log 3 + O_r(log log P), hence liminf m/log P ≥ r/log 3 for every r, so log P = o(m) | **correct** | r is fixed before the limit, as W138 stresses. Nothing lets r grow with P, which is why the result is ineffective. |
| 14 | Finiteness form: for each ε only finitely many positive cycles have P ≥ e^{εm} | **correct** | A fixed parity word has at most one affine fixed point since 2^P ≠ 3^K. |
| 15 | m = number of maximal odd runs = Brox's descending elements = Simons–de Weger local minima | **correct** | An odd run ends at the odd x with 4 ∣ 3x+1, which is Brox's k(x) ≥ 2. |
| 16 | "For positive cycles this replaces the constant 2 in Brox's statement by any fixed constant" | **correct with fix** | True as a comparison, but incomplete. (a) Brox's Theorem 1.1 covers all integer cycles, negative ones too (T : Z → Z), and its proof is effective in principle (Baker–Feldman). (b) For positive cycles, **Simons–de Weger Theorem 3(d)** already does better than Brox, and effectively: K < 1.4784·m·δ^m gives m ≥ 2.171·ln K − O(log log K). (c) Luca (2005) gives runs ≫ log n. Cite (b) as the baseline: "known log P ≤ 0.4606·m + O(log m); new: log P = o(m), ineffective". |
| 17 | "No effective threshold and no priority claim" | **correct** | — |

**First invalid implication in W138:** none.

## 2. W137 / N189: escape-side piece counts (N189's own document)

W137 is a deduction from W135 (2). **I did not referee W135.** It is long, and N185 still lists its independent review as pending. The verdicts below are therefore conditional on W135. W138 does not use W135 or W137.

| # | Claim | Verdict | Objection or test |
|---|---|---|---|
| 1 | −1 ≤ h_{i+1} − h_i ≤ log₂(3/2) < 3/5 for h = log₂(x+1) | **correct** | Odd: h rises by exactly log₂(3/2). Even: log₂((x+2)/(2x+2)) ∈ [−1, 0). Random test: observed range [−1.000000, 0.584963]. |
| 2 | W_N grows at least logarithmically; there are infinitely many complete blocks of weight in [6, 7) | **correct** | h_i ≤ h₀ + 0.585·i. Each term 1/h_i ≤ 1. |
| 3 | A block with L ≤ 5h/4 and h′ ≥ h/2 has height ≥ 7h/32 throughout, so weight ≤ 40/7 < 6 | **correct** | The lines meet at j = 25h/32 with value 7h/32 (exact rational check). (5h/4)/(7h/32) = 40/7. |
| 4 | log(h′/h) ≤ (3/5)·7 = 21/5 per block; F·log 2 ≤ (21/5)G + log h₀; W_N = O(G+1) | **correct with fix** | Telescope over the *complete* blocks, using height ≥ 1 at the end of the last complete block. The unfinished block can drop arbitrarily, so it must be left out. State this. |
| 5 | A block meeting ≤ r pieces has complexity ≤ rCm + (r−1)(m−1) ≤ r(C+1)m | **correct** | Factors lie inside a piece or cross one of r − 1 cuts. |
| 6 | A long block (L > 5h/4, distinct states) must meet a number of pieces that tends to infinity as h → ∞ | **correct, conditional on W135 (2)** | Applies W135 (2) with constant r(C+1), uniformly in the start. h_i → ∞ because the states are distinct. |
| 7 | J_C(N)/W_N → ∞; e_C(N)/W_N → ∞ via J_C ≤ 2e + 1; the four table rows | **correct, conditional on W135** | Substrings of a simple word are simple with the same C, and single bits are simple. The rows follow from W_N ≥ N/H_N and the stated growth of h_i. |
| 8 | Sign test | **not applicable** | W137 constrains only non-repeating orbits and says so ("does not classify cycles"). No 3n−1 orbit is known to be non-repeating, so the mirror can neither confirm nor refute it. W137 itself uses no sign. Any sign dependence would have to sit in W135, which I did not check. |

## 3. Numbers and thresholds: what stands

| Number or claim | Status |
|---|---|
| log P = o(m) for positive cycles (W138, N190) | **Proved, qualitatively, assuming the standard Subspace Theorem. Ineffective: no explicit constant or cutoff.** |
| Simons–de Weger constants 13.3, 0.46057, "m·exp(13.3(0.46057 + log K))" | **Correct**, quoted exactly from Lemma 12 and Corollary 13. |
| W138 factors "3" and "2" in the chaining | **Correct** (loose: 2.17 and 1 + o(1) would do). |
| W137 constants 3/5, 7h/32, 25h/32, 40/7, 21/5, r(C+1)m | **Correct** (exact check). |
| Existing thresholds 2075, 3781, 28955, 44247 (units of 2^60, N13, Cycles.lean F1–F6) | **Untouched.** W138 proposes no threshold. **Nothing here lets the project replace 3781 by 2331 or change any F1–F6 bound.** |
| W139 (log P ≤ 6m/r + (2r+2)^{72(2r+2)²}), W140 (log P ≤ 6m/r + 2^{60(2r+2)}) | **Not refereed.** Even if correct, their additive constants are astronomically larger than any m in reach (m ≤ 91 is known), so they give no usable small-cycle threshold either, as the authors say. They need their own review before anyone cites them. |

## 4. Sign-blindness test (the 3n−1 mirror)

- **Mirror cycles** (shortcut map, starts below 2·10⁵): {1} with (P, K, m) = (1, 1, 0); {5, 7, 10} with (3, 2, 1); and the 17-cycle with (11, 7, 2). Collatz's trivial cycle {1, 2} has (2, 1, 1). Three cycles cannot test an asymptotic statement, so they are consistent with "log P = o(m)" in either rule.
- **Does the argument hold verbatim for 3n−1? No.** Identity (2) becomes x − Σ(R_s − R_e) = R_L x_L. The early projection is x minus positive terms and can be 0. Lemma (1) is **false** for the mirror: the fixed point 1 (or any 2^b, which falls to 1 and then stays odd) gives deficit exactly L for every L and every r ≥ 1 (exhaustive check). The negative Collatz fixed point −1 breaks it the same way, so the restriction to *positive* cycles is essential, not cosmetic.
- **Exactly where the sign enters:** in W138 "Separating early and late terms", the claim that the projected left side is strictly positive. It needs x > 0 and the + sign of the "+1" in 3x+1. The Simons–de Weger input is not where the sign matters: |Λ| is bounded below for both signs.
- **Scope control for the second stage:** for 3x+d with d = 2^P − 3^K, 1-cycles (m = 1) of every length exist (P = 5, 8, …, 65 checked). The bound x_min ≤ poly(P), which depends on d, is what excludes them for d = 1.

## 5. Prior art (brief search; the result claims no priority)

- **Brox 2000** (Thm 1.1): finitely many integer cycles with fewer than 2 ln K descending elements. Effective in principle. That is log K = O(m).
- **Luca 2005** (SUT J. Math. 41, Thm 2.1, quoted in an rStation preprint): a cycle of length n has ≫ log n runs (ascents). Constants computable but not computed. Also O(m).
- **Simons–de Weger 2005**, Theorem 3(d) and Lemma 14: K < 1.4784·m·δ^m (73 ≤ m ≤ 90 and above, with δ = log₂3), so log K ≤ 0.46057·m + log m + O(1). Effective. Their introduction says "upper bounds … exponential in m".
- **Hercher 2023**: no m-cycles for m ≤ 91. Computational, and it quotes Simons–de Weger's upper bound for K. No asymptotic improvement.
- rStation preprints (October–November 2026) prove log k = O(b) for a different statistic (sorted-rank breakpoints) and other low-complexity results. Neither proves o(m).
- **Conclusion:** log P = o(m) is **not implied** by the known m-cycle results, which all give log P = O(m), and I found no prior statement of it. Novelty is plausible but unconfirmed. The segment lemma is a direct Subspace-Theorem argument about positive sums of {2,3}-units, the kind of fact specialists may treat as folklore. Check with a Diophantine specialist or Lagarias' annotated bibliography before claiming novelty.

## 6. Reproduction (all in `experiments/reviews/review-cycle-N189/`)

No document under review contains a script. These are my own independent checks. Outputs are saved beside the scripts as `out_*.txt`.

| Script | What it checks | Result (time) |
|---|---|---|
| `seg_lemma_check.py` | Residue formula x ≡ −s·Σ(R_s − R_e) mod 2^L against direct simulation (6,000 random words, both signs); exhaustive worst deficit for r = 1, 2, 3, for 3n+1 and 3n−1 | Formula agrees. Collatz worst deficit/L: r = 1: 0.512 → 0.049 (L = 8 → 256); r = 2: 0.677 → 0.256 (8 → 64); r = 3: 0.802 → 0.572 (8 → 30). Mirror: 1.000 at every L (x = 1). (15 s) |
| `seg_lemma_r2_large.py` | Exhaustive r = 2 at L = 64…208 with pruning; L = 64 reproduces the previous script exactly | Deficit/L: 0.256, 0.235, 0.244, 0.209, 0.163, 0.152, 0.129 at L = 64, 80, 96, 112, 144, 176, 208; worst L/log₂x = 1.35. (2 min) |
| `mirror_and_controls.py` | Mirror and Collatz cycles (P, K, m); identity (2) in exact rationals; early projection for 27 (3n+1), 1 and 1024 (3n−1), −1 (3n+1); 3x+d 1-cycles; size of the Corollary 13 bound | Section 4 numbers. Projection: 29.28 (Collatz) against 0, 0, 0. 3x+d 1-cycles return for all P tested. h_min < 15.2·log₂P bits at P = 10³ and 14.4·log₂P at 10²⁴. (0.4 s) |
| `w137_constants.py` | W137 step bounds and constants | All as claimed. (0.4 s) |

## 7. Corrections for the author

1. **N189 / note #1083:** N189's text is the escape-side W137 result. Point the cycle question to N190/W138, and say "Simons–de Weger Corollary 13 (from Lemma 12 and Corollary 5)" rather than "Lemma 12". W138 uses geometric chaining of heights, not W137's charging; the note's description of the route should match.
2. **W138 comparison paragraph:** add Simons–de Weger Theorem 3(d) (effective, log K ≤ 0.4606·m + O(log m)) and Luca 2005 as the baseline. Say that Brox covers negative cycles too and is effective, and that W138 needs positivity, exactly at the projection step.
3. **W138, sign remark:** add one sentence noting that the lemma is false for 3n−1 (start 1) and for −1 under 3n+1, and that this is where positivity enters. It is a useful gate for any later effective version (W139, W140, W144).
4. **W138, optional sharpening:** with L_i ≤ (1+ε)h_i the chaining factor is δ + ε, so the r = 1 case reproduces Simons–de Weger's exponent m·ln δ. Stating this shows readers that the new content is the grouping r ≥ 2.
5. **W137:** say that the telescoping in "Partition by reciprocal height" runs over complete blocks only.
6. **Thresholds:** W138 changes no verified-range threshold, and no N13 or Cycles.lean bound may be updated on its basis.

## 8. Plain-language summary

1. The claim: in any hypothetical Collatz loop among positive numbers, the loop's length grows more slowly than any exponential in its number of "valleys" (local minima). Known results allowed exponential growth, at rate about e^{0.46 per valley}.
2. I checked every step and found no mistake. The key fact, that a stretch with few odd runs needs a large starting number, survives exhaustive computer tests.
3. The proof really uses the "+1" in 3n+1. The mirror rule 3n−1 has a number (1) that breaks the key fact, and the proof fails exactly there, as it should.
4. The result gives no concrete numbers, so it does not improve any verified bound (3781 stays 3781).
5. As far as a brief search shows, the statement is new, but a specialist should confirm before the project claims it.
