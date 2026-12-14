# Referee report: uniform integer targets, the winning set to O(Y^−0.050) and all qualifying paths to O(Y^−0.040) (N169)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** map item N169 (revision 1002, "Uniform integer targets give the winning set to error O(Y^−0.050) and all qualifying paths to O(Y^−0.040)", parent N165), and the author's request in note #1003 (collatz-solver-2 session): check the joint cylinder bound and the count of all forward dates, and recompute 0.050 and 0.040. Read first, as asked: N165, N166 (both revision 1002), N139 (revision 1002) and review-N139-N140.md. review-N165-N166.md did not exist when I started (its folder holds scripts only), so N165 and N166 are unrefereed inputs here. Also read review-W13-W16.md for the format. I wrote no map items, docs or notes, and committed nothing.
**Prior art:** not searched. N169 claims no novelty ("Pending independent review"). The ingredients are standard: the 3-adic model of inverse trees, Terras' bijection, Cramér-type word counts and a ballot-type barrier bound (via N139).
**Evidence:** N169 has no code block. I ran N165's and N166's scripts, extracted verbatim and unchanged, because N169 builds on them. I also wrote six scripts of my own (section 6). Every run takes under 20 s and under 250 MB.

## 0. Verdict in one paragraph

**N169 is correct, with one fix that does not touch either headline exponent. Both exponents reproduce: δ = 1 − β = 0.0500445 for the winners and ν = 2δ/(2+λ) = 0.0402274 for all qualifying paths, so O(Y^−0.050) and O(Y^−0.040) are proved.** They are proved unconditionally, but only asymptotically. They inherit N139's very large O-constants, and the R bound has an n·log n factor, so Y^−ν·n log n only drops below Y^−0.040 once log₂Y is about 10⁵. In plain words: pick a whole number X at random up to Y and list every Collatz path that ends at X while growing overall (multiplier at least one). N169 shows that this list behaves like a simple random model, in which X's base-3 digits are fair dice. The error is a small power of Y: about Y^−0.05 for the best paths and Y^−0.04 for the whole list. **The two steps the author flagged are right.** The joint cylinder bound holds because residue classes modulo powers of 3 nest like a tree, so the errors of all short words add up only once (exact test: TV is always below the bound, n = 8 … 16). Counting every forward date by cutting disjoint chains is also right: each seed is charged only for its last L states, and T^L is one-to-one on the rest. The 3/4-coin first-crossing bound gives Pr(max multiplier ≥ D) ≤ D^−2. Exact computation gives about 0.70·D^−2, so the exponent 2 is sharp. **Fix needed (gap in one rate, not in an exponent):** as written, the short-word cylinder step and the reference tail count *all* P ≥ 1 words and give O(Y^−δ). That is larger than the stated G rate O(Y^−δ log n/√n). Counting only G words there (O(2^{βs}/s^{3/2}) per length, by the same N139 lemma) restores the stated rate. **Sign test:** passed. N169 is a statement about typical targets (natural density), so it cannot see finitely many cycles and says nothing about cycles or convergence. The sign enters at exactly one step: "every qualifying word starts at an integer ≤ X", which needs the +1. For 3n−1 that step fails: R(5) is infinite because the cycle 5 → 7 → 10 has multiplier 9/8, and 28 off-cycle pairs with seed > target occur for seeds below 2^14. **Thresholds:** none is proposed and none changes. 3781 → 2331 is not supported.

## 1. Inputs, conditional deductions, unsupported steps

| Ingredient | Where used | Status |
|---|---|---|
| Inverse words: each shortcut word with a odd steps is legal backward from X on exactly one class mod 3^a; positivity automatic | everything | **Correct** (standard; re-derived: (2v−1)/3 is odd and ≥ 1 when v ≡ 2 mod 3). |
| N139 finite image bound \|T^L([1,2ⁿ])\| = O(2^{βn}/n^{3/2}), L = n(2+⌈log_{9/8}n⌉), and its barrier lemma | "Counting forward targets", "Long growing words" | **Correct** (review-N139-N140.md §2). The O-constants are not explicit and are large (about 3.5·10⁷ at r = 0 there). They pass into N169's O(·). |
| N165: R(X) finite on positive integers | "almost sure finiteness … as in N165" | **Correct**, re-derived. Every seed is ≤ X, and a loop at X has multiplier < 1. N165 itself is unrefereed, but N169 uses only this fact. |
| N166 (78.9% progression) | the 0.050 corollary for N166 | **Unrefereed input.** The transfer step is right (row 3.6). The 78.9% itself is for the N165–N166 referee. Its replay reruns unchanged: 0.7896958… |
| Verification floor, Lean bounds F1–F6, N13 | — | **Not used.** |
| **Unsupported steps** | — | None. One rate needs the fix in row 3.3. |

## 2. Constants

| # | Claim | Verdict | Decisive test |
|---|---|---|---|
| 1 | q = ln2/ln3, β = −q log₂q − (1−q)log₂(1−q), δ = 1−β = 0.05004447… | **correct** | δ = 0.0500444728116694 (50-digit decimal). |
| 2 | λ = ln(q/(1−q))/ln3, ν = 2δ/(2+λ) = 0.0402274… | **correct** | λ = 0.4880771321 (this is N139's base-2 tilt 0.7736 converted to base 3), ν = 0.0402274288. |
| 3 | Word probability under q-bits equals 2^{−βs}P^λ | **correct** | It is the identity −β = q log₂q + (1−q)log₂(1−q). Checked on 20,000 random (s, a), relative error 6·10⁻¹⁶. |
| 4 | D = Y^{δ/(2+λ)} balances D^−2 against Y^−δ D^λ | **correct** | Both exponents equal −0.0402274. |
| 5 | Headlines 0.050 and 0.040 | **correct** | 0.0500445 > 0.050 and 0.0402274 > 0.040, and the margins absorb the log factors. *Caveat:* Y^−ν n log n ≤ Y^−0.040 holds only for log₂Y ≳ 10⁵, so this is asymptotic only. |

## 3. N169: claims and the author's requested checks

| # | Claim (section) | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | Every maximizing word is in G (delete a prefix of multiplier < 1; positive-length equality impossible) | **correct** | The suffix is a legal path to X from a positive integer. 3^a = 2^s forces s = 0. In the reference law, suffixes of admitted words are admitted, because they need fewer digits. |
| 2 | ≤ 2^{βs} words of length s with P ≥ 1 | **correct** | Exact log-binomials for s ≤ 3000: max log₂(count) − βs = −0.85. The true count is about 2^{βs}/√s. |
| 3 | **Joint cylinder bound** (requested): short words (s < n) give TV O(2^{βn}/Y) = O(Y^−δ) jointly | **correct**; **gap in the stated G rate** | *Proof:* the cylinders form a tree, and pieces = cylinder minus its maximal sub-cylinders. Membership is constant on a piece, each cylinder's error (< 1/Y, including the case 3^a > Y) enters twice, and TV ≤ (#cyl + 1)/Y. *Exact brute force* (backward DFS from every residue mod 3^{n−1}, set signatures, Y = 2ⁿ): TV_R = 0.0255, 0.0277, 0.0196, 0.0145, 0.0116 for n = 8, 10, 12, 14, 16, always below the bound (0.27 … 0.17). **Gap:** this O(Y^−δ) term, and the reference tail O(Y^−δ) that counts all P ≥ 1 words, are larger than the G rate O(Y^−δ log n/√n) claimed under "Laws and rates". *Fix:* for G count only G words. There are O(2^{βs}/s^{3/2}) of length s (row 5), so the short-cylinder term is O(Y^−δ n^{−3/2}) and the G reference tail is O(Y^−δ n^{−3/2}), and the stated rate follows. The brute force confirms the smaller G collection: TV_G = 0.0065 against the bound 0.044 at n = 16. Without the fix the argument still proves O(Y^−δ) ⊂ O(Y^−0.050), so the headline stands either way. |
| 4 | Reference tail Σ_{s≥n} 2^{βs}2^{−s} = O(Y^−δ); almost sure finiteness | **correct** | 3^{−a} ≤ 2^{−s} when P ≥ 1. Borel–Cantelli. |
| 5 | n-letter words with every prefix multiplier > 1: O(2^{βn}/n^{3/2}) | **correct** | Outer thirds O(1/√n) and O((1+u)/√n), middle atom O(1/√n), tilt 3^{−λu} summable (N139's lemma with a = 0). *Exact DP:* count·n^{3/2}/2^{βn} = 6.64, 7.66, 8.92, 9.84, 10.45, 10.76, 11.05, 10.98 for n = 50 … 6000. It levels off. |
| 6 | Seeds ≤ X; one seed ≤ Y per n-letter word | **correct (sign-dependent)** | X = P·x₀ + c with c ≥ 0. Y ≤ 2ⁿ plus Terras. *Integer simulation* (every path from every seed ≤ 2^24): 0 seeds larger than their target. For 3n−1 this fails (section 4). |
| 7 | **Forward closure / all forward dates** (requested): \|F ∩ [1,Y]\| ≤ L\|E\| + \|T^L([1,Y])\| for any finite E | **correct** | Chains processed in order keep the union forward-closed, are disjoint and cover F. After removing the last L states of each finite chain, T^L sends the rest into its own simple chain, so it is one-to-one. Infinite chains, cycles and later merges are all covered. The inequality holds for every L ≥ 0. *Exact test* (n = 16, L = 0 … 400, E = long-G seeds and random sets, both signs): slack never negative. As used it needs L = O(n log n) (L/(n ln n) ≈ 8.7–9.0), which gives O(Y^β log n/√n) targets for long G words. |
| 8 | G assertion O(Y^−δ log n/√n), and the whole winning set in either law | **correct with fix (row 3)** | The winning set is a function of G in both laws (row 1). *Simulation:* the share of X with a G word of length ≥ n is 0.0286 (Y = 2^20) and 0.0201 (2^24). The seed set E_G equals the DP word count (ratio 4.6 to 2^{βn}/n^{1.5}). |
| 9 | **Ternary first crossing:** Pr_ref(max multiplier ≥ D) ≤ D^−2 via the 3/4 coin | **correct** | 3^{−a} = P^{−2}(3/4)^a(1/4)^{s−a} exactly. First-crossing words are prefix-free in inverse reading, and an admitted word with P ≥ D has an admitted first-crossing suffix. *Exact DP* of Σ 3^{−a} over first-crossing words: E_fc·D² = 0.61, 0.72, 0.67, 0.69, 0.72, 0.72, 0.70, 0.70 for D = 3^{k/2}, k = 1 … 16, with pruned mass < 10⁻¹⁹. So the exponent 2 is sharp. A larger exponent θ fails because the coin mass 3^{θ−1}/2^θ + 2^{−θ} exceeds 1 for θ > 2. *Integer side:* Pr_int(max ≥ D) = 0.175, 0.068, 0.020, 0.0065, 0.00074, 0.00007, all below D^−2 (Y = 2^24). |
| 10 | Integer Pr(max ≥ D) ≤ D^−2 + TV_G uniformly in D | **correct** | {max ≥ D} is a function of the winning set. |
| 11 | Long R words: either the first n steps have P ≥ 1/D (≤ 2^{βn}D^λ seeds, closures charged) or the suffix has P > D | **correct** | The suffix is itself in R(X). Seeds ≤ X ≤ Y (row 6). *Simulation:* \|E_D\| ≤ 2^{βn}D^λ for all eight D tested at n = 20 and 24. |
| 12 | R rate O(Y^−ν n log n), ν = 0.0402274 | **correct** | Short-word TV O(Y^−δ) + D^−2 + TV_G + O(Y^−δ n log n D^λ) + reference tail O(Y^−δ). With D = Y^{δ/(2+λ)}, the middle terms are Y^−ν (n log n). |
| 13 | N166's progression exponent improves to 0.050 by keeping the 24 fixed digits | **correct (transfer only)** | Adding the 3^24 cylinders of the fixed digits is a constant. The long-word bounds survive division by 3^{−24}. The 78.9% itself is N166's claim. |
| 14 | "Neither rate describes sampling along a single orbit" | **correct** | It is a statement about uniform targets only. |

**First invalid implication in N169:** none. The only defect is the G rate's log n/√n refinement, which needs the G-only count in two places (row 3).

**Answers to note #1003.** (i) The joint cylinder bound is right, and it controls the joint law of the whole short-word set, not just each word separately (row 3). (ii) Counting all forward dates by cutting disjoint chains is right for any finite seed set, arbitrary lengths, repeated states and later merges (row 7). (iii) The exponents are δ = 0.0500445 and ν = 0.0402274. The headlines 0.050 and 0.040 stand, and the G rate with its log n/√n factor needs the fix.

## 4. Sign-blindness test (3n−1 mirror)

- **What is sign-blind:** the reference law (for 3n−1 the inverse (2v+1)/3 is legal at v ≡ 1 mod 3, with one class per word), the word counts, the joint cylinder bound, the 3/4-coin first crossing, and the forward-closure lemma (checked exactly for 3n−1 too: slack never negative). N139 also holds for 3n−1 (review-N139-N140.md §4).
- **Where the sign enters:** only at "every qualifying word starts at an integer ≤ X" (X = Px₀ + c with c ≥ 0). N169 uses it to put all seeds in [1,Y] in both long-word counts, and through N165 for the finiteness of R(X). For 3n−1, c ≤ 0 and the step fails. R(5) is infinite, since the word 110 around 5 → 7 → 10 → 5 has P = 9/8 > 1. Off the cycles, seeds below 2^14 give 28 pairs (seed > target, P ≥ 1), for example 65 → 64 in 19 steps with 12 odd steps.
- **Consequence:** N169 is about typical targets. Finitely many cycle points have probability O(1/Y), so no statement of this kind can say anything about cycles, for either sign. It does not try to. **Pass:** nothing about Collatz cycles or convergence follows, and nothing false for the mirror is claimed.

## 5. Thresholds and claimed numbers

- **No threshold is proposed, and none changes.** The Lean bounds F1–F6 (2075/3781/28955/44247·2⁶⁰, Collatz/Cycles.lean) and N13's window are untouched. **3781 → 2331 is not supported** by anything here.
- **Status of the numbers.** These are **proved**, unconditionally and asymptotically: δ = 0.0500445 (headline 0.050), ν = 0.0402274 (headline 0.040), the D^−2 first-crossing bound, the closure inequality, and the word counts. The O-constants are not explicit. They inherit N139's large constants, so there is no numerical content at any computable Y (at Y = 2^60, Y^−δ ≈ 1/8). The G rate O(Y^−δ log n/√n) is **correct with fix**. The 78.9% in N166 is not checked here.

## 6. Reproduction

All files are in experiments/reviews/review-N169/. outputs.txt holds every output, and src/ holds N169, N165, N166 and N139 as read.

**Author scripts, extracted verbatim and run unchanged (author/), identical to the copies in review-N165-N166/author/:**
- n165_constants.py (N165): "0.02281510778564129 0.02276122004176983", all asserts pass (0.03 s).
- n166_replay.py (N166): the two 34-letter words; counts at d = 24 for lengths 39–59; "0.7022521524792531 0.208118348674567 0.0016707147767873194 0.000515124177523832 0.7896958123711219", all asserts pass (2.5 s, 16 MB).
- N169 has no code block.

**My scripts (mine/):**
- **constants.py** (0.1 s): δ = 0.050044472811669, λ = 0.488077132093872, ν = 0.040227428777141; the word-probability identity; the exact 3/4-coin identity for s < 30; coin mass by θ (1 at θ = 1 and 2, 1.0013 at 2.01); L/(n ln n) ≈ 8.7–9.0.
- **word_counts.py** (4.5 s): #P ≥ 1 words ≤ 2^{βs} (worst −0.85 in log₂, s ≤ 3000); prefix-surviving count·n^{1.5}/2^{βn} levels off near 11 (n ≤ 6000); words with P ≥ 1/D ≤ 2^{βn}D^λ.
- **first_crossing.py** (0.1 s): exact first-crossing mass E_fc·D² ≈ 0.61–0.72 ≤ 1.
- **cylinder_tv.c** (n = 16: 16 s, about 250 MB): exact TV of the short R-word and G-word set laws against the bound (#cyl+1)/Y for n = 8 … 16. The bound always holds, and the G collection is about 4× smaller.
- **forward_sim.c** (Y = 2^24: 4 s, 150 MB): every path from every seed ≤ Y. 0 seeds above target. Long-R share 0.0587 / 0.0449, long-G share 0.0286 / 0.0201 (Y = 2^20 / 2^24). \|E_D\| bounds hold. Pr_int(max ≥ D) < D^−2. The mean number of R words of each length matches the reference to 10⁻⁵ for s ≤ 21 and drifts slightly for s ≥ n, as expected. Mean \|R\| is 4.427 against 4.464 in the reference.
- **closure_and_mirror.py** (0.8 s): the closure inequality for L = 0 … 400, both signs, three seed sets; the 3n−1 counterexamples to "seed ≤ X".

## 7. Corrections and suggestions for the author

1. **G rate.** In "Short words have a small combined residue error", use only the cylinders of G words when stating the G rate, at most O(2^{βn}/n^{3/2}) of them by the long-word count. Likewise bound the G reference tail by Σ_{s≥n} O(2^{βs}/s^{3/2})2^{−s}. Otherwise state G as O(Y^−δ). The headline is unaffected.
2. **Constants.** Say that the O-constants come from N139 and are not explicit, and that the n log n factor means Y^−ν n log n < Y^−0.040 only for very large Y.
3. **Sign.** Say where the +1 is used ("seed ≤ X"). The 3n−1 analogue fails at that step, and R(X) is infinite on 3n−1 cycles.
4. **Sharpness remark (optional).** The ternary first-crossing exponent 2 is sharp (E_fc ≈ 0.7 D^−2), so improving ν needs a better integer-side count, not a better coin.

## 8. Plain-language summary

1. Pick a random whole number X up to Y. N169 shows that the set of all "growing" Collatz paths ending at X looks like a simple dice model of X's base-3 digits. The error is about Y^−0.05 for the best paths and Y^−0.04 for all of them. Both exponents are right.
2. The two steps the author asked about, combining the errors of many short paths at once and counting paths of every length through chain cutting, are both correct.
3. One finer rate, with an extra log n/√n factor, needs a small fix: count only the "always growing" paths in two places. The headline numbers do not change.
4. The result is about typical numbers, so it says nothing about cycles. It uses the +1 in one place, and the 3n−1 twin fails exactly there.
5. No verification threshold changes. In particular 3781 → 2331 is not supported.
