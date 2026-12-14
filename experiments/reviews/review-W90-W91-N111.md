# Referee report: minima forced by a failed descent at the critical counts (W90, W91; N111)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W90 v3 ("How many small integers must survive both forward and backward tests?"), W91 v1 ("Replay • Bounds for minima and all possible time shifts"), map item N111 (revision 919), and the author's request in note #799 on N111. Read for context and dependencies: W85 v7, W86 v3, W87 v2, W88 v1, W89 v1, N109 and N110 (revision 919), review-W85-W86-N109.md, review-W87-W89-N110.md (finished while I worked; no error found in W87–W89), review-W13-W16.md for format, and the statement list of Collatz/OpenPath.lean (W85's reduction, with the verification and the W86 cover as hypotheses). I wrote no map items, docs or notes, and committed nothing.
**Prior art:** not searched. W90 claims no novelty and no contradiction; it derives necessary conditions from the project's own W85/W87/W89 results.
**Evidence:** the four W91 code blocks and the W89 rational check, extracted verbatim and run unchanged, plus three independent scripts of my own, including an integer-level test of the replacement-chain lemma on 573,000 real moves and 600 chains for both 3n+1 and 3n−1 (section 6). Every script ran in under 45 s and well under 2 GB.

## 0. Verdict in one paragraph

**I found no error. Every step the author asked about holds, and every number in W90, W91 and N111 reproduces exactly from an independent computation. Nothing here moves a threshold.** In plain words: W85 showed that a number that never reaches 1 must fall below its start whenever its growth factor 3^a/2^n drops below one, for every length below N = 217,976,794,617 steps. W87 and W90 ask what would have to happen if a path of exactly that length (with A = 137,528,045,312 odd steps) ended at or above its start. W90's answer: there would have to be at least **13,822** different integers below 2^81 that are "minima at depth 1,053", meaning no smaller positive integer can merge with any of their first 1,054 states within 1,053 steps. At least **309** of them lie below 16·B (B = 2075·2^60), any two differ by more than **1,379,026**, and **6,911** can be picked with all gaps above 11 billion. At depth 24,726 at least **33** such minima are still forced (17 with gaps above 11 billion). The method: start from each small state on the path, keep replacing it by a smaller integer that merges with it, and keep track of a "date" that says how far each replacement shifts the time of merging. The four points the author asked about hold. (a) **Zero-shift replacements** (a smaller integer meeting after the same number of steps) really occur — about 8% of all moves in my integer test — and W90 handles them correctly: they do not change the date and only make the ratio smaller. (b) **The deadline for eventual agreement** D = 7L + K is right: every earlier date in a chain is at most 7L after the final date, and each meeting adds at most K steps. (c) **The costs at the two ends** (final dates before 0 or at/after N) are at most L and R, by an exponential sum, however many zero-shift moves there are. (d) **Signed odd-count differences** in the W89 extension are fine: the lattice decomposition and the case analysis never use the sign of the difference, and only m = 1 (lag exactly 114,208,327,604) can give a gap below 11 billion. **Status:** conditional, like W85: it rests on verification below 2075·2^60 (claim C06) and on the W86 computer search; nothing in W90 is in Lean. It does not need the W88 search or any verification above B. **Most serious caveat (meaning, not correctness):** these are necessary conditions with no contradiction in sight. A standard random-walk heuristic expects about 3·10^8 integers below 2^81 to stay above their start for 1,053 steps, far more than the 13,822 required. Only the depth-24,726 statement asks for something heuristically extreme, and turning that into a proof would need exactly the missing upper bound the author names. **Thresholds:** none replaced. The strict boundary 217,976,794,617 and every Lean level (2,159/2,177/2,323/2,727/3,781) are unchanged; W90 claims no threshold. **Sign test:** passed. In the 3n−1 mirror no segment with 3^a < 2^n ends at or above its start, so W90's premise is empty there. The chain-and-date machinery is sign-blind (it passes my integer test for 3n−1 too). The sign enters only through the budget Σ B/x_i > 4z (from the factors 1 + 1/(4X) > 1) and through W85's correction bound, both used in the counting and spacing steps.

## 1. Inputs and status

| Ingredient | Where used in W90 | Status |
|---|---|---|
| VerifiedBelow(2075·2^60) (C06 snapshot) | every integer in a chain is nonconverging, so at least B; corrections at most K/(3B) | **Input**, as for W85. |
| W85 bound (W86 search, θ = 0.5488) | no repeat with period below N (distinct dates, distinct kept minima, disjoint paths); correction ≤ (θb + 220)/3 in the spacing step | **Computer-certified**, reviewed in review-W85-W86-N109.md; OpenPath.lean takes the cover as a hypothesis. |
| W87 budget Σ_{i<N} B/x_i > 4z (with X = x + 1/4) | the lower bound on the number of dates | Correct (review-W87-W89-N110.md; re-tested below). W90 calls it "the first budget calculation in W87"; it is W87's second inequality. |
| W87 phase bound W(81,0) < 50 | the cost of states at or above the cutoff V | Correct; maximum 49.826418 (recomputed below). |
| W89 lattice arithmetic (g, z, the basis (R₀,S),(N,A)) | spacing | Correct (both reviews; W89 script re-run). |
| W88 search, verification below H | — | **Not used.** I confirm the independence claim. |

## 2. W90

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | Definition: w is a minimum at depth K if every positive v with T^s(v) = T^r(w), 0 ≤ r, s ≤ K, has v ≥ w. Minima are 3 mod 4 and not 2 mod 3 | **correct** | w even: T(w) < w. w ≡ 1 mod 4: T²(w) = (3w+1)/4 < w. w ≡ 2 mod 3: v = (2w−1)/3 is odd and T(v) = w. Integer test: all 724 depth-10 minima in [10^6, 10^6 + 30,000) pass. |
| 2 | The first 1,054 states of different minima are disjoint; no repeat inside one path; 13,822·1,054 = 14,568,388 states | **correct** | A shared state makes the larger start fail its own test. A repeat inside one path gives an eventually periodic nonconverging orbit with period ≤ K < N, which W85 forbids (over a cycle 2^h = 3^b∏(1 + 1/(3x)) > 3^b). |
| 3 | Replacement chain: every v is nonconverging (so ≥ B) and the chain stops by strict decrease | **correct** | If v reached 1 before step s, then T^r(u) would be 1 or 2. |
| 4 | Dates: v gets t + h with h = r − s; the paths then agree from date t + r on | **correct** | Immediate from T^r(u) = T^s(v). Dates may be negative. |
| 5 | Product formula: |log(u/v) − (h log 2 − e log 3)| ≤ ε = K/(3B) | **correct** | Each path's correction lies in [0, (#odd)/(3B)]. Integer test (check 1): 0 violations in 273,165 Collatz moves and 322,048 mirror moves. |
| 6 | **Zero-shift moves (h = 0)**: free for dates; may be dropped from the ratio product because v/u < 1 | **correct** | Request item. They are real: 21,669 of 273,165 Collatz moves (7.9%) at K = 20. They never change a date and only lower w/x. They are excluded from the 700,000 count, which only needs nonzero-shift moves. |
| 7 | Farey lemma: with p/q < log2/log3 < a/b, aq − pb = 1, q, b ≤ K < q + b, every 0 < |h| ≤ K and every integer e give |h log 2 − e log 3| ≥ min(d₊, d₋) | **correct** | In the basis (q,p),(b,a) the coefficients of (h,e) cannot both be positive (h < q + b) nor both nonpositive (h > 0). Brute force over all h ≤ K at 80 digits matches min(d₊, d₋) exactly at all four depths. |
| 8 | A decreasing move with h ≠ 0 has Δ > 0; then e ≤ hp/q (h > 0) or e ≤ ha/b (h < 0); h ≤ R·log(u/v) and |h| ≤ L·log(u/v) | **correct** | For h > 0: Δ = αd₊ + |β|d₋, h ≤ αq, and log(u/v) ≥ Δ − ε ≥ α(d₊ − ε). The negative case is symmetric. crosscheck.py passes; integer test: 0 violations of e-bounds or shift bounds. |
| 9 | Fewer than 700,000 nonzero-shift moves; error factor below 1 + 10^−10 | **correct** | Each such move loses more than 10^−5 in log; total loss < log(U/B) = 6.918 < 7. e^{700000ε} ≤ 1/(1 − 700000ε). |
| 10 | B/x_i ≤ w/x_i ≤ (1+10^−10)·3^{⌊jp/q⌋}/2^j (j ≥ 0) or 2^{−j}/3^{⌈−ja/b⌉} (j < 0); each j at most once per final date; sum C | **correct** | Summing the per-move bounds gives Σe ≤ jp/q and ≤ ja/b. C = 4,346 / 102,913 / 612,486 / 246,931,184 recomputed independently (Decimal, own Farey search). Integer test: w/x ≤ bound(j) in all 600 chains (largest ratio to the bound 1 + 6·10^−12, inside the allowed error factor). |
| 11 | **Costs at the endpoints**: final date t < 0 costs at most L in total, t ≥ N at most R | **correct** | Request item. t < 0 means negative shifts ≥ i + 1, so log loss ≥ (i+1)/L and Σ_i e^{−(i+1)/L} < L. Same for R. The shift bounds use the total log loss, so zero-shift moves cannot spoil them. |
| 12 | **Deadline**: the kept minimum joins the trajectory by date t + D, D = 7L + K | **correct** | Request item. The date of any earlier chain member is t + Σ(−h) over later moves ≤ t + L·log(u_k/w) < t + 7L; its meeting is at most K later; after the last meeting all agree. Integer test (check 5): agreement holds at τ = t + ⌈L·log(x/w)⌉ + K in all 600 chains, both signs. |
| 13 | One kept minimum per final date; the same integer cannot be kept at two dates | **correct** | Two dates t₁ < t₂ make the original orbit eventually periodic with period t₂ − t₁ < N; W85 forbids it. |
| 14 | High states: Σ over x_i ≥ V of B/x_i ≤ 50(⌊N/81⌋+1)B/V | **correct** | W(81,0) max = 49.826418 (own grid of 200,000 points plus all 81 breakpoints); 3,000 random 81-step blocks of real integers give at most 35.43. |
| 15 | Counts: 1,948,071 / 82,266 / 13,822 / 33 below 2^81; 43,683 / 1,844 / 309 / none below 16B | **correct** | Recomputed independently. At depth 24,726 the 16B bound is negative (no claim), as W91 says. 309 of the 13,822 are the same kept set. |
| 16 | **Spacing, signed b′**: (h,b′) = k(R₀,S) + t′(N,A) with k = Nb′ − Ah ≠ 0; for k > 0, t′ ≤ 0; for k = −m, t′ = ⌊mR₀/N⌋ + 1 ≤ f + j | **correct** | Request item. k = 0 would need N | h. The decomposition and both cases hold for any integer b′; the bound on u's correction uses its actual odd count b′ + c ≥ 0, not the sign of b′. The coefficient of t′ is z − θA/3 < 0, so replacing t′ by f + j is valid. |
| 17 | Gap > 1,379,026 at depth 1,053; only m = 1 (lag P) gives gaps ≤ 11 billion at all four depths; at most one close partner per minimum since 2P > N; keep ⌈M/2⌉ | **correct** | m = 1 bound 1,379,107.2 (exact); k > 0 gives ≥ 1.1003·10^10; every m from 2 to 200,000 gives ≥ 2.298·10^10. At depth 24,726 the m = 1 bound is negative (−28.9 million), so W90 correctly claims only the 17 separated minima there. |
| 18 | "Does not yet give a contradiction"; missing piece is an upper bound on minima feeding one trajectory | **correct, and important** | Heuristic (not proof): about 3·10^8 integers below 2^81 are expected to stay above their start for 1,053 steps, against 13,822 required. At depth 24,726 the heuristic count is e^{−801}, so 33 is extreme, but a nonconverging orbit is already heuristically impossible; no proof follows. |

## 3. W91

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | horizon.py: rational log enclosures, PS − QR = 1, margin | **correct** | Same constants as W86; all assertions pass. |
| 2 | bounds.py: all constants and the four Result rows | **correct (reproduced exactly)** | Every field (forward, backward, right, left, charge, count, narrow, separated, delay, spacing) equals my independent recomputation. |
| 3 | crosscheck.py: both signs at every shift h ≤ K with the two nearest odd counts | **correct** | Sufficient: if the floor is misrounded, the "hi" test goes negative and the assertion fails, so it cannot pass silently. |
| 4 | test_bounds.py | **passes** | 3 tests OK. |
| 5 | Scope sentence: checks constants only, not the integers below B or the W85 cover | **correct** | Honest. |

## 4. N111

Every number and sentence matches W90: 13,822 minima below 2^81 at depth 1,053; 309 below 16B; 6,911 with gaps above 11 billion; 33 at depth 24,726; independent of W88. **Correct.** One small wording point: "within 1,053 steps on each side" should say "the smaller integer reaches one of the first 1,054 states within 1,053 steps" — which is what it means.

## 5. Thresholds and sign test

- **No threshold changes.** W90 proves no exclusion; the strict boundary 217,976,794,617 (W85) is unchanged, and no Lean level (2,159/2,177/2,323/2,727/3,781) is affected. A move such as 3781 → 2331 is not supported by anything here. All counts are **proved conditionally** (verification below 2075·2^60 plus the W86 search), not heuristic.
- **Sign test: passed.** In 3n−1, x_N ≥ x_0 with 3^A < 2^N is impossible (X = x − 1/4 gives factors 1 − 1/(4X) < 1; 0 cases for x ≤ 20,000, n ≤ 300), so every W90 statement is vacuously true there. The replacement-chain lemma itself is sign-blind: it passes my integer test for the mirror with 0 violations, because it only uses |correction| ≤ ε. The sign enters exactly at (i) Σ B/x_i > 4z (factors 1 + 1/(4X) > 1), the only source of a positive count, and (ii) the W85 bound used for distinctness and for u's correction in the spacing step.

## 6. Reproduction

All files are in experiments/reviews/review-W90-W91-N111/; outputs.txt holds every output.

- author/horizon.py, author/bounds.py, author/crosscheck.py, author/test_bounds.py: extracted verbatim from W91 v1 and run unchanged (under 2 s each).
  - bounds.py: depth 83: right 5,671, left 1,403, charge 4,346, count 1,948,071, narrow 43,683, separated 974,036, delay 9,904, spacing 2,060,988. Depth 484: 128,924 / 40,228 / 102,913 / 82,266 / 1,844 / 41,133 / 282,080 / 2,011,198. Depth 1,053: 474,449 / 533,825 / 612,486 / 13,822 / 309 / 6,911 / 3,737,828 / 1,379,026. Depth 24,726: 382,756,637 / 24,144,348 / 246,931,184 / 33 / 0 / 17 / 169,035,162 / 0.
  - crosscheck.py: "both signs passed" at all four depths. test_bounds.py: 3 tests OK.
- w89/w89_check.py: W89's rational check, verbatim, with W91's horizon.py: all assertions pass.
- check_constants.py (independent; Decimal logs at 80 digits, own Farey search, own geometric sums): 4z = 8,599,451,764.44; g = 11,033,906,238.34; log(U/B) = 6.918; W(81,0) = 49.826418; brute-force min |h log 2 − e log 3| = min(d₊, d₋) at every depth; R, L, C, counts, narrow counts and D identical to bounds.py; m = 1 gaps 2,061,068.8 / 2,011,278.7 / 1,379,107.2 / −28,859,285.1; k > 0 gaps ≥ 1.1003·10^10; m = 2..200,000 gaps ≥ 2.298·10^10; 13,822·1,054 = 14,568,388.
- chain_test.py (independent integer test of the chain lemma at K = 20 on starts in [2^38, 2^40), every smaller merging integer found by forward and backward search): Collatz 273,165 moves (21,669 zero-shift, 165,756 positive, 85,740 negative), 300 chains up to 39 moves; mirror 322,048 moves (26,363 zero-shift), 300 chains. 0 violations of the product formula, of Δ > 0 with the e-bounds, of the shift bounds, of w/x ≤ bound(j), of the total-shift bounds and of the agreement deadline, for both signs.
- check_budget.py: 593 Collatz segments (starts ≤ 200,000, n ≤ 400) with x_n ≥ x_0 and 3^a < 2^n, all satisfy Σ 1/(4x_i) > n log 2 − a log 3; 0 such mirror segments; worst real 81-step block sum 35.43 < 49.83; 724 depth-10 minima, all 3 mod 4 and not 2 mod 3.

## 7. Suggestions for the author

1. Rename W90's shift ceilings R, L and the fractions a/b (they clash with W85's R and with A), for example ρ₊, ρ₋ and p′/q′.
2. "This uses the first budget calculation in W87" → "W87's all-state budget Σ B/x_i > 4z".
3. State in N111 that the counts are conditional on C06 and the W86 search, and that the depth-24,726 spacing bound covers only the 17 separated minima.
4. Optional: the deadline 7L + K can use log(x_i/w) per chain instead of 7; this would raise the depth-1,053 gap bound slightly.
5. The upper bound named in "What remains open" is the real target; without it, these conditions sit comfortably inside the heuristic supply of such integers at depth 1,053.
