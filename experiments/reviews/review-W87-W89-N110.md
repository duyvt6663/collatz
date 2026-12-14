# Referee report: what a failure at the next convergent would require (W87, W88, W89; N110)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W87 v2 ("What a failure at step 217,976,794,617 would require"), W88 v1 ("Replay • Counting excursions and bounding backward steps"), W89 v1 ("How close could two visits be at the critical counts?"), map item N110 (revision 916), and the author's request in note #791 on N110. Read for context and dependencies: W85 v4, W86 v1, N109 (revision 916), review-W85-W86-N109.md (whose verdict on W85/W86 I take as the starting point and do not repeat), and review-W13-W16.md for format. Collatz/OpenPath.lean formalises W85's reduction only; nothing in W87–W89 is in Lean. I wrote no map items, docs or notes, and committed nothing.
**Prior art:** not searched. W87–W89 claim no novelty or priority; they derive necessary conditions from the project's own W85 bound.
**Evidence:** the five W88 code blocks and the W89 script, extracted verbatim and run unchanged, plus eight independent checks of my own (section 6). Every Python script ran in under 30 s. The C++ search ran in four separate quarters of 16–22 s each (10 threads); together they cover the whole search.

## 0. Verdict in one paragraph

**I found no error. Every step I was asked to audit holds, and every number reproduces exactly. Nothing here moves a threshold.** In plain words: W85 showed that a number that never reaches 1 must fall below its start whenever its growth factor 3^a/2^n drops below one, for every length below 217,976,794,617 steps. W87–W89 ask what would have to happen *at* that length (with exactly 137,528,045,312 odd steps) for the number to end at or above its start. W87 gives two answers. First, the path would need at least **163,471,926** separate 81-step stretches, each starting below 2^81, in which the largest number is more than four times the smallest. Second, at least **2,598,732** different numbers between B = 2075·2^60 and H = 25250·2^60 would have to feed into the path within 12 steps. W89 adds that any two nearly equal visits must be exactly 114,208,327,604 steps apart. **The audit targets hold.** (a) The "phase wrap" step: W(k,c) is a maximum over wrap points, and its values 49.826418 (k = 81) and 23.787695 (k = 232, c = 0.57) match my brute-force evaluation. The phase-option count E = 251,658,240 is in fact *exact*: an independent count of all 81-step parity words with a fourfold-or-less profile gives the same number. (b) The 12-step bound on a maximising chain: I rebuilt the predecessor table from the text, and it is identical to the code's 9,841 entries. All 4,552 entries above baseline trace to chains with 1 < f/Q ≤ 3^r/2^s and s ≤ 12. s = 12 does occur, so the bound is tight. The chains also pass on 9,117 huge actual integers. (c) Charging repeated uses of one witness w to a single 232-date interval: correct. Determinism plus distinct states force every meeting date of w to equal (fixed date) + depth, so the meeting dates span at most 12 steps. Charged dates then lie within 219 + 12 + 1 = 232. A test on 40 real trajectories (122,824 witnesses) hits the bounds 12 and 232 exactly and never exceeds them. The C++ search reproduces exactly: nodes 20,761,426,571, exact checks 4,519,226,452, max odds 97, unresolved 0. **Status:** all of W87–W89 is conditional on the same inputs as W85 (verification below 2075·2^60 and the W86 search). The witness count also needs the W88 search, which I reproduced but which is not machine-checked. **The most serious caveat is about meaning, not correctness.** The witness count 2,598,732 is an artefact of the diagnostic level H. That level sits only 0.12% above the break-even 25,220.41·2^60, where the count would fall to zero. Read it as "some witnesses are needed", not as an intrinsic size. **Thresholds:** the strict boundary 217,976,794,617 is unchanged. The endpoint 1,411,629,234,715 is arithmetically right, but it is **only conditional**: it needs verification below at least 25,220.41·2^60 (about 2^74.6, twelve times the 2075·2^60 snapshot). It is not proved and replaces nothing. No Lean level (2,159/2,177/2,323/2,727/3,781) is affected. **Sign test:** passed. In the 3n−1 mirror no segment with 3^a < 2^n ends at or above its start (0 cases for x ≤ 20,000, n ≤ 300; algebraically impossible), so every W87–W89 statement is vacuously true there. The +1 enters through the correction factors 1 + 1/(3x) > 1 in both budgets and through C(i,j) ≥ 0 in W89.

## 1. Inputs and status

| Ingredient | Where used | Status |
|---|---|---|
| VerifiedBelow(2075·2^60) (C06 snapshot) | all states and witnesses ≥ B; the W85 cover | **Input**, as in W85 (needs ≥ 2074.68·2^60 there). |
| W85 cover with θ = 0.5488 (W86 search) | distinct states (no shorter cycle); W89's C(i,j) ≤ (θb + 220)/3 | **Computer-certified**, reviewed in review-W85-W86-N109.md. Not in Lean (OpenPath.lean takes the cover as a hypothesis). |
| W88 search at H = 25250·2^60, θ = 0.57: every odd x has (A) a prefix within 220 steps with Σ H/u ≤ 0.57m, or (B) an input at offset ≤ 219 equal to T^d(w), 0 < w < H, d ≤ 12 | W87 witness count; W87 conditional endpoint | **Computer-certified, reproduced exactly** (section 6). Not in Lean. It does **not** assume verification below H. |
| VerifiedBelow(25250·2^60) | only W87 "What would move the boundary?" | **Not available.** Clearly labelled hypothetical by the author. |

## 2. W87

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | The first N inputs are distinct (a repeat gives a shorter cycle with 3^b < 2^h, which W85 forbids) | **correct** | Over a cycle, 2^h = 3^b ∏(1 + 1/(3x)) > 3^b, and h < N is inside W85's range. The pair (0, N) is not a repeat among the first N inputs. |
| 2 | Budgets 3BD < Σ_odd B/x_i and 4BD < Σ B/X_i < Σ B/x_i, with X = x + 1/4 | **correct** | 2X_{i+1} = 3^{x_i mod 2}(X_i + 1/4) checked for both parities. The product of the ratios plus log(1+s) < s gives both. This is where the + sign enters. |
| 3 | d_k x_j ≤ Y_j ≤ x_j; U/x_j ≤ 1/(d_k R(v/2^j)); W(k,c) bounds Σ (U/x_j − c)^+ over any subset of dates with x_j ≥ U | **correct** | Bernoulli gives (1 + 1/(3B))^{−k} ≥ 1 − k/(3B). The value of v·3^{a_j}/2^j in [1,3) is the least element ≥ 1 of its 3-power class, hence ≤ Y_j/(d_k U). |
| 4 | **Phase wraps:** the maximum over v ∈ [1,3) is attained at v = 1 or a wrap point 3/q_i; inverse phase q_i/q_j or q_i/(3q_j) | **correct** | Each summand decreases in v between its own wraps and jumps up to its maximum at the wrap (R(3) = 1, so the maximum is attained). check_constants.py recomputes every phase directly from the rational v/2^j: W(81,0) = 49.8264180 (< 49.8265) and W(232,0.57) = 23.7876946 (< 23.7877). A dense float scan of 20,000 v-values never exceeds these. |
| 5 | **Phase-option count:** E = Σ_t 2^{#{j≠t : 3R(2^{t−j}) ≤ 4/d}} = 251,658,240 bounds the starts below 2^81 whose window has ratio ≤ 4 | **correct, and exact** | Independent memoised count of all length-81 parity words whose Y-profile has max/min ≤ 4/d: **251,658,240**, equal to E. For k = 8, 12, 16, 20 a full enumeration of all 2^k words also equals E. So the vector argument has no overcount. One start below 2^81 per word, and distinct states turn it into a bound on dates. |
| 6 | Scan inequality 4BD < sW(81,0) + b(N − 81s) + E + 81 ⇒ s ≥ 163,471,926 | **correct** | Selected windows cost ≤ W; high skipped inputs ≤ b = B/2^81; exceptions ≤ 1 each and ≤ E in number; tail ≤ 81. Exact value: s > 163,471,925.133, so s ≥ 163,471,926 (Decimal, 70 digits). |
| 7 | Every counted window has two successive odd inputs among its first 60 | **correct** | 2^81·3^30/(2^60 d_60) < B is checked exactly. |
| 8 | Greedy witness charging; meeting dates ≤ N − 13 | **correct** | With ≥ 232 odd inputs left from i, the 232nd of them is at a date ≥ i + 231 and ≤ N − 1, so i + 219 ≤ N − 13. |
| 9 | **One witness, one interval:** all dates charged to w lie in ≤ 232 dates | **correct** | Depths d ≤ d′ at meeting dates e, e′: T^{d′}(w) = T^{d′−d}(x_e) = x_{e+d′−d}, and e + d′ − d ≤ N − 1. Distinctness gives e′ = e + d′ − d, so e − d is constant and the meeting dates span ≤ 12. Charged inputs lie in [e − 219, e], so 219 + 12 + 1 = 232. Near date 0 the interval is shorter, which the "shorter intervals" remark covers. **Test** (check_witness_interval.py): 122,824 witnesses on 40 real trajectories, 0 violations; maximum span 12 and maximum interval 232, both attained. |
| 10 | At most one charge to w has x_i < H; per-witness excess C = 1 − ρ + (B/H)W(232, θ) < 2.908 | **correct** | A charge with x_i < H has w = x_i (distinct dates). For the rest, (B/x − ρ) = (B/H)(H/x − θ) ≤ (B/H)·(positive part), summed by W(232, θ) with U = H. C = 2.9079888. |
| 11 | 3BD < ρa + 232 + CM ⇒ M ≥ 2,598,732 distinct witnesses in [B, H) | **correct; see caveat** | M > 2,598,731.74. **Caveat:** 3BD − ρa = 7,557,314.7 is a 0.12% difference between 3BD/a = 0.0468965 and ρ = 0.0468416. M vanishes at H ≈ 25,220.41·2^60 and grows with H, so the number reflects the choice of H. The author says "diagnostic only", which is right; N110 should say so too. |
| 12 | Under VerifiedBelow(H): margin 3HD − 0.57a − 220 > 91,962,283; Nq − ap = 1; strict descent below N + p = 1,411,629,234,715 | **correct, conditional only** | Margin 91,962,284.26; (p, q) is a convergent of log₂3; 3H log 2/a = 4.4·10^11 > 220. The needed level is ≥ 25,220.41·2^60, far beyond any verification. It is **not proved**. |
| 13 | "None of the necessary conditions yet contradicts the available space" | **correct** | 163 M windows are about 6% of the 2.69·10^9 disjoint 81-step slots. 2.6 M witnesses are a negligible fraction of [B, H). |

## 3. W88

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | The tested proposition ((A) or (B) for every odd x) is exactly what W87 needs | **correct** | Offsets 0..219 match W87; the root interval [H, H/0.57) is justified by d = 0 witnesses below H and the one-term test above. |
| 2 | **12 steps suffice:** a traced maximising chain with f > Q has r ≤ 8 moves and s steps, 1 < f/Q ≤ 3^r/2^s, so 2^s < 3^8 < 2^13 and s ≤ 12; the predecessor is < 2^s u/3^r and must be ≥ H if (B) fails | **correct** | Each move y = (2^t u − 1)/3 is a positive odd integer with T^t(y) = u, and floors only lower f. check_chains.py: my table from the text equals prepare() on all 9,841 entries. All 4,552 entries with f > Q satisfy the bound with s ≤ 12; the s-histogram reaches 12 (38 entries), so 12 cannot be lowered. max f/Q = (3/2)^8 exactly. On actual integers, 9,117 chains (every residue mod 3^8 with f > Q, 3 huge u each) are all exact with u ≥ y·f/Q. |
| 3 | Invariant x = r + 2^j t, state v + 3^k t; u_j = (x + S_j/3)/p_j; saturation p_j ≥ 3 ⇒ x ≥ 3H − 76 | **correct** | Same as W86 (reviewed), with 76 in place of 72. |
| 4 | lo raised to C(⌊pf/Q⌋ − 1) | **correct** | x/G ≥ C·p·f/Q − S_j/(3G), with S_j/(3G) < 1. |
| 5 | Upper limit x/G < CZ/(0.57m), rounded outwards | **correct** | Σ H/u ≤ (H/x)(Z/Q) and H = CQG. |
| 6 | Singleton at depth ≥ 43 and exact finish with outward rounding and saturation | **correct** | check_singletons.py: 997 sampled finishes re-run with exact rationals. All are odd and in [H, H/0.57 + G). 430 resolve by (A) (max m = 57) and 567 by a state below H. The exact resolution is never earlier than the code's. |
| 7 | Sum ≤ 516Q, the 64/128-bit bounds, the factor ≤ Q(3/2)^8 | **correct** | audit.py passes. Direct finish contributions are < 1.76Q + 1 < 2Q. |
| 8 | 20-bit truncation: 690 unresolved with 1 and 4 workers, equal to the rational model | **correct** | Reproduced. The W85 referee's independent tree model, re-targeted to H and 0.57, gives 690 / 2,390 / 8,727 at depths 20 / 24 / 28, equal to scale.cpp truncated there. |
| 9 | Full run: nodes 20,761,426,571, exact 4,519,226,452, max odds 97, unresolved 0, exit 0 | **correct (reproduced exactly)** | Four quarters sum to exactly these numbers (section 6). This is the author's code on my machine. The independent parts are rows 2, 6 and 8. |
| 10 | horizon.py and frontier.py | **correct** | All assertions pass and the numbers agree with my 70-digit recomputation. Naming nit (also raised in the W85 review): L, M are lower and l, m upper log bounds, and the code calls H "B". |

**Observation (not a defect).** With the predecessor table switched off (factor ≡ Q, so only d = 0 witnesses), a 1/203 sample of the search still closes with 0 unresolved, at about 84 times the nodes. If the full search also closes this way, every witness could be taken on the path itself. W87's second condition would then read "at least M distinct dates with B ≤ x_i < H", with a 220-date interval and a slightly larger M. I did not run the full search this way.

## 4. W89

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | Separation B|log(v/u)| ≤ |v − u|; 0 ≤ D ≤ x_n − x_0; C(i,j) ≤ (θb + 220)/3 | **correct** | All states ≥ B; W85's greedy segmentation on [i, j). |
| 2 | (h,b) = k(R,S) + t(n,a) with k = nb − ah ≠ 0; k > 0 ⇒ t ≤ 0 ⇒ expansion ≥ kg | **correct** | nS − aR = 1 gives gcd(n,a) = 1 and the decomposition. t ≥ 1 would force h > n. |
| 3 | k = −m: t = ⌊mR/n⌋ + 1 ≤ u + v; contraction ≥ u[2g + z − θ(Q−S)/3] + v[g + z − θQ/3] − 220/3; brackets > 23·10^9 and > 2·10^6 | **correct** | The coefficient z − θa/3 < 0 (2.15·10^9 vs 2.52·10^10). Brackets 23,012,726,722 and 2,062,954. check_w89.py enumerates m ≤ 200,000: 0 violations, and the minimum bound for m ≥ 2 is 2.30·10^10 > g. |
| 4 | Only m = 1 can give separation < g; then (h,b) = (P,Q); contraction ≥ g − D; close pairs form a matching | **correct** | m = 1 gives t = 1 and (h,b) = (P,Q). 2P > n. C on the complement is ≥ 0, and this is where the endpoint condition enters. |
| 5 | g ∈ (11,033,906,236; 11,033,906,240) | **correct** | g = 11,033,906,238.335. |
| 6 | r = 10^7: D > 11,023,906,236; whole-path mean > 0.28736; every billion odd inputs in the lag has mean > 0.52498, so some state < 1.905B; diameter < 186,029,000 odd decisions if D ≤ 1.105·10^10 | **correct** | 0.2873691; 0.5249884 (state < 1.90480B); 186,028,869.0. The two-lag bound uses C(A) + C(B) ≤ C(0,n) + C(A ∩ B), and the lags must overlap since 2P > n. |
| 7 | Scope: these restrict a close-pair scenario but do not force one | **correct** | — |

## 5. Thresholds and the sign test

- **Strict boundary 217,976,794,617:** unchanged, with the status given in the W85 review (conditional on the 2075 snapshot and the W86 search).
- **163,471,926; 251,658,240; 49.8265; 2,598,732; 2.908; 91,962,283; 1,411,629,234,715; W89's g, 0.28736, 0.52498, 1.905, 186,029,000:** all arithmetically correct. 163,471,926 needs W85's inputs. 2,598,732 also needs the W88 search, and its size depends on the chosen H.
- **1,411,629,234,715 is conditional.** It needs VerifiedBelow(≥ 25,220.41·2^60). It does not replace 217,976,794,617. No Lean threshold (e.g. 3,781 → 2,331) is touched: W87–W89 concern open paths at one (n, a) pair and are not formalised.
- **Sign-blindness:** the argument does not hold verbatim for 3n−1. The sign enters at (i) T(x)/x = (3/2)(1 + 1/(3x)), which yields both budgets (3BD < Σ B/x needs the factors > 1), (ii) W89's C(i,j) ≥ 0 and its complement step, and (iii) the W85 cover and the verification input (which fails for 3n−1 at 5 and 17). In the mirror, T′^n(x) = (3^a/2^n)x − c with c ≥ 0, so the hypothesis "3^a < 2^n and the endpoint is at least the start" never holds. I found 0 cases for x ≤ 20,000, n ≤ 300, and the mirror cycles (1, 5, 17) have 3^a > 2^n. All conclusions are vacuous there, so the mirror cannot refute them. The sign-free pieces (E, W(k,c), the 60-step lemma, the 12-step chain bound) are used only through the budgets.

## 6. Reproduction

All files are in experiments/reviews/review-W87-W89-N110/; outputs.txt holds every output.

- **author/** (verbatim from W88 v1 and W89 v1; horizon.py is byte-identical to W86's):
  - horizon.py: normalized ceiling 0.5488858879, excess after tail 6,188,641.64, …
  - frontier.py: exceptions, disjoint windows 251,658,240 163,471,926; distinct witnesses 2,598,732; conditional strict upper endpoint 1,411,629,234,715.
  - small_test.py: workers 1 and 4, nodes 3,350, unresolved 690 = rational model 690.
  - audit.py: all factors and both child maps passed; global size bounds passed.
  - w89_check.py: all assertions pass.
- **scale_sampled.cpp** (scale.cpp plus a job filter id % STRIDE == OFFSET, a 14-thread cap and a job count in the output; search logic unchanged), 10 threads:
  - quarters 0–3: nodes 4,758,589,839 + 5,117,760,238 + 6,023,851,930 + 4,861,239,303 − 3 × 4,913 (root tree, counted in every run) = **20,761,426,571**;
  - exact 1,033,789,512 + 1,111,064,837 + 1,318,013,720 + 1,056,358,383 = **4,519,226,452**;
  - max odds 97, unresolved 0, exit 0 in every quarter (16–22 s each). This is identical to the W88 reference. I did not run the verbatim ./scale 3 (about 3–4 min at 3 threads).
- **check_constants.py:** Decimal logs at 70 digits; my own phase normalisation; W by brute force at every wrap point plus a float scan. Gives W(81,0) = 49.8264180, W(232,0.57) = 23.7876946, C = 2.9079888, s > 163,471,925.13, M > 2,598,731.74, margin 91,962,284.26, (p,q) a convergent, Nq − ap = 1, break-even level 25,220.4133·2^60.
- **check_exceptional.py:** exact count of parity words with Y max/min ≤ 4/d equals E for k = 8, 12, 16, 20 (also by full enumeration), 40, 60 and 81 (251,658,240).
- **dump_tables.cpp + check_chains.py:** the table is identical to prepare() (0 of 9,841 mismatches); 4,552 traced chains, 0 violations, max s = 12; 9,117 integer chains exact.
- **check_tree.py** (the W85 referee's independent model, re-targeted to H and 0.57) vs **scale_H20/24/28.cpp** (only H, SPLIT and abort → count changed): 690 / 2,390 / 8,727 on both sides.
- **scale_dump.cpp + check_singletons.py + singletons.txt:** 997 sampled finishes; 430 by (A), 567 by a state below H; 0 discrepancies.
- **mut_nopred.cpp:** table off, filter id % 203 == 5. Nodes 7,159,162,800, exact 1,887,917,841, max odds 93, unresolved 0 (56 s). The baseline on the same filter visits 84,761,092 nodes. mut_theta050.cpp (θ = 0.50) did not finish in 150 s and I stopped it; I draw no conclusion from it.
- **check_w89.py:** all W89 constants at 70 digits; lattice enumeration for m ≤ 200,000 and k ≤ 2,000, 0 violations.
- **check_witness_interval.py:** the witness interval on real trajectories (0 violations; span 12 and interval 232 attained), plus the mirror check.

## 7. Suggestions for the author

1. N110 and W87: say that the witness count depends on the diagnostic level H. It is zero at the break-even 25,220.41·2^60 and grows with H, so 2,598,732 is not an intrinsic size.
2. W87 "What would move the boundary?": state the needed level (≥ 25,220.41·2^60, about 2^74.6) next to 1,411,629,234,715, so nobody reads it as a new boundary.
3. W87: note that E is exact (no overcount), which shows the fourfold-window count cannot be tightened at the counting step.
4. Optional: run W88 with the predecessor table off. If it closes, the witnesses lie on the path itself, the statement simplifies, and the 12-step machinery becomes unnecessary.
5. W88/horizon.py naming (H called B; L, M lower and l, m upper bounds), as in the W85 review.

## 8. Plain-language summary

1. If a number that never reaches 1 managed to end where it started (or higher) after exactly 217,976,794,617 steps, its path would need over 163 million separate short stretches in which it swings by more than a factor of four. It would also need about 2.6 million different smaller numbers to flow into it. Both counts are computed correctly.
2. The three steps the author asked about (the phase-wrap maximum, the 12-step backward chains, and charging each feeding number to one short stretch) are all correct. I checked each one independently, and the computer search reproduces exactly.
3. These are only things a failure would need. None of them is shown to be impossible, so the proven boundary stays at 217,976,794,617.
4. The larger number 1,411,629,234,715 would need a computer check about twelve times beyond what exists, so it is a "what if", not a result.
5. The 3n−1 mirror cannot contradict any of this, because there the scenario cannot happen at all. The +1 enters through the small correction factors the argument adds up.
