# Referee report: one interruption in a low run, and shared charges over overlapping windows (W23, W24, W27; N65, N66)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W23 v2, W24 v2, W27 v1, map items N65 and N66 (revision 852), and the author's request in note #679 on N66. Dependencies read in full: W19 v2 and N61 (the counting argument W23 builds on), W21 v2 section 4, W22 v2 and N64 (the uninterrupted-run bound that N65 uses), W17 v1 (the Lean-checked levels 3781, 28955 and 44247). I wrote no map items, documents or notes.
**Evidence:** every script in W24 and W27 extracted verbatim and run unchanged, W19's main script and W22's run tests run unchanged as dependency checks, plus three independent checks of my own (section 6). Each run takes under 2 minutes and under 2 GB.

## 0. Verdict in one paragraph

I found **no invalid step** in W23, W24 or W27, and every number reproduces exactly, both with the author's code and with my own. **N66 (W23 section 2):** if every positive integer below 2325·2^60 reaches 1, then every positive Collatz cycle other than 1→2→1 takes at least 217,976,794,617 shortcut steps (no Hercher search needed). Below 27402·2^60 it takes at least 1,411,629,234,715. The three things the author asked about all hold: the per-destination budgets, padding the n missing windows with the full cost T, and measuring heights from a fixed level D = C·2^60. **W27** tightens these to **2323** and **27387**, and its proof is also correct. Its end-correction is looser than needed, which is safe. **N65 (W23 section 1)** is correct for both ranges: 801 and 936 progressions, 2,592,044 and 2,710,620 starts, all falling below 2075·2^60 within 197 and 246 odd steps. Its zero-high and end-high cases depend on N64, which I reproduced but did not re-derive. The 2325 and 27402 levels do not use N65. These are **proved but conditional** levels. They are computer-assisted proofs in exact rational arithmetic, not Lean-checked, and they reuse W19 sections 1–4. I re-derived every part of W19 that they use, but W19 is still under separate review. So the project may record "3781 → 2323" (Hercher-free row) and "28955 → 27387" as refereed paper-plus-computer results. Neither replaces the Lean-checked F-theorems until formalized. **None of this changes any current record**: verification stands at 2075·2^60 (C06), 248 units below the new level, and Hercher's search already gives the first period with 1536 units. **Mirror test:** the counting is sign-blind, as it should be. The sign enters in exactly two places, the verification hypothesis (false for 3n−1, whose cycles pass through 1, 5 and 17) and the choice of the upper neighbouring fraction p/q (from L ln 2 > K ln 3). So the argument cannot prove anything false about the mirror.

## 1. What the claimed numbers mean, and whether they stand

| Number | Where | Meaning | Verdict |
|---|---|---|---|
| **2325** (row A) | W23, N66 | Verification below 2325·2^60 ⇒ shortcut period ≥ 217,976,794,617, without Hercher | **Proved (computer-assisted, not Lean), conditional on the verification level and on W19 §§1–4.** Bound 2324.223808 < 2325. The smallest integer it proves is exactly 2325 |
| **27402** (row B) | W23, N66 | Verification below 27402·2^60 ⇒ period ≥ 1,411,629,234,715 | **Proved, same status.** Bound 27401.529679 < 27402 |
| **2323 / 27387** | W27 | The same two statements after the pair-credit tilt | **Proved, same status.** Bounds 2322.129033 and 27386.544281 |
| 2325.662834 / 27415.070566 | W23 "revised counting, separate charges" | Fixed reference level and per-cell fill, without sharing | **Correct** (reproduced independently) |
| 2324.223737 / 27401.529350 | W23, after the optional deletion | Not needed for any integer level | **Correct.** The improvements are 0.0000711 and 0.000329 units |
| J sums 161,149,695,658,246; 316,182,846,936,499 (shared) and 161,149,724,097,266; 316,182,870,003,347 (trimmed) | W23 | Fill totals | **Correct.** Shared values reproduced by my own DP; trimmed values by the author's two counters |
| J′ 161,987,869,099,237 and 317,232,159,410,064; J′−nd 161,987,869,092,677 and 317,232,159,405,840 | W27 | Tilted fills | **Correct** (my own DP with pair classes) |
| 801 / 2,592,044 / 197 and 936 / 2,710,620 / 246 | W23 §1, N65 | Interrupted-run progressions, starts, worst descent | **Correct** (author's two enumerators, plus my numpy brute force at smaller scale and a separate 128-bit C descent) |
| "3781 → 2331" | W19 / N61 | The earlier step this work refines | Under separate review. W23 does not need W19's numbers, only its sections 1–4 |

**May the project replace thresholds?** For the record of *sufficient verification levels*, yes, labelled "refereed, computer-assisted, not formalized": row A 3781 (Lean) → **2323** (W27), and row B 28955 (Lean, with N13) → **27387** (W27). For the Lean-checked F1–F6 list, no, not until formalized. None of this extends C06 or the current period record.

## 2. W23 section 1 / N65: one internal interruption

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | The exact existence condition for a reference level D: max(B, 1+⌊max L/2⌋) ≤ min(A, min L, ⌊x_j/2⌋) | **correct** | Lows in [D,2D) and high ≥ 2D, written over integers. Pairwise "ratio < 2" among the lows is equivalent to max L < 2 min L. For odd values, "low + 1 < high" is equivalent to ⌊max L/2⌋+1 ≤ ⌊x_j/2⌋. |
| 2 | Exponent branches: low→low ∈ {1,2}, low→high = 1 (high < 3D), high→low ∈ {2,3} | **correct** | Follows from 3x+1 ∈ [3D+1, 6D) and from 3x_j+1 ∈ [6D, 9D). |
| 3 | The forward and centred enumerators agree, progression by progression | **correct** | Reproduced. My brute force over **every** odd start in [B, 2C), at ten scales up to B = 2^20 and n = 20, for both signs, matches both enumerators exactly: 11,058 / 1,980 / 1,193 / 315 hits (plus) and 11,056 / 1,982 / 1,187 / 312 (minus). This tests far more cases than the author's test at B ≤ 3781. |
| 4 | 801 progressions, 2,592,044 starts, descent ≤ 197 (A = 3781V, k = 38); 936, 2,710,620, ≤ 246 (A = 44247V, k = 41) | **correct** | Reproduced. My C program re-descends all 5,302,664 endpoints in 128-bit arithmetic with an overflow guard: same worst cases, peak value < 2^95. |
| 5 | Zero highs, or one high at an end ⇒ k−1 consecutive lows, excluded by W21/N64 (35 lows for A ≤ 3781V, 38 for A ≤ 44247V) | **correct, conditional on N64** | 37 ≥ 35 and 40 ≥ 38. N64 is itself awaiting review. I ran W22's tests unchanged (3 tests, 58 s: 3,084,003 / 218 and 2,976,093 / 213 reproduce) but did not re-derive it. **N65 should cite N64 as a stated dependency.** |
| 6 | Hence every 38 (resp. 41) consecutive odd inputs of a cycle with M in [2075V, 3781V] (resp. ≤ 44247V) contain ≥ 2 values ≥ 2M; same with a fixed D | **correct, conditional on N64** | Every cycle element is at least M ≥ B, so an endpoint that falls below B cannot be on the cycle. |
| 7 | "Weak frequency bound; below the 24% of W19" | **correct** | Two highs per 38 inputs is about 5%. |

## 3. W23 section 2 and W24 / N66: shared charges over overlapping windows

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | Period < a+p and M ≥ D = CV ⇒ L/K = p/q ⇒ C < R·mean(D/x_i) | **correct** | Uses W19 §2: K < b+q; L/K > p/q is excluded by the bracket at C; L/K < log₂3 is excluded by the **positive** sign. Σ ln(1+1/(3x_i)) = tδ and ln(1+v) < v give δ/q < mean(1/(3x_i)). Brackets rechecked at 2325, 27402, 2323 and 27387 with my own series for ln 2 and ln(3/2). |
| 2 | **Fixed reference level** (requested): heights relative to D, cap A′ = 2331/27470 used only in the interval width | **correct** | Every x_i ≥ M ≥ D, so h_i ≥ 0. The log error uses x ≥ 2075V, which D satisfies. The width is D·2^h(2^{w/q} − 2^{z/q−2E}) ≤ A′V·2^h[…] because D ≤ A′V. No upper bound on M enters, so W19's two-pass iteration is no longer needed. This is a genuine simplification. |
| 3 | mean(D/x_i) ≤ (1/(2 ln 2) + 1/q − U)/(1−2η) | **correct** | D/x_i ≤ (2^{−r_i} − u_i)e^{2η}. The r_i over a group of q consecutive inputs form one translated grid, since gcd(p,q) = 1. The left Riemann sum of 2^{−r} exceeds the integral by < 1/q. |
| 4 | Cost P(x) ≤ 2^{−x} | **correct** | The degree-9 Taylor polynomial of e^{−t} (odd degree) underestimates e^{−t}, and 0.69315 > ln 2. P is decreasing on [0,1], which the unshared case needs (see row 6). |
| 5 | **Per-destination budgets** (requested): Σ_{j=1..n} c_{cell(k−j),j}(h_k) ≤ ⌊nS·P(v/q)(1−2^{−h_k})⌋ ≤ nS·u_k | **correct** | The height h_k belongs to the destination, not to the window, so all n charges use the same H. The phase is q r_k = q r_{k−j} − z + l with no wrap-around, because the source cells are cut at −jp mod q. Each refined destination piece (cuts at jp mod q, \|j\| ≤ n) lies inside one source cell for every j. My own audit (by bisection, separate from the author's) checks 4,482 and 5,073 (piece, height) budgets for every height up to len(φ)+n. All hold, with minimum slack 0, so the allocation is tight. Shared fees are ≥ unshared fees and equal them outside heights 1–8. |
| 6 | Heights beyond the enumeration keep their original charges | **correct** (requested) | Unshared fees meet the budget for every H: the n source cells' right ends R_j are ≥ v, and P is decreasing, so Σ⌊S P(R_j/q)(…)⌋ ≤ ⌊nS P(v/q)(…)⌋. |
| 7 | **Padding for missing windows** (requested): cost T for the n incomplete windows; J − nT ≤ Σ_actual min(c,T) ≤ nSqU + nT | **correct** | Each cell has exactly w−z grid positions. Actual starts are distinct cycle elements, prime to 3, so no more positions can have cost c than hist[c] allows. Missing positions count T on both sides. Charges are nonnegative, so the budget sum over existing windows only is still ≤ nS·u_k. The φ terms telescope to ≤ nT. |
| 8 | Windows starting at φ(h) = T cost ≥ T | **correct** | Telescoping to the first zero, or nS/4 ≥ 2T (equality for n = 41: 41·128 = 5248 = 2·2624). |
| 9 | Width bound W with 2^x ≤ 1 + dx + (1−d)x² on [0,1] | **correct** | The series argument in W23 is right. Independently: g = RHS − 2^x has g(0) = g(1) = 0 and g′(0) = d − ln 2 > 0, and g is convex and then concave, so g ≥ 0. |
| 10 | Capacity m − ⌊m/3⌋, with m = 1 + ⌊W/2^{f_n−H+1}⌋ | **correct** | The 2^{h_0} cancels as in W19. My capacity, computed with Fraction, gives identical totals. |
| 11 | Optional deletion | **correct, conditional on N65 and N64; not load-bearing** | A zero height gives x < 2D. A positive height need not give x ≥ 2D, so a stretch has ≤ 1 true high, which N65 excludes. Effect: 0.00007 and 0.0003 units. |
| 12 | 2325 and 27402 "without N65" | **correct** | Verified from the untrimmed J. |
| 13 | N66 title, "sharing … lowers the levels to 2325 and 27402" | **correct with fix (wording)** | Most of the drop from W19 comes from the fixed level and the per-cell fill (2331 → 2326, 27470 → 27416). Sharing adds one unit in row A and 14 in row B. |
| 14 | W24 code | **correct; cosmetic** | ROWS still carries W19's T = 595/609, which overlap.py never uses (it uses MAX = 2624). Delete those fields or label them. |

## 4. W27: pair credits

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | c′_i = c_i + v(b_i) − v(b_{i+n−1}) with any fixed credits; windows with c ≥ T have c′ ≥ T − d | **correct** | The pair labels belong to the group's height sequence, so they are shared by all windows. |
| 2 | Over actual windows the correction telescopes to ≤ (n−1)d | **correct** | Σ_{i<q−n}[v(b_i) − v(b_{i+n−1})] = Σ_{i≤n−2} v(b_i) − Σ_{q−n≤i≤q−2} v(b_i), with n−1 terms on each side. |
| 3 | U ≥ (J′ − 2nT − nd)/(nSq) | **correct (weaker than needed)** | Padding at T − d gives J′ ≤ nSqU + 2nT − d, so U ≥ (J′ + d − 2nT)/(nSq). The written form discards (n+1)d. That is harmless: the bounds agree to 6 decimals. |
| 4 | Credits (0,−64,96,−16) and (−16,−32,64,0); J′; bounds 2322.130 and 27386.545; levels 2323 and 27387 | **correct** | Reproduced by pair_flow.py and by my own pair-class DP. At zero credit the fill equals W23's J. |
| 5 | "certificate of an incompatibility in the relaxation; no assertion that any orbit exists" | **correct** | — |

## 5. Mirror (3n−1) test

- **N65:** the enumeration and the descent hold for the minus sign too. The author's tests and my brute force cover both signs. For the minus sign at the real parameters there are 2,592,073 and 2,710,610 starts, and all of them fall below 2075·2^60 within 172 and 192 steps. This is consistent with the mirror: its cycles have minima 1, 5 and 17, far below B, so N65's mirror analogue is true and says nothing. N65 is a finite computation. The sign enters only through which integers it lists.
- **N66 / W27:** the grid, budget, capacity and fill parts are sign-blind (W19 §1 says so, and its tests run both signs). The sign enters in two places. (a) **The hypothesis.** "Every n < CV reaches 1" gives M ≥ CV, and this is false for 3n−1 because of 5 and 17. (b) **The ratio selection.** L ln 2 > K ln 3 rules out L/K < log₂3 and gives the positive δ in C < R·mean. For 3n−1 the inequality reverses, and one would have to use a/b with a different R. So the argument proves nothing false for the mirror.

No novelty is claimed, only refinements of the project's own W19 bound with no new period record, so I did no prior-art search. The period values a+p are the standard ones (Eliahou-type brackets, W17).

## 6. Reproduction

All files are in experiments/reviews/review-W23-W24-W27-N65-N66/. The author's scripts were run with Python 3.15.2 and asserts on. My numpy scripts used /usr/bin/python3 3.9.6 with numpy 2.0.2. The C checker was compiled with Apple clang 21.

| Script (verbatim unless marked *mine*) | Output (file) | Result |
|---|---|---|
| w24/overlap.py | out_overlap.txt (89 s) | 41 False [160573904254362, 160573932664904] → 2325.66283, 2325.66276; 41 True [161149695658246, 161149724097266] → 2324.223808, 2324.223737; 44 False [315234682497125, 315234705545090] → 27415.070565, 27415.070236; 44 True [316182846936499, 316182870003347] → 27401.529679, 27401.529349 |
| w24 unittest test_overlap | out_test_overlap.txt (113 s) | 4 tests OK: forward = reverse histograms in every cell, budgets audited, cutoffs |
| w24 unittest test_interruption | out_test_interruption.txt (52 s) | 2 tests OK |
| w24/interrupted.py | out_interrupted.txt (27 s) | (2592044, 197, 801, …) and (2710620, 246, 936, …) |
| w27/pair_flow.py; unittest test_pair_flow | out_pair_flow.txt, out_test_pair_flow.txt (57 s, 68 s) | 41 161987869092677 → 2322.129033 → 2323; 44 317232159405840 → 27386.544281 → 27387; 2 tests OK |
| w19/cycle_flow.py (dependency) | out_cycle_flow.txt (20 s) | W19's six deficits and 2330.0145, 27469.1725 reproduce |
| w22 unittest test_octave (N64 dependency) | out_w22_test_octave.txt (58 s) | 3 tests OK (3,084,003/218; 2,976,093/213) |
| *mine* check_overlap_independent.py | out_indep_overlap.txt (33 s, 110 MB) | My own numpy DP over (height, cost), bisection budget audit, capacity, fill and log brackets. Same J (separate and shared, both rows), same bounds; smallest proved levels 2325 and 27402. Pair-class DP gives W27's J′; 2323 and 27387 hold |
| *mine* check_interruption_independent.py | out_indep_interruption_brute.txt (41 s, 1.8 GB) | Exhaustive brute force over all odd starts at 10 scales × 2 signs equals both enumerators |
| *mine* descent_check.c (with endpoints_plus.txt, endpoints_minus.txt) | out_descent_check.txt (< 5 s) | Plus: 2,592,044 ≤ 197 steps; 2,710,620 ≤ 246; peak < 2^95. Minus: 2,592,073 ≤ 172; 2,710,610 ≤ 192 |

## 7. Corrections for the author

1. **N65:** list N64 as a dependency, since the zero-high and end-high cases rest on it and N64 is unreviewed.
2. **N66 title or text:** say that most of the gain comes from the fixed reference level and the per-cell fill, and that sharing adds 1 unit (row A) and 14 units (row B).
3. **W27:** the end correction can be J′ + d instead of J′ − nd (the n padded positions already cost T − d). It is optional: no integer changes.
4. **W24:** remove or label the unused T = 595/609 fields in ROWS.
5. **Labelling everywhere:** call 2325/27402 (W23) and 2323/27387 (W27) "sufficient verification levels, refereed, computer-assisted, not formalized, using W19 §§1–4". C06 still stands at 2075.

## 8. Plain-language summary

1. A loop of odd numbers above about 2.4·10^21 would need many small members. Counting how many short stretches can be cheap shows the loop must be extremely long.
2. W23 shares each number's "budget" across all the overlapping stretches that contain it. W27 adds a bookkeeping credit that cancels around the loop. Both arguments are sound, and I reproduced every number with my own code.
3. The result: if computers check every number below 2323·2^60 (now 2075·2^60), no loop shorter than about 218 billion steps exists. The matching level for 1.4 trillion steps is 27387·2^60.
4. These are proofs on paper with a computer count, not Lean proofs. They lean on W19's setup, which I re-checked for the parts used.
5. The same argument run on the 3n−1 twin cannot give a wrong answer, because there the starting assumption (every small number reaches 1) is already false.
