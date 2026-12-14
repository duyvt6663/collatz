# Referee report: W19 and N61, counting all starting heights (candidate thresholds 2,331 and 27,470)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W19 v2 ("How often can a Collatz path stay low? Two smaller verification thresholds"), map item N61 (revision 852) and the author's request in note #673. For context I read N13 (revision 852), W17 v1, W18 v2 and W11, and the earlier reports `review-N13-cycle-lemma.md`, `review-W11-N48.md` and `review-W13-W16.md`. I wrote no map items, documents or notes.
**Evidence:** `experiments/reviews/review-W19-N61/`. `W19-v2.md` is the document as fetched. `author/` holds the three W19 files, extracted verbatim and run unchanged, with output in `author_run.txt`. `referee/` holds my own code, written from the W19 text, with output in `referee/outputs.txt`. Every script runs in under 20 s and under 25 MB.

## 0. Verdict in one paragraph

I found **no invalid implication**. All six totals the author reports reproduce exactly, from my own counting program written in C with a different pruning rule. The steps the author asked about all hold: the starting height does cancel between the width of the start interval and the spacing of valid starts, the saturation argument is right, the two end terms are bounded correctly, and both ratio brackets pass at the final cutoffs. The two proved statements are implications. **Every Collatz cycle with fewer than 217,976,794,617 steps has its smallest member below 2,331·2^60, and every cycle with fewer than 1,411,629,234,715 steps has its smallest member below 27,470·2^60.** So if a computer check ever reaches 2,331·2^60, the first period bound follows without Hercher's search, and a check to 27,470·2^60 would give the second. These are valid replacements for 3,781 (W17, theorem F6) and 28,955 (N13), with the same standing as N13: a paper proof plus an exact computer count, now reproduced by an independent program, but not yet checked by Lean. **Neither number changes what is known today.** The project's verified range (C06) stops at 2,075·2^60, below both, so no new period bound follows, and Hercher's published 1,536 still gives the first bound. The margins are thin. Row B closes at 27,469.17, and its count could grow by only 0.25% before the claim fails. On the twin test: the counting is exactly the same for 3n−1. The sign enters only where the cycle equation selects which side of log₂3 the ratio L/K lies on, and the 3n−1 cycles (1, 5, 17) are far too small to test the result. What it does use is that cycle members are **integers at the size of the minimum**. A cycle of rationals with the same structure breaks the conclusion (section 4), so this step carries the argument. As with N13, telling 1 apart from other cycle minima still rests entirely on the computer check.

## 1. Prior art, conditional inputs, unsupported steps

| Item | Status |
|---|---|
| Cycle equation, convergent bracket, M < K/(3D) | **Prior art** (Böhm–Sontacchi 1978, Eliahou 1993). |
| Phase grid and the 1/(2 ln 2) average (§3) | Project work, already in N13 §2. It is right. Alone, with U = 0, it gives **2,726.97** for row A, below Hercher's analytic 2,836 (Remark 28). See row A7. |
| Word fixes start mod 2^(s+1) | **Prior art** (Terras 1976, Everett 1977). |
| Telescoping height potential, all-height window count (§4) | **Project work.** I found no prior use of it. W19 claims no novelty for the thresholds, so novelty is unchecked, not established. |
| Hercher 2023, Cor. 29 (1,536, computer search) and Remark 28 (2,836) | **Refereed, cited correctly.** Hercher's 1,536 still gives the first bound with a smaller verification need. W19 says so. |
| Brief search for newer cycle-length bounds (2025–2026) | Found nothing that improves on Hercher 2023 for the classical map. |
| Bařina verification, C06 = 2,075·2^60 | Used **only** as a comparison point and in η (needs B ≥ 2,075·2^60, which follows from M ≥ C·2^60 ≥ 2,075·2^60). No 2026 preprint is used. |
| Unsupported steps | **None found.** |

## 2. W19 / N61: claim-by-claim

Notation as in W19: V = 2^60, δ = p ln 2 − q ln 3, R = q/(3Vδ), η = δ + q/(3·2075V − 1), E = η/ln 2.

| # | Claim (section) | Verdict | Strongest objection, correction or decisive test |
|---|---|---|---|
| 1 | §1 closing equation; for a least-period cycle all K odd states are distinct and prime to 3; 0 < L ln 2 − K ln 3 = Σ ln(1+1/(3x_i)) < K/(3M) | **correct** | Standard. *Sign:* the positivity is the only place σ = +1 is used, and it is used in §2. |
| 2 | §2 brackets: pb − aq = 1, a/b < log₂3 < p/q, (a+p−1) ln 2 < (b+q) ln 3 | **correct** (computed, 130-digit logs) | (b+q)·log₂3 = a+p − 1.3·10⁻¹² for both rows. The margin is tiny but exact. The author's artanh bounds are accurate to about 10⁻⁴⁰, so the assertion is safe. |
| 3 | §2 ratios above p/q are excluded: (p/q + 1/(q(b+q))) ln 2 − ln 3 > 1/(3CV) (one of the "two final ratio brackets") | **correct at the final cutoffs** (requested check) | The ratio of left to right side is **1.1805** for row A at 2,331 and **1.1585** for row B at 27,470. It is 1.0509 for row A at 2,075 but **0.0875 for row B at 2,075**, so W19 is right that this cannot be assumed at 2,075 for row B. Ratios L/K ≤ a/b are excluded by positivity (L/K = a/b gives D < 0). |
| 4 | §2 L = tp, K = tq, M/V < R·mean(M/x_i) ≤ R; R = 3,780.385 (A), 44,246.339 (B) | **correct** | tδ = Σ ln(1+1/(3x_i)) < Σ 1/(3x_i) = (tq/(3M))·mean(M/x_i). The K = tq states split into t blocks of q consecutive states, all at least M, distinct and prime to 3. |
| 5 | §3 height sandwich h_i + r_i − 2E ≤ log₂(x_i/B) ≤ h_i + r_i, h_i ≥ 0, for one path of either sign | **correct** | For σ = +1 the accumulated error lies in (−δ, q/(3B)). For σ = −1 it lies in (−δ − q/(3B−1), 0], using −ln(1−v) ≤ v/(1−v). So \|error\| ≤ η. *Test:* checked on 400 real 41-state segments of 3x+1 and 3x−1 (toy ratio 65/41, B = 4000), with no failure. |
| 6 | §3 mean(B/x_i) ≤ (1/(2 ln 2) + 1/q − U)/(1 − 2η) | **correct** (conservative) | 2^(2E) = e^(2η) ≤ 1/(1−2η). Shifting the left Riemann sum gives at most 1/(2 ln 2) + 1/(2q). The text's 1/q is looser and still valid. |
| 7 | (consequence of 4 and 6, not stated in W19) With U = 0 the grid alone gives M/V < 2,726.97 for row A and 31,916.99 for row B | **correct** (my computation) | This simpler bound already beats Hercher's analytic 2,836 for row A, and needs no counting. It is a cheap Lean target and a fallback if the count is ever disputed. |
| 8 | §4 cells, f_j constant on a cell, r_{i+j} ≤ R_j/q ≤ 1, new height H < h + f_j − f_{j−1}, rise ≤ 1 | **correct** | Same as N13 §3, which reviewer C checked against brute force. Re-asserted on real segments (toy_checks part 2). |
| 9 | §4 cost: ℓ(H) ≤ c_j(H) ≤ 128 u_{i+j} | **correct** | The degree-5 Taylor polynomial is a lower bound for e^(−v), since the remainder v⁶e^(−ξ)/6! ≥ 0. 0.69315 > ln 2 gives e^(−v) ≤ 2^(−R_j/q) ≤ 2^(−r). The floor at 64 is valid because r < 1. |
| 10 | §4 adjusted cost c_j(H) + φ(h) − φ(H) ≥ 0 | **correct** | For H ≤ h, φ is nondecreasing. For H = h+1, φ(h+1) − φ(h) ≤ ℓ(h+1) ≤ c_j(h+1). Asserted at every transition by both author codes and by my toy check. |
| 11 | §4 **saturation**: starts with φ(h₀) = T never have adjusted cost < T, so they can be dropped, and prefixes with adjusted cost ≥ T can be pruned | **correct** (requested check) | If the path reaches height 0, the partial adjusted cost is raw + T − 0 ≥ T, and later steps add ≥ 0. If every destination is positive, raw ≥ 32n ≥ 2T (1,312 ≥ 1,190 for A and 1,408 ≥ 1,218 for B), and the end correction loses at most T. The indicator version needs n ≥ 22 (it has 41 and 44). |
| 12 | §4 **cancellation of the starting height**: the start interval [B2^(h₀+z/q)e^(−2η), B2^(h₀+w/q)) has width ≤ 2^(h₀)W*, the modulus is 2^(s+1) with s = f_n + h₀ − H, so m = 1 + ⌊W*/2^(f_n−H+1)⌋ | **correct** (requested check) | s = Σa = Σ(h + f_j − f_{j−1} − H) telescopes to f_n + h₀ − H (f₀ = 0). The width bound uses 2^r ≤ 1+r and 2^(z/q)(1 − e^(−2η)) ≤ 4η < 12/q (4qη = 4.48 for A and 11.04 for B). *Brute-force test:* for 65/41, n = 5, B = 4000, h₀ = 0..5, both signs, I checked all 74,226 (cell, h₀, word) classes: the number of odd, non-multiple-of-3 integers realising each class never exceeds m − ⌊m/3⌋. The bound is attained (ratio 1.000), so it is tight, not slack. |
| 13 | §4 the multiples-of-3 filter m − ⌊m/3⌋ | **correct** | Candidates form a progression with difference 2^(s+1), which is prime to 3. |
| 14 | §4 **the two end terms**: Σ_{i<q−n}(φ(h_i) − φ(h_{i+n})) = Σ_{i<n} φ(h_i) − Σ_{i≥q−n} φ(h_i) ≤ nT; each destination appears in ≤ n windows; hence U ≥ ((q−2n)T − F)/(128nq) | **correct** (requested check) | The sum telescopes exactly within one block, and no window wraps. Charging the potential once per block, not once per start, is what escapes the W11 ceiling. That matches reviewer D's sharper rule: no start is paid for by its own u alone. *Real-data check:* the inequality holds on all 400 segments. |
| 15 | §5 six totals: 4,370,290,748,713 and 3,166,001,837,835 (row A), 6,895,383,550,123 and 5,892,994,361,352 (row B), 59,932,960,598 and 59,332,961,198 (indicator) | **finite computation: reproduced exactly** | Independent C program (state = height and raw cost plus φ(h₀), pruned at 2T, 128-bit sums). It agrees to the unit on all six and runs in 1.6 s. Cheap paths: 4.30·10¹⁰ (A), 1.20·10¹¹ (B). |
| 16 | §5 passes: 2,342.054 → cap 2,343 → **2,330.015 < 2,331**; 27,526.434 → cap 27,527 → **27,469.173 < 27,470** (one of the "two final ratio brackets") | **correct** (computed) | Means 0.619528 / 0.616343 (A) and 0.622118 / 0.620824 (B). Each pass's cap is justified by the previous pass. *Margins:* the final row A deficit may grow by 3.1% and row B by only **0.25%** before the bound fails. The proof stands because the count is exact, but any change to the count formula must be re-run. |
| 17 | "This argument requires 2,331 units", 256 above 2,075; 27,470 is 25,395 above; "neither follows from C06" | **correct** | Both cutoffs exceed the verified 2,075·2^60. |
| 18 | §6 one path, either sign: more than 24% of q consecutive distinct states (all ≥ B, 2,075V ≤ B ≤ cap·V, prime to 3) are at least 2B; fraction below 2B < 75.20% (A), < 75.99% (B) | **correct** | Positive height and x < 2B force r < 2E. Since 2qE = 3.23 (A) and 7.96 (B), at most 9 grid points qualify, and the text's 10 is safe. Reproduced: 0.751994 and 0.759805. *Wording:* the "What changed" summary writes "all at least B = 2075V". Section 6 allows any reference B from 2,075V up to the cap, and the count is valid only up to that cap. Say so in the summary. |
| 19 | §7 to reach 2,075 for row A needs mean ≤ 0.5489; F = 0 still gives ≥ 0.607 | **correct** | 0.548886 and 0.607971 (M/V < 2,298.36). For row B the F = 0 ceiling is 27,132.5. These are the ceilings of this method with the current n and T, the analogue of W11's 28,769. |
| 20 | N61 summary text | **correct** | Consistent with W19. |

**First invalid implication:** none.

## 3. Thresholds: proved, conditional or heuristic?

| Number | Status | Can it replace the old value? |
|---|---|---|
| 2,331 (row A; period ≥ 217,976,794,617) | **Proved as an implication** (paper proof plus exact count, reproduced by an independent program). It is not heuristic, and it uses no external hypothesis except as a comparison. | Yes, it can replace **3,781** in the statement "a check to C·2^60 gives period ≥ 217,976,794,617" (W17 F6). In Lean it would enter as a stated hypothesis, as N13 does now, until the count is formalized. It does **not** replace Hercher + 2^71 as the route to C08 today, because 2,331 > 2,075. |
| 27,470 (row B; period ≥ 1,411,629,234,715) | **Proved as an implication**, same standing. Thin margin (0.25% on the count). | Yes, it can replace **28,955** (N13). Still far above 2,075. |
| 2,726.97 (row A, grid only, my observation) | **Proved**, with no counting. | It is a weaker but much simpler replacement for 3,781, and the easiest Lean improvement. |
| 75.20% / 75.99% (§6) | **Proved**, for one path, both signs. | Far from the ~9.4% needed for the lead's contradiction (W18). It does not imply descent. |

## 4. The twin test (3n−1) and where the arithmetic enters

- **Sections 3, 4 and 6 hold word for word for 3n−1.** The error bound η covers both signs, and a word fixes the start modulo 2^(s+1) for either sign. Both W19 tests and my toy checks pass for σ = −1.
- **The sign enters only in §2.** Positivity of L ln 2 − K ln 3 puts a 3n+1 cycle's ratio above log₂3, so only the upper-side branch L = tp, K = tq survives. For 3n−1 the mirror argument would use a lower-side convergent and would prove "every 3n−1 cycle with a short period has a small minimum". That is **true** for the twin, whose cycles have minima 1, 5 and 17. So the twin does not contradict W19, and it cannot test W19 either. Its cycles sit far below the size hypothesis M ≥ 2,075·2^60, as reviewer D warned.
- **The step that carries the argument is integrality at the scale of M**, not the sign. Decisive control (`referee/rational_control.py`): the balanced cycle of 3x+k with k = 2^p − 3^q (a cycle of the rationals y = x/k under 3y+1) has every height 0, so U = 0, and mean(M/x) = 0.722164 for 485/306 and 0.721364 for 24727/15601. These are above the 0.6164 that W19 proves for integer cycles. W19 escapes this case correctly: for integers x = ky, the start interval is k times wider, so the residue count is empty of content. The argument therefore really uses "cycle members are integers near M", which is exactly the input that only the computer check turns into "the minimum is 1". As with N13, nothing here tells a minimum of 1 apart from a larger one without C06.

## 5. Corrections and recommendations

1. **Summary wording (W19 "What changed", N61):** state the single-path result for a reference B between 2,075V and the cap (3,781V or 44,247V), not only B = 2,075V. Add the cap to N61's statement.
2. **Record the grid-only bound** 2,726.97 for row A. It already beats Hercher's analytic 2,836, needs no counting, and is a far easier Lean target than layer G.
3. **State the thin margin** for row B: the final count can grow by only 0.25%, and row A by 3.1%.
4. **Lean:** treat the W19 count like N13's, as a stated hypothesis for F6-at-2,331 and for the 27,470 bound, until it is formalized. The paper steps (rows 9–14 above) are short and elementary. The big finite count is the hard part.
5. **No change to C08 or to the project's current period bound.** Both thresholds exceed the verified 2,075·2^60.

## 6. Reproduction

All commands run from `experiments/reviews/review-W19-N61/` with Python 3.15.2 (standard library only) and Apple clang 21.

**Author's files, unchanged** (`author/`; MD5 cycle_flow.py 482b0991…, backflow.py 3242010e…, test_cycle_flow.py 84f65e16…; full output in `author_run.txt`):

| Command | Result | Time |
|---|---|---|
| `python3 -m unittest -v test_cycle_flow` | 4 tests, OK | 3 s |
| `python3 cycle_flow.py` | 59932960598 · 4370290748713 → 2342.0536 → 2343 · 3166001837835 → 2330.0145 → 2331 · 59332961198 · 6895383550123 → 27526.4336 → 27527 · 5892994361352 → 27469.1725 → 27470 | 15 s, 18 MB |
| `python3 backflow.py` | identical six totals and caps | 19 s, 21 MB |

**Referee's own code** (`referee/`; output in `referee/outputs.txt`):

| Script | What it checks | Result |
|---|---|---|
| `tables.py` + `count.c` | Independent recount: Python builds the per-cell cost and endpoint tables from the W19 text in exact rationals, and C runs the DP over (height, φ(h₀) + raw cost) with pruning at 2T | All six totals equal the author's to the unit (1.6 s for the C part) |
| `chain.py` | Brackets and the whole inequality chain with 130-digit Decimal logs (not the author's series); margins; grid-only and F = 0 ceilings; §6 fractions | Rows 2–4, 7, 16, 18, 19 above |
| `toy_checks.py` | (1) Brute force of the start count with h₀ cancelled, both signs, 74,226 classes; (2) height sandwich, cost bound, nonnegative adjusted cost and the window inequality on 400 real 3x±1 segments | No violation. The count bound is attained (ratio 1.000) |
| `rational_control.py` | Balanced rational cycles of 3x+k | mean(M/x) = 0.7222 and 0.7214 > 0.6164, so integrality is load-bearing |

## 7. Plain-language summary

1. The author found a better way to count how often a hypothetical Collatz loop can stay near its smallest number. I checked every step and re-ran every count with my own program, and everything holds.
2. It shows that any loop shorter than about 218 billion steps must contain a number below 2,331·2^60, and any loop shorter than about 1.4 trillion steps one below 27,470·2^60.
3. Computers have checked every number up to 2,075·2^60, which is not yet enough to use either result. So the best known loop length does not change today.
4. If the computer check is extended by about 12%, the first result would prove the 218-billion bound without relying on Hercher's five-week search. That is a real but modest gain.
5. Like the earlier results, this argument does not explain why loops must end at 1. It only shows that loops must contain small numbers, and the computer check does the rest.
