# Referee report: the verified-predecessor sieve (Lean levels 2,177 and 26,142)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** in the collatz repo at commit 4f3b2b3 (14 Dec 20:20 +0700), the files added by d7fea0b "Lean: sieve-refined window count proves 2177 and 26142 units with no hypothesis". These are `experiments/friends/lean-gridstep/NOTES-round3.md` (MD5 6fe8ee31…), `NOTES-round2.md` (8747dca0…), `NOTES.md` (9e5ad759…), `sieve.py` (b26fadde…) and `windows.py` (1c7b0271…). The Lean files are `Collatz/CyclesSieve.lean` (7175fb8c…), `WindowSieve.lean` (1072f944…), `WindowSieveCells.lean` (cb0fafb7…), `WindowCount.lean` (62020a26…), `WindowPath.lean` (d8111aec…), `WindowCover.lean` (6d4cc6c7…), `WindowCapacity.lean` (e83c52c8…), `WindowPrice.lean` (3872fdf4…), `WindowSum.lean` (55a94501…), `WindowMean.lean` (2a15d4de…), `WindowEvaluate.lean` (068bcc2c…) and `WindowPacked.lean` (48555d08…). For context I also read `experiments/friends/cycle-gap/DRAFT.md` (53104016…, the version the request says this work supersedes) and its review `review-cycle-gap-2187-26320.md`. From `Cycles.lean` and `CyclesGrid.lean` I read the statements and certificates used: `cycle_window`, `bracket_dichotomy`, `certC_*`, `short_A`, F1–F6 and `Grid.weight`. All MD5s are listed in `author/md5.txt`. The request came from collatz-check. I wrote no map items, documents or notes, and committed nothing.
**Evidence:** `experiments/reviews/review-lean-sieve-2177-26142/`. In `author/` are byte-identical copies of sieve.py and windows.py. Both were run unchanged in place, as their notes say. In `referee/` are my own programs, written from the prose and from the mathematical Lean definitions (section 9). Everything runs in about 70 s wall in total, with peak memory under 100 MB.

## 0. Verdict in one paragraph

**Both claimed implications are proved, and the prose argument behind them is correct.** Concretely: *if every positive integer below 2,177·2^60 reaches 1, then every Collatz cycle other than 1→2→1 has at least 217,976,794,617 shortcut steps. If every positive integer below 26,142·2^60 reaches 1, then every such cycle has at least 1,411,629,234,715 shortcut steps.* Lean checks both (the lead's fresh build; I found no `sorry`, axiom, `native_decide` or `implemented_by` in the sources). I checked every step of the prose against the Lean statements and found no invalid step. In plain words: a hypothetical loop has to keep visiting numbers close to its smallest member. The earlier project count showed that too few short stretches of the loop can stay that low. The new ingredient is that verification says more than "small numbers reach 1". When a loop member sits in the lowest one or two height bands, half or a quarter of it is a verified number. Two classical identities then show that the loop could not take certain steps without merging into a trajectory that reaches 1. Removing those steps from the count is enough to lower the levels. I **recounted all 84 certificate cells with my own program** and every deficit agrees to the unit. So do the two Cover chains, the totals and the final inequality, which I checked with independent 60-digit logarithms. My program also reproduces the 42 cells of the earlier 2,323 certificate. **The margins are thin.** In row A the deficit could grow by 2.0% before 2,177 fails, and the method's own threshold is 2,176.127 units. In row B it could grow by only **0.056%**, and the threshold is 26,141.732. With the same settings, the scheme fails at 2,176 and at 26,141. **Sign test:** the argument does not hold verbatim for 3n−1. The sieve identities have exact mirror versions with ceilings in place of floors, so the sieve itself does not pick the sign. The sign enters through the verification hypothesis, which 5 and 17 falsify for the mirror, and through the positive log correction that selects the Farey fraction. **Thresholds:** in the Lean-checked list the project may replace 3,781 (F6), and the later 2,727 and 2,323, by **2,177** for 217,976,794,617 steps. It may replace 44,247 (F5) and the later 31,917 by **26,142** for 1,411,629,234,715 steps. The paper-only 2,187 and 26,320 of the cycle-gap draft now follow in Lean by monotonicity. These are proved implications, not heuristics. They are still conditional on a verification range nobody has reached: the project has 2,075 units, 102 short of 2,177. **No current record changes.** The most important structural finding is a floor. The block form of the proof needs Q/(3D) < log 2/Q, which for row A means D > 2,165.76 units, only 11 units below 2,177. No better count can take this formalization of row A below 2,166. The floor is avoidable for row A, where the block is the whole return (section 6).

## 1. The claimed numbers and whether they stand

| Number | Meaning | Verdict |
|---|---|---|
| **2,177** (row A) | VerifiedBelow(2177·2^60) ⇒ shortcut period ≥ 217,976,794,617 (`period_ge_of_verified_2177`) | **Proved (Lean), conditional only on the verification hypothesis.** Method threshold 2,176.126653 units. The deficit may grow by 174,724,422,162 (2.006%) before it fails. At 2,176 the same scheme falls short by 25,338,084,655 (0.29% of the deficit). |
| **26,142** (row B) | VerifiedBelow(26142·2^60) ⇒ period ≥ 1,411,629,234,715 (`period_ge_of_verified_26142`) | **Proved (Lean), same status.** Threshold 26,141.731911 units. The deficit may grow by only 8,746,152,073 (**0.056%**). At 26,141 it falls short by 23,877,799,575 (0.15%). |
| 2,187 and 26,320 | The same conclusions at the cycle-gap draft's levels | **Proved (Lean)** by `verifiedBelow_mono` from the two above. |
| Row A totals: credit 118,912,522,154,812, deficit 8,708,926,523,262, need 110,203,595,481,982, Cover total 114,815,271,278,974 | Sums over the 42 cells | **Correct.** Recounted cell by cell with my program. |
| Row B totals: credit 204,060,464,542,913, deficit 15,648,306,332,274, need 188,412,158,061,071, Cover total 197,213,953,110,607 | Sums over the 42 cells | **Correct**, same check. |
| Mean upper bounds ×10⁹: 575,636,246 (A), 590,822,483 (B) | Ceiling of 1/(2·0.69314718·w) − need/(41·S·Q) | **Correct.** Mine are 575,636,245.73 and 590,822,482.78. |
| Required means ×10⁹: 575,867,266 (A), 590,828,540 (B) | Floor of 3Dδ/Q with rational log bounds | **Correct and conservative.** With 60-digit logs the values are 575,867,266.49 and 590,828,541.79. |
| 84 cells, each `short … = cost` | Kernel certificates in WindowSieveCells.lean | **All 84 reproduced exactly**: same cut points, the same targets t (which are also the score-maximising targets) and the same deficits. |
| Gaps 102 and 24,067 to the 2,075 snapshot; 2^71 = 2,048 units | Context | **Correct** arithmetic. |

**May the project replace thresholds?** Yes, in the Lean-checked list. For period ≥ 217,976,794,617 without Hercher's search: F6 3,781 → **2,177** (via 2,727 and 2,323). For period ≥ 1,411,629,234,715: F5 44,247 → **26,142** (via 31,917). The refereed paper levels 2,187 and 26,320 (cycle-gap) are dominated. Their residue-location proof remains a separate, unformalized method. All of these are **implications**. Verification is at 2,075·2^60 (C06), below every one of these levels, so the period record does not change. The words "proved threshold" are accurate in this sense: no counting or search hypothesis is left. They do not mean the cycle bound now holds.

## 2. NOTES-round3.md (the sieve; the main object)

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | The four theorems as stated: VerifiedBelow for the ordinary map, any positive T₁-return time, n > 2 | **correct** | I read the statements in CyclesSieve.lean. `n > 2` with `T₁^[p] n = n` is exactly "n lies on a cycle other than {1,2}". The proof also gives, but does not state, K ≥ b+q odd terms: 137,528,045,312 (A) and 890,638,885,193 (B). A paper should state both. |
| 2 | 2,187 and 26,320 follow by monotonicity; 2,177 and 26,142 are "the lowest proved here"; there is no Hercher assumption and every finite count is discharged | **correct** | `short_A` uses only the A bracket at 2^71 ≤ D. My runs show that 2,176 and 26,141 fail with the same parameters, so these are the exact integer limits of this scheme. The notes rightly claim no optimality. |
| 3 | Mark x when ⌊x/2⌋ provably reaches 1. x < 2D gives a mark | **correct** | ⌊x/2⌋ ≤ D−1, and ⌊x/2⌋ ≥ 1 since x ≥ D > 4 (`mark_zero`). |
| 4 | a = 1 ⇒ x = 4k+3, and T²(⌊x/2⌋) = 3k+2 = ⌊y/2⌋, so a mark propagates | **correct** | `transport`. *Test:* 600,011 cases (all odd x < 2·10⁶ plus random x near 2^72), with no failure. |
| 5 | a ≥ 3 ⇒ x = 8k+5, and T³(x) = 6k+4 = T(⌊x/4⌋). If x < 4D, or x is marked (T(⌊x/2⌋) = ⌊x/4⌋), then x reaches 1, which is impossible on a cycle | **correct** | `merge`, `restrict_jump`. *Test:* 299,748 cases, with no failure. This is the classical "4m+1 merges with m" fact used in verification sieves. |
| 6 | The height sandwich gives x < 2D at height 0 and x < 4D at heights ≤ 1 | **correct** | The upper band is log x ≤ log D + h log 2 + r d with r ≤ Q−1, so x < D·2^{h+1} (`below_band`). |
| 7 | The recursion forbids a ≥ 3 when h ≤ 1 or m holds. It passes a mark exactly when a = 1 and (h = 0 or m). Each window starts unmarked, and forgetting marks is safe | **correct** | These are exactly `Scheme.allowed` and `Scheme.mark`, with `flag := false` in `cell_bound`. A mark is extra information, so dropping it only weakens the count. The exponent is determined by the word (a = h + f_{j+1} − f_j − H), so all starts that share a word share their marks. |
| 8 | Sign paragraph: plus gives 5 mod 8 and ⌊·⌋; minus gives 3 mod 8 with (x+1)/4 and (x+1)/2; mirror cycles (1,1), (2,3), (7,11) all have 2^L < 3^K; the phase and counting arguments cannot separate the signs | **correct, with one fix** | I verified the mirror identities exactly (0 failures in 599,989 and 299,865 cases). Writing "the floor identities are specific to plus" reads as if the sieve selected the sign. It does not: the mirror has an exact sieve. The sign lives in the verification hypothesis and in the correction sign (section 7). |
| 9 | (L, K) = t(P, Q). In both rows 0 < δ < d and Q/(3D) < d "at the specific levels used here" | **correct, with one fix** | Q/(3D) < d means D > Q²/(3 ln 2): **2,165.76 units (A)** and 7,889.26 (B). For row A this is a real floor, 11 units below 2,177. State it. Note too that row A does not need it, since t = 1 makes the block correction equal δ < d (section 6). |
| 10 | Any block of Q odd inputs has correction < d. Equal odd values would force equal integral grid coordinates, which coprimality forbids within a block. Each block gets its own permutation of phases | **correct** | `makePath`. The discrepancy (iP − t_iQ − jP + t_jQ)·d = err_j − err_i lies in (−δ, d) ⊂ (−d, d). This gives distinctness with no least-period assumption. |
| 11 | `WindowCover.blocks` cuts the return by odd count. Each block's correction is < δ, contradicting tδ even when t > 1 (row B) | **correct** | `blocks` and `exclude`. The shortcut lengths of the blocks may differ. Only the odd count matters. |
| 12 | Only the 41 destinations are charged. S = 256, pair credit 64 (positive followed by zero), ceiling 1,792, cutoff height 16 | **correct** | base(H) = ⌊128(1−2^{−H})⌋. φ(15) = 1,785 and φ(16) = 1,792 = top ≤ 41·S/4 = 2,624, so `valid` holds. |
| 13 | Digit bound 2^(16+82+22) = 2^120 < 2^128. A marked source has at most two exponents. Unmarked sources with h ≥ 2 share prefixes | **correct** | These are implementation facts of the packed evaluation (`holds_pk`, `row_mod`). They do not affect the mathematics. My count uses none of them. |
| 14 | Table of credit, deficit, lower bound, mean ceiling and required floor | **correct** | Section 1. |
| 15 | "Changing D also changes capacities; redo the comparison at each lower level" | **correct** | At 2,176 the deficit drops by 396,278 because capacities shrink, but the required mean drops more. |
| 16 | Local checks: build of 2,177 jobs, standalone timings, axiom audit | **not re-run** | A full build peaks above 3.6 GB, over my budget. The lead ran it. I checked the sources for escape hatches and found none. |

## 3. NOTES-round2.md (the 2,323 layer, without the sieve)

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | `w27WindowBound` and `period_ge_of_verified_2323` | **correct** | The proposition is proved by refuting its hypotheses (`no_return`). The notes say this honestly ("without claiming that the modified count achieves 0.6143"). |
| 2 | Grid and distinctness, shift c = ⌈log(n/B)/d⌉+1, the 3d band, phase permutation | **correct** | `makePath`. The band follows from c·d ∈ [log(n/B)+d, log(n/B)+2d] and err ∈ [−δ, d). |
| 3 | Prices: 42 cells cut at −jP mod Q; lower enclosure of exp(−rd) by 1+y ≤ e^y and 26 squarings at scale 10^21 with floor 1/2; total exponent s = f + h₀ − H; oddness gives a congruence mod 2^{s+1}; capacity m − ⌊m/3⌋ | **correct** | `lo_le`, `word`, `capacity`, `progression`. *Test:* lo/exact lies in [0.9999972, 1] at all 3,528 phases used in the 84 cells. |
| 4 | Window prices: potential, nonnegative adjusted steps, saturated starts pay in full, pair credit with its complement at the last pair, any targets allowed | **correct** | `telescopes`, `saturated`, `upper`, `score_le`. One omission in the prose: the last 41 starts of a block are not open windows, and `padded` charges them the full ceiling. That term, together with the potential edges, gives the 2·41·top allowance. A paper must say this. |
| 5 | Finite calculation (radix 2^128, ramp extraction, bound 2^116) | **correct** | `short_correct` gives deficit ≤ short. In all 126 cells I checked (84 sieve cells and 42 round-two cells) short equals the exact deficit. |
| 6 | Shifted total 341,014,549,048,344; lower bound 323,288,420,338,136; 614,484,475 < 614,487,671 | **correct** | windows.py ran unchanged and reproduced the table. **My program reproduces all 42 WindowCells certificates** (`out_round2.txt`). |
| 7 | Sign paragraph | **correct** | As in section 7. |

## 4. NOTES.md (round one: 2,727 and 31,917, grid only)

| # | Claim | Verdict | Note |
|---|---|---|---|
| 1 | Grid-only implications at 2,727 and 31,917; conditional 2,323 from W27's count | **correct, superseded** | Lean-checked (`CyclesGrid.lean`). The values match the W19 referee's 2,726.97 and 31,916.99. The conditional 2,323 became unconditional in round two. Both levels are now dominated by 2,177 and 26,142. |
| 2 | Steps 1–4 (Farey selection at the minimum, one-slot shift, telescoping exp bound, 3mwdδ ≤ 1/2) | **correct** | This is the same inequality as `sum_slots` with the loss term set to 0. Rows A and B use t = 1 and t ≤ 6. |

## 5. sieve.py (the author's independent checker)

| # | Claim | Verdict | Note |
|---|---|---|---|
| 1 | Forward packed count, separate by mark; it matches all 42 + 42 Lean cells | **correct** | Ran unchanged: "B matched all 42 cells", "A matched all 42 cells", 6.3 s, 25 MB. |
| 2 | It is independent of the Lean build | **correct, with a limit** | It reads the Lean file only to compare. Its price enclosure `lo` is the Lean definition (as it must be, to match to the unit), and so is mine. My lo_check.py compares lo with 50-digit exponentials. |
| 3 | Target rule max(i, tip) at the first quantile where the cumulative capacity reaches w − z | **correct** | My program scans all targets and finds that the Lean targets maximise each cell's score in all 84 cells. |

## 6. Do the Lean statements prove what the prose says?

Yes. The chain I read is as follows. `period_ge_of_verified_2177/26142` uses `cycle_window` and `bracket_dichotomy` (or `short_A`) to reach `excludeA/B`, which calls `Window.Packed.exclude`. That lemma combines `blocks` (WindowCover), `makePath` (the Path structure: distinct odd x_i, a phase permutation r, heights h ≥ 0, the step relation and the band) and `mean` (WindowMean: `sum_slots` plus `lower`). In turn `lower` (WindowSum) uses `check_le` and `score_le` → `cell_bound` → `walk_bound` (WindowCount, with the sieve from WindowSieve), and `capacity`. Finally `Cover` is assembled from the 84 `cellX` kernel certificates through `short_correct`.

Two remarks on fit:

1. **Spacing floor.** `exclude` takes `spacing : Q < 3·B·d` for every row. Row A has t = 1, so the one block is the whole return and its correction equals δ < d by the cycle identity. The spacing hypothesis can therefore be dropped for row A. As it stands, no count can push `excludeA` below 2,165.76 units. For row B, with t up to 6, the hypothesis is needed and the floor is 7,889.26, far away.
2. **Unstated by-product.** The bracket also gives K ≥ b + q. A paper can state the odd-term count with no extra work.

## 7. Mirror (3n−1) test

- **The sieve is sign-covariant, not sign-blind and not sign-selecting.** For 3x−1 the exact analogues hold with ceilings. Exponent 1 means x ≡ 1 (mod 4), and T_m²((x+1)/2) = (y+1)/2. Exponent ≥ 3 means x ≡ 3 (mod 8), and T_m³(x) = T_m((x+1)/4). There were 0 failures in about 900,000 cases. The plus floor identity applied to 3x−1 fails in 599,988 of 599,989 cases. So the code is plus-specific, and a mirror proof would use a mirror sieve.
- **Where the sign enters.** (a) The verification hypothesis: under 3x−1 the number 5 already fails to reach 1, so VerifiedBelow fails at every level above 5. On the mirror's own cycle through 17, the element 91 has exponent 4 and merges with (91+1)/4 = 23, and 23 lies in that cycle's basin, not 1's. The mirror sieve is therefore valid and simply not applicable, which is exactly what it should be. (b) The cycle identity and the ratio choice: mirror cycles have (K, L) = (1,1), (2,3), (7,11), with L ln 2 − K ln 3 = −0.41, −0.12 and −0.07. A negative correction rules out p/q and the contradiction "block correction < δ versus total tδ".
- **What this means.** The grid, the prices, the capacity count and the sieve accounting can tell a minimum of 1 from a larger minimum only through the verification input, as in N13 and W19. The argument cannot prove a false statement about the mirror.

## 8. The cycle-gap draft (49 transitions, 2,187 and 26,320)

The draft's two implications are now consequences of the Lean theorems (`period_ge_of_verified_2187/26320`). Its residue-location method was refereed as correct (review-cycle-gap) and stays a separate paper proof. Nothing in the Lean work formalizes it, and nothing needs it. NOTES-round3 describes the relation accurately. The draft's line "neither has been formalized" should now say that the *implications* are formalized by a different count, while the residue method is not.

## 9. Margins and what the sieve contributes

| Row | Level | Deficit | Extra deficit tolerated | Method threshold (units) | Same parameters, sieve off | One unit lower |
|---|---|---:|---:|---:|---:|---|
| A | 2,177 | 8,708,926,523,262 | 174,724,422,162 (2.006%) | 2,176.126653 | 2,323.720875 | fails at 2,176 by 0.29% of the deficit |
| B | 26,142 | 15,648,306,332,274 | 8,746,152,073 (0.056%) | 26,141.731911 | 27,656.720394 | fails at 26,141 by 0.15% |

The sieve accounts for the whole gain: 147.6 units in row A and 1,515 in row B, relative to the same window scheme without it. The row B margin is very small. That is harmless for the Lean result, but a paper re-derivation must use exactly the Lean integer enclosures, or tighter ones. A looser exp or log bound could lose the 0.056%.

## 10. Corrections for the author

1. State the spacing floor: Q/(3D) < d needs D > 2,165.76 units in A and 7,889.26 in B. Add that row A can avoid it (t = 1, block correction = δ < d). Any future attempt at 2,075 in row A must make this change first.
2. In the sign paragraph, say that the sieve has an exact 3n−1 mirror with ceilings. The sign comes from the verification hypothesis and from the positive correction and Farey choice, not from the sieve.
3. Make round three self-contained for a paper. Restate the open windows and the padding of the last 41 starts, the window inequality Σ padded ≤ 41Σraw + 2·41·top + (Q+41)·tip, and the score of a cell. These currently live only in round two (with S = 1,024) and in Lean.
4. Report the margins (2.0% and 0.056%) and the method thresholds (2,176.127 and 26,141.732). Say that 2,176 and 26,141 fail with these parameters.
5. State the by-product K ≥ b + q (odd terms) alongside the period bound.
6. Prior art for the paper: the merge identities are standard in verification sieves (residue classes that join a smaller trajectory). Cite them as such. The new step is their combination with the height sandwich and the window count. No novelty claim is made, so I ran no web search.

## 11. Suggested paper outline

**Setting.** T(n) = n/2 or 3n+1; T₁(n) = n/2 or (3n+1)/2. V(X) means every integer 0 < n < X reaches 1 under T. A cycle is n > 2 with T₁^L(n) = n, L > 0, with K odd terms among its L steps. Put δ(p,q) = p ln 2 − q ln 3 and d = ln 2/q.

**Theorem 1.** V(2177·2^60) implies that every cycle has L ≥ 217,976,794,617 and K ≥ 137,528,045,312.
**Theorem 2.** V(26142·2^60) implies that every cycle has L ≥ 1,411,629,234,715 and K ≥ 890,638,885,193.
(Rows: A = (P, Q) = (114208327604, 72057431991) with lower neighbour (103768467013, 65470613321). B = (217976794617, 137528045312) with lower neighbour (1193652440098, 753110839881).)

**Lemma chain (minimal).**
1. *Cycle identity and minimum.* Σ_odd log(1 + 1/(3x)) = L ln 2 − K ln 3 > 0. Under V(D) every cycle element is ≥ D and none reaches 1.
2. *Farey selection.* If pb − aq = 1, a/b < log₂3 < p/q, (a+p−1) ln 2 < (b+q) ln 3, and the upper-side gap holds at D, then L < a+p forces (L, K) = t(p, q). (These are three explicit inequalities in ln 2 and ln 3, checked with 32-digit rational bounds.)
3. *Blocks.* Cut the cycle into t blocks of q consecutive odd terms. It suffices to show that each block's correction is < δ.
4. *Phase grid.* If a block's correction is < d (true when q/(3D) < d, or automatically when t = 1), its odd terms x₀, …, x_{q−1} are distinct. There are a permutation r of {0, …, q−1} and integers h_i ≥ 0 with r_{i+1} + q(h_{i+1} + a_i) = r_i + p + q h_i (2^{a_i} x_{i+1} = 3x_i + 1), and log D + h_i ln 2 + (r_i − 3)d ≤ log x_i ≤ log D + h_i ln 2 + r_i d.
5. *Mean inequality.* Put ℓ(r, h) = e^{−rd}(1 − 2^{−h}) and w = 1 − 10⁻⁹. Then w ln 2 · Σ_i (D/x_i + ℓ(r_i, h_i)) ≤ q/2. (Proof: one telescoping sum of e^{−rd} − e^{−(r+1)d} over the permutation.)
6. *Windows and potential.* For windows of 41 transitions, use cells [z, w) cut at −jp mod q (j ≤ 41). Charge a destination of height H the price ⌊S·lo(r̄)·(1 − 2^{−H})/10^21⌋ ≤ S·ℓ, where r̄ is the top of its phase range. Use the potential φ (cap 1,792, saturated at height 16) and the pair credit τ = 64 with its complement at the last pair. For any targets t_c: Σ_c [(w_c − z_c)(t_c + τ) − Def_c(t_c)] ≤ 41 Σ_i ⌊Sℓ_i⌋ + 2·41·1,792 + (q+41)·τ. Sub-lemmas: nonnegative adjusted steps; saturated starts pay the full target; open windows, with the last 41 starts padded.
7. *Local frame and capacity.* Inside a cell, f_j = ⌊(z + jp)/q⌋, h_{j+1} = h_j + f_{j+1} − f_j − a_j, and 1 ≤ a_j. Starts that share a height word ending at H agree modulo 2^{h₀ + f₄₁ − H + 1} and lie in an interval of length ≤ width·2^{h₀}. Being prime to 3, there are at most m − ⌊m/3⌋ of them.
8. *Verified-predecessor sieve (new).* Under V(D) on a cycle: h_i = 0 ⇒ ⌊x_i/2⌋ reaches 1; a_i = 1 carries this to x_{i+1}; and a_i ≥ 3 is impossible when h_i ≤ 1 or ⌊x_i/2⌋ reaches 1 (x ≡ 5 mod 8 merges with ⌊x/4⌋).
9. *Finite computation.* Def_c(t_c) = Σ over sieve-admissible words of cap(H)·(t_c + τ − cost)_+. Give the 84 values (or the totals and an artifact), the parameters, and the totals in section 1.
10. *Conclusion.* By 1 and 3, each block has correction ≥ δ, so Σ D/x_i ≥ 3Dδ. By 5, 6 and 9, Σ D/x_i ≤ q/(2w ln 2) − need/(41S). Check 3Dδ/q > 1/(2w ln 2) − need/(41Sq) in exact arithmetic: 0.5758673 > 0.5756363 (A) and 0.5908285 > 0.5908225 (B).

**Remarks for the paper.** The sign appears only in 1, 2 and 8. Lemma 8 has an exact 3n−1 mirror, and the mirror fails V(D). Give the spacing floor and the margins (section 9). Say what the sieve contributes (2,323.7 → 2,176.1 and 27,656.7 → 26,141.7). Mention the formal verification (Lean 4, standard axioms) and the two independent recounts.

## 12. Reproduction

All files are in `experiments/reviews/review-lean-sieve-2177-26142/`. I used Python 3.15.2 and Apple clang (`-O3 -std=c++17`). The machine was shared (load average about 28).

| Script (verbatim unless marked *mine*) | Output | Result |
|---|---|---|
| `python3 -B experiments/friends/lean-gridstep/sieve.py` (unchanged, in place) | author/out_sieve.txt, time_sieve.txt | "A matched all 42 cells", "B matched all 42 cells". Need values 110203595481982 and 188412158061071. Coefficient ceilings 2176.126653 and 26141.731970. 6.3 s, 25 MB |
| `python3 -B experiments/friends/lean-gridstep/windows.py` (unchanged) | author/out_windows.txt | lower 323288420338136, 614484475 < 614487671. 5.1 s, 33 MB |
| *mine* `referee/run_all.sh` (drives everything below) | time_run_all.txt | 70.8 s wall, 37 s CPU, peak 97 MB |
| *mine* `tables.py` + `count.cpp` (plain forward DP over height, mark and accumulated fee, unsigned 128-bit with overflow checks) + `analyze.py` | out_main_A2177.txt, out_main_B26142.txt | **0 mismatches in 84 cells.** Lean targets are optimal. Both Cover chains are reproduced (42 + 42 lemmas). Spacing and Farey checks pass (Farey ratio 1.1025 in both rows). Gap holds. Margins as in section 9 |
| *mine* `run_level.sh` at A 2177 and B 26142 with the sieve off; at A 2176 and B 26141 with the sieve on | out_A2177_sieve_off.txt, out_B26142_sieve_off.txt, out_A2176.txt, out_B26141.txt | sieve off: 2323.72 and 27656.72. One unit lower: both fail |
| *mine* `round2_compare.py` (same counter, S = 1024, τ = 246, top 5248, cut 12) | out_round2.txt | 0 mismatches in the 42 WindowCells certificates. Lower bound 323288420338136 |
| *mine* `signtest.py` | out_signtest.txt | plus identities 0 failures. Mirror ceiling identities 0 failures. Plus floor rule on 3n−1 fails 599,988/599,989. Mirror cycles and the 91 → 23 example |
| *mine* `lo_check.py` | out_lo_check.txt | 3,528 phases: lo/exact in [0.9999972, 1] |

## 13. Plain-language summary

1. If a loop other than 1→2→1 existed, it would have to come back near its smallest number again and again. The project's earlier work counted the possible short stretches of such a loop and showed there are too few.
2. The new idea: verification tells you that every number below the verified limit reaches 1. When a loop member is close to the bottom, half or a quarter of it is such a number. Simple identities then show that the loop cannot take certain steps there without joining a path that ends at 1.
3. Removing those steps from the count lowers the verification level needed. For loops shorter than about 218 billion steps the level drops from 2,323·2^60 to 2,177·2^60. For loops shorter than about 1.4 trillion steps it drops from 27,387 (paper) and 31,917 (Lean) to 26,142.
4. A computer proof checker (Lean) checks all of it. I rewrote the count independently and got the same numbers to the last digit.
5. Nothing changes today. Verification has reached 2,075·2^60, which is 102 units short. The current form of the proof cannot go below about 2,166 for the first level without one small change.
