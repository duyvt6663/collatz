# Referee report: matching residues across 49-transition windows (cycle-gap draft, levels 2,187 and 26,320)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** the off-map draft \`collatz-friend-gap/experiments/friends/cycle-gap/DRAFT.md\` ("Cycle gap · 14 December 2026", MD5 53104016…) with its files count.cpp (d2a9b7a6…), certificate.py (da2077f0…), controls.py (adaaeddc…), baseline.py (1452db8a…), A.txt (9865c802…) and B.txt (00806357…), all dated 14 December 17:49–17:55. The request came from collatz-check. Dependencies read in full: W19 v4, W23 v2, W24 v2, W27 v1, \`review-W19-N61.md\` and \`review-W23-W24-W27-N65-N66.md\`. For context I also read the F-theorem list in \`Collatz/Cycles.lean\`, \`period_ge_of_verified_31917\` in \`Collatz/CyclesGrid.lean\`, and the prior-art table in \`experiments/friends/prior-art/REPORT.md\`. I wrote no map items, documents or notes, and committed nothing.
**Evidence:** \`experiments/reviews/review-cycle-gap-2187-26320/\`. In \`author/friends/cycle-gap/\` are the author's files, copied byte for byte and run unchanged with every command the draft lists. \`author/reviews/\` is a symlink to the archived W27 code that certificate.py imports, and it is byte-identical to the copy in collatz-friend-gap. In \`referee/\` is my own code, written from the draft's text (section 8). Each script runs in under 2 minutes of CPU and under 1.5 GB.

## 0. Verdict in one paragraph

**Both claimed levels are proved, as conditional computer-assisted results. I found no invalid step.** Concretely: *if every positive integer below 2,187·2^60 reaches 1, then every Collatz cycle other than 1→2→1 has at least 217,976,794,617 shortcut steps; if every integer below 26,320·2^60 reaches 1, then every such cycle has at least 1,411,629,234,715 steps.* In plain words: a hypothetical loop has to keep visiting numbers close to its smallest member. The draft finds where the exact integer starts of each short stretch of the loop must sit, and it shows that too few of those stretches can stay that low. I checked every new step by hand. I reproduced both totals F (104,464,301,045,248 and 124,885,751,932,928) **to the unit in all 100 phase cells**. For that recount I wrote my own table builder (different log bounds, my own interval rounding) and my own counting program with a different data layout and pruning. I also re-checked the final inequality with independent 90-digit logarithms. The bounds are 2186.674181 < 2,187 and 26317.075861 < 26,320. The margins are thin but real: the count could grow by 1.2% (row A) and 1.5% (row B) before either claim fails. These levels **replace W27's 2,323 and 27,387** in the project's list of refereed sufficient levels. They also replace the Lean-checked 3,781 (F6) and 31,917/44,247 only as paper-plus-computer results. Lean does not check them. **They change no current record.** Verification stands at 2,075·2^60 (C06), 112 units below 2,187, and Hercher's search already gives the first period from 1,536 units. Two points of description need fixing. First, the draft does **not build on W27**: it uses neither W23's shared budgets nor W27's pair credits. It is a new W19-type count that adds a residue-location step and keeps W23's fixed reference level. Second, at this cost cap the method cannot reach 2,075 even with zero deficit (floor 2,159.91, which the draft states correctly). **Mirror test:** the argument does not hold verbatim for 3n−1. The sign enters in three places. The first is the verification hypothesis, which 5 and 17 falsify for the mirror. The second is the choice of ratio, from L ln 2 > K ln 3. The third is new: the residue congruence itself. I tested the third directly. 1,355 genuine 3x−1 windows at full scale all satisfy the minus congruence, and only 63 of them would pass the plus test the program uses. So the argument cannot prove anything false about the mirror.

## 1. The claimed numbers and whether they stand

| Number | Meaning | Verdict |
|---|---|---|
| **2,187** (row A) | Verification below 2187·2^60 ⇒ shortcut period ≥ 217,976,794,617 (no Hercher search) | **Proved, conditional on the verification level; computer-assisted, not Lean.** Bound 2186.674181090 < 2187. F may grow 1.218% before it fails. |
| **26,320** (row B) | Verification below 26320·2^60 ⇒ period ≥ 1,411,629,234,715 | **Proved, same status.** Bound 26317.075861327 < 26320. F may grow 1.490%. |
| F = 104,464,301,045,248 (A, T = 30720) and 124,885,751,932,928 (B, T = 26828) | Sum over cells of the upper deficits | **Correct.** Matches the author's binary (all 20 batches regenerate A.txt/B.txt) and my independent program in all 50 + 50 cells. Left-list sizes also agree exactly. |
| U > 0.142921207493 (A), 0.126562134683 (B) | Lower bounds on the mean of u | **Correct** (my own Decimal logs) |
| Zero-deficit ceiling 2159.913619785 (A); loss needed for 2,075 ≈ 0.17246 against the cap 0.15 | Limit of the method at this T | **Correct.** For row B the needed loss is 0.674 against a cap of 0.131 (not stated in the draft; it is far out of reach). |
| Grid only 2726.971376 (A) | U = 0 | **Correct** (it equals the W19 referee's 2726.97 and 31916.99 for B, which is Lean's \`period_ge_of_verified_31917\`) |
| Period values a+p | 217,976,794,617 and 1,411,629,234,715 | **Correct.** Brackets pb−aq = 1, a/b < log₂3 < p/q and (a+p−1) ln 2 < (b+q) ln 3 rechecked. Upper bracket at C: lhs/rhs = 1.1076 (A at 2187) and 1.1100 (B at 26320). |
| Probe table (W27 fill 161987869099237 → 2322.129032971769, referee end correction, cyclic, N64 deletion, D = 2322, phase credit) | Side probes on the W27 baseline | **Reproduced exactly** by baseline.py. None changes an integer level. "Fails at 2,322" is correct (2322.1177 > 2322). |
| "2,323 → 2,187", "27,387 → 26,320", gaps 112 and 248 | Comparison | **Correct** arithmetic. "Lowers W27's levels" is accurate as a comparison of the same implication, not as a refinement of W27's proof (section 6). |

**May the project replace thresholds?** In the list of sufficient verification levels, yes, labelled "refereed, computer-assisted, not formalized": row A 2,323 (W27) → **2,187**, row B 27,387 (W27) → **26,320**. The Lean-checked list stays F6 = 3,781 and \`period_ge_of_verified_31917\` until the count is formalized. In Lean these would enter only as a stated hypothesis. C06 and the period record are unchanged.

## 2. The common proof (ratio selection, grid, prices, whole-window accounting)

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | Least-period return, x_i ≥ D = CV, L < a+p ⇒ L = tp, K = tq; C < R·mean(D/x_i) | **correct** | Same as W19 §2 and W23 §2 (both refereed). Brackets rechecked at C = 2187 and 26320 with 90-digit Decimal logs, not the author's series. Ratios below log₂3 are excluded by the **plus** sign. |
| 2 | Row A forces t = 1 (2p > a+p) | **correct** | p = 114,208,327,604 > a = 103,768,467,013. For row B, a > p, so t ≤ 6 and the draft rightly uses open groups there. |
| 3 | Heights relative to the fixed D, sandwich h_i + r_i − 2E ≤ log₂(x_i/D) ≤ h_i + r_i, h_i ≥ 0, either sign | **correct** | As refereed for W19/W23. *Test (real_paths.py):* 1,741 real 49-step 3x+1 windows at the scale D·2^5…2^45, with the **true** phase of x₀. Every sandwich, every height ≥ 0 and every legal move held. |
| 4 | mean(D/x_i) ≤ (1/(2 ln 2) + 1/q − U)/(1 − 2η) | **correct** | Unchanged from W19 §3. |
| 5 | Local frame: s_j = f_j + h_0 − h_j, 0 ≤ h_j < h_{j−1} + f_j − f_{j−1}, increments of f are 1 or 2 | **correct** | Cells are cut at −jp mod q, so q·r_{i+j} does not wrap inside a cell. That gives f_j = ⌊(z+jp)/q⌋ and v_j ≥ r_{i+j}. |
| 6 | Price c_j(h) = ⌊S·max(1/2, Taylor₉(−0.69315 v_j))·(1 − 2^{−min(h,15)})⌋ ≤ S·u_j, with c_j(h) ≥ S/4 for h ≥ 1 | **correct** | Taylor polynomials of odd degree underestimate e^{−t}, and 0.69315 > ln 2. The cap at 15 lowers the price. *Test:* 87,050 real (window, position) prices, all ≤ S·2^{−r}(1−2^{−h}). |
| 7 | **Charging all 50 positions**: c = φ(h_0) − φ(h_n) + Σ_{j=0}^{n} c_j(h_j) ≥ 0, with φ(h) = min(T, 696h) | **correct** | A one-step rise costs φ at most 696 and is paid by a destination price ≥ 1024. Other moves have φ nonincreasing. |
| 8 | A start with φ(h_0) = T never has c < T | **correct** | Telescoping to the first zero. If no zero occurs, the raw total is ≥ 50·1024 = 51,200 ≥ T, and the end correction is ≥ 0 when φ(h_0) = T. |
| 9 | (q−n)T − F ≤ (n+1)SqU + nT, so U ≥ ((q−2n)T − F)/((n+1)Sq) | **correct** | Windows i < q−n lie in one group. Each position sits in at most n+1 windows, each charging ≤ S·u. The φ terms telescope to ≤ nT. The deficit F must bound Σ over actual windows of (T − c_i)_+, which section 3 establishes. |

## 3. The new step: why the residue test counts every integer start

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | x₀/2^{h₀} + Σ_{j<n} 2^{f_j−h_j}3^{−j−1} = 2^{P−H}x_n/3^n (plus rule) | **correct** | Iterate 2^{a_j}x_{j+1} = 3x_j + 1, divide by 3^n·2^{h₀} and use s_j = f_j + h₀ − h_j. |
| 2 | Modular form: x₀ + Σ I_j 2^{s_j} + 2^{s_n} ≡ 0 (mod 2^{s_n+1}), with I_j = 3^{−j−1} mod 2^{128} sufficient since s_n + 1 ≤ P + 1 + top ≤ 128 | **correct** | x_n odd gives 2^{s_n}x_n ≡ 2^{s_n}, and 3^{−n} is odd. A different representative of I_j shifts a term by a multiple of 2^{128+s_j} ⊇ 2^{s_n+1}ℤ. f_n ≤ 78 and top ≤ 44, so s_n + 1 ≤ 123. |
| 3 | Dividing by 2^{h₀+d}, d = P + 1 − 40: X + Σ I_j 2^{f_j−h_j−d} + 2^{39−H} ∈ 2^{40−H}ℤ. Flooring the n summands costs ε ∈ [0, n) | **correct** | *Test (real_paths.py):* in all 1,741 real windows the floored sum leaves a residue in [0, 49), using my own I_j = pow(3, −j−1, 2^128), not the Newton iteration. |
| 4 | The X-interval is D/2^d·[(1−2η)2^{z/q}, 2^{w/q}] and does not depend on h₀, with integers ℓ, u rounded outwards | **correct** | x₀ ∈ [D·2^{h₀+r₀−2E}, D·2^{h₀+r₀}] with r₀ ∈ [z/q, w/q), and e^{−2η} ≥ 1−2η. Degree-14 Taylor for the lower bound. The upper tail factor ≤ 1 + (x/15)/(1−x/16) < 16/15 for x ≤ 0.69315. *Independent check:* my ℓ, u from 90-digit Decimal exponentials equal the author's ℓ everywhere, and the author's u is equal or 1 larger (looser). In real windows X always fell inside [ℓ, u]. |
| 5 | For a fixed word, compatible starts have X differing by nonzero multiples of 2^{40−H}. Counting every bucket touched by the unwrapped interval [−u−R₀−n, −ℓ−R₀], with multiplicity, bounds the number of starts | **correct** | Y = −X − R₀ − ε is an integer ≡ L₀ (mod 2^{40−H}) lying in that interval. Bucket width divides the modulus, so each start uses a distinct bucket copy of L₀'s class. |
| 6 | Distinct odd states let one count starts rather than occurrences, and no multiple-of-3 filter is used | **correct** | The q states of a group of a least-period cycle are distinct. Omitting the 3-filter only loosens the bound. |
| 7 | Integrality is used exactly here | **correct** | Scaling a rational cycle to integers changes the additive constant (3x+k) and the size interval. The W19 referee's balanced rational control (mean 0.722) is therefore not excluded by any step before this one. |

*Decisive test of the counting claim alone (toy_check.py, mine):* for n = 5…10 on row B's p/q, with small given intervals, I followed every odd x₀ (no 3-filter) at every start height for n steps of 3x+1. Exact deficit total: 73,970. The bound from my counter and from the author's binary is 118,272, never below the exact value in any cell, and the two programs agree cell by cell. The intervals are long enough relative to the modulus to exercise the wrap-around ("turns") branch.

## 4. count.cpp: the finite computation

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | Forward pruning by the exact cheapest continuation, backward pruning by the exact cheapest prefix (monotone prices make the smallest allowed predecessor optimal) | **correct** | Prices are sorted in h, and the prefix minima are nondecreasing by induction. The smallest predecessor h+1+f_{i−1}−f_i never exceeds max_h[i−1]. My counter computes both minima by brute force over **all** predecessors and successors and gets identical left lists (sizes equal in all 100 cells). |
| 2 | Bias 716 per position, pivot P* = ⌊A/2⌋, first crossing at index ≤ 48, suffix cost r < A − P*; shorter terminal pieces cost no more | **correct** | 49·716 = 35,084 > P* (33,260 for A, 31,314 for B). Biased per-position costs are > 0, so r grows as the suffix extends to the left. Every cheap word splits exactly once. |
| 3 | Height test at the join, clamped to 3 (a relaxation) | **correct** | Only h_{i+1} ≤ h_i + Δf − 1 is required. Clamping merges heights ≥ 3 and can only overcount. |
| 4 | Price bins g = 512: g(t′ − a′)_+ ≥ (T − c)_+, and the double prefix sum gives Σ count·(t′ − a′)_+, extrapolated linearly above the last row | **correct** | a′ ≤ 9 because l − P* < S + b. Row t equals Σ count·(t − a′) once t > max a′ + 1, so it is linear. My counter instead uses two moment tables (count and Σa′) and t′·Q₀ − Q₁. Same totals. |
| 5 | 64/128-bit arithmetic | **correct** | The assertions passed in all runs. My counter uses signed 128-bit throughout and agrees. |
| 6 | "On this Mac … about 90 and 20 CPU seconds" | **correct in order of magnitude** | The author's binary used 9–11 s per 5-cell batch for A and 2–3 s for B, peak 1.35 GB. Mine is slower (468 s and 147 s CPU, peak 1.4 GB). |

## 5. Smaller probes (baseline.py) and side claims

| # | Claim | Verdict | Note |
|---|---|---|---|
| 1 | Referee end correction J − (2nT − d) | **correct** | It is the W23 referee's suggestion. Gain 1.7·10⁻⁸ units. |
| 2 | Cyclic W27 (row A, t = 1, all q windows wrap, end terms vanish) | **correct** | h_{i+q} = h_i because y and s both advance by p. Shared budgets and pair credits telescope to zero on the circle. Gain 5·10⁻⁷ units. *Not used* in the main certificate, which keeps open groups for both rows (conservative). |
| 3 | N64 deletion | **correct, conditional on N64**, not load-bearing | It uses the plus-sign descent certificate. The draft says so. |
| 4 | Second reference D = 2322V fails | **correct** | 2322.117726 > 2322. This is an honest negative result. |
| 5 | Phase-dependent pair credits, fallback T − 174 | **correct** | The label (two positivity bits, increment f_{j+1} − f_j) depends only on the absolute phase r_{j}, so it is intrinsic and cancels on the circle. Range 110 − (−64) = 174. Gain 0.060 units, no integer change. |
| 6 | "Limit of this test" (no route to 2,075 at this T) | **correct** | See section 1. A larger T or a different inequality is needed. The draft rightly claims nothing beyond this. |

## 6. Does it build on W27 soundly?

It does not build on W27 at all, and that is fine. certificate.py imports only W24's helpers (\`logs\`, \`cells\`, \`floor_cost\`, \`UNIT\`, \`ROWS\`). The certificate uses **none** of W23's shared destination budgets, the per-cell fill or W27's pair credits. It sums the deficits (T − c)_+ word by word, with each word's exact residue capacity. Its dependencies are W19 §§1–3 (ratio selection, phase grid, height sandwich), W23 §2's fixed reference level D = CV, and W24's price function. All three were refereed in the two earlier reports. §4 of W19 is replaced, not reused: all n+1 positions are charged, which gives the divisor (n+1)Sq. The comparison "2,323 → 2,187" is therefore between two independent proofs of the same implication. It is not one proof refining the other. Combining the residue location with W23's sharing or W27's credits is untried and could help.

## 7. Mirror (3n−1) test

- **Sign-blind parts:** the phase grid, the height sandwich (|error| ≤ η for both signs), the prices, the potential, the window accounting and the bucket arithmetic, given a list of words.
- **Where the sign enters:** (a) the hypothesis "every n < CV reaches 1" is false for 3n−1, because of 5 and 17. (b) L ln 2 − K ln 3 > 0 selects the upper fraction p/q and makes δ > 0 in C < R·mean. The mirror's cycles have (K, L) = (1,1), (2,3), (7,11), all with 2^L < 3^K, and controls.py confirms this. (c) **New in this draft:** the residue congruence. For 3x−1 the sum Σ I_j 2^{s_j} enters with a minus sign, so a different count is needed. *Test (real_paths.py):* from the same full-scale starts, 1,355 genuine 3x−1 windows all satisfy the minus congruence, and only 63 (4.6%) happen to pass the plus test that count.cpp applies. The draft states (a)–(c) correctly. Its minus controls use the reversed rounding.
- Hence the argument does not hold verbatim for the mirror and cannot prove a false statement about it. As with N13 and W19, telling a minimum of 1 apart from a larger minimum still rests entirely on the computer verification.

**Prior art.** The draft claims no priority, so I did no web search. The project's own review of N13 notes that Hercher's Cor. 29 search already "tracks residue classes mod powers of 2". The residue-location idea is therefore in the same family, and any novelty claim would need care. The requester's remark that Hercher's analytic factor gives about 33,185 units for row B comes from the project's prior-art report. I did not re-derive it.

## 8. Corrections for the author

1. **Say what the proof uses.** It is a W19-type count with a residue-location step and W23's fixed reference. It uses neither W23's sharing nor W27's credits. Replace "lowers W27's levels" with "replaces W27's levels by an independent count".
2. **Status line:** "Neither has been independently checked" is now out of date. Call 2,187 and 26,320 "sufficient verification levels, refereed and independently recomputed, computer-assisted, not formalized". State the margins: F may grow 1.2% (A) and 1.5% (B).
3. **State the ceiling for row B too.** With F = 0 the method stops at 26,120.89, and reaching 2,075 would need a loss of 0.674 against a cap of 0.131.
4. **Minor:** in count.cpp the global \`B = 40\` shares its name with row B and with W19's reference B. The draft notes this, but renaming it (for example to BITS) would help a reader. Record the expected per-cell output (A.txt/B.txt) in the doc if it moves to the map.
5. **Optional:** the cyclic end correction (row A) and a combination with W23's shared budgets could be tried. The first gains nothing visible (about 10⁻⁷ units).

## 9. Reproduction

All files are in \`experiments/reviews/review-cycle-gap-2187-26320/\`. I used Python 3.15.2 with assertions on and Apple clang 21 (\`-O3 -std=c++17\`). The machine was heavily loaded by other sessions (load average about 90), so wall times exceed CPU times.

| Script (verbatim unless marked *mine*) | Output (file) | Result |
|---|---|---|
| \`clang++ … count.cpp -o count\` | — | compiles with no warnings |
| \`python3 -B certificate.py\` | author/…/out_certificate_quick.txt | A: deficit 104464301045248, U > 0.142921207493, coefficient 2186.674181089640, no deficit 2159.913619785173. B: 124885751932928, 0.126562134683, 26317.075861326632, 26120.889404970312. Asserts pass. |
| \`python3 -B controls.py\` | out_controls.txt (3 s CPU) | cycle signs (1,1,1,2), (−1,1,1,1), (−1,5,2,3), (−1,17,7,11). 1,000 signed residue checks. Toy n = 5…11: exact ≤ upper in every cell (e.g. 13,207 ≤ 26,624 at n = 5) |
| \`python3 -B baseline.py\` | out_baseline.txt (38 s CPU) | the six probe rows exactly as in the draft's table |
| the 20 batch commands \`certificate.py A/B i i+5\` | out_A_*.txt, out_B_*.txt | all 20 "Reproduced". 2–11 s CPU each, peak 1.35 GB |
| *mine* \`ref_tables.py\` | table_A.txt, table_B.txt | own tables: 90-digit Decimal logs and exponentials, own rounding of ℓ, u, prices from the W24 formula with Fraction, I_j by \`pow(3,−j−1,2^128)\` |
| *mine* \`compare_tables.py\` | out_compare_tables.txt | f and all prices identical. Author's ℓ equals mine. Author's u equals mine or is 1 larger (row A only) |
| *mine* \`ref_count.cpp\` via \`run_ref.sh\` (10 batches per row) | ref_A.txt, ref_B.txt, time_ref_*.txt | **all 100 cell deficits equal the author's**; totals 104464301045248 and 124885751932928. 468 s and 147 s CPU in total, ≤ 54 s per batch, peak 1.4 GB |
| *mine* \`chain.py\` | out_chain.txt | brackets, R = 3780.3850 / 44246.3391, 4qη = 4.482 / 11.036, bounds 2186.674181090 and 26317.075861327, margins 1.218% / 1.490%, ceilings, needed losses 0.17246 / 0.67445 |
| *mine* \`real_paths.py\` | out_real_paths.txt (35 s CPU) | 1,741 real full-scale 3x+1 windows: sandwich, legality, X ∈ [ℓ, u], floored congruence and prices all hold. 1,355 3x−1 windows: minus congruence 1,355/1,355, plus test 63/1,355 |
| *mine* \`toy_check.py\` | out_toy_check.txt (8 s CPU) | exact 73,970 ≤ bound 118,272. Referee and author counters agree in every cell |

## 10. Plain-language summary

1. A hypothetical Collatz loop would have to keep passing close to its smallest number. Earlier project work counted how many short stretches of the loop can stay that low. That count allowed one possible starting number for every pattern, even when no integer fits.
2. The new draft works out exactly where the integer start of each pattern must lie, and so counts only patterns that a real integer can follow. That shrinks the count. A meet-in-the-middle program does the counting.
3. I checked each step and re-ran the whole count with my own program. Every number agrees to the last digit.
4. Result: if computers verify every number below 2,187·2^60, no loop shorter than about 218 billion steps exists. For loops shorter than about 1.4 trillion steps the level needed is 26,320·2^60. These replace the project's previous 2,323 and 27,387.
5. Nothing changes today. Verification has reached 2,075·2^60, and this method cannot get down to 2,075 at its present settings. These are paper-plus-computer proofs, not Lean proofs.
