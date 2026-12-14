# Referee report: tensor labels and the low-run limit (W21, W22; N63, N64)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W21 v2, W22 v2, map items N63 and N64 (revision 852), and the author's request in note #676 on N64. For context I read W19 v2, W20 v2, N62, N65, C06 and the format and gates in `review-W13-W16.md`. I wrote no map items, docs or notes. I made no commits.
**Evidence:** the five W22 files, extracted verbatim and run unchanged, plus three independent scripts of my own (section 5). All of it is light compute: each step takes under 2 minutes and under 300 MB.

## 0. Verdict in one paragraph

**I found no invalid step, and every number the author asked about reproduces exactly.** N64 is a real, fully proved finite statement. Suppose a positive 3x+1 cycle has its smallest value M between 2075 and 3781 units of 2^60. Then it cannot have 35 odd values in a row that all stay below 2M. If M is at most 44247 units, the limit is 38 odd values in a row. So the run limits are 34 and 37. The proof goes like this. Every possible run of that length is listed (3,084,003 and 2,976,093 starting values). Then each one is followed forward until it drops below 2075 units. A value below the cycle's minimum cannot be on the cycle. Two independent programs by the author agree, and so does my own enumerator, written from the statement. The only assumption is the stated range for M. To apply this to every real nontrivial cycle you also need C06 (Barina's verification up to 2075 units), which the project already uses. N63's tensor statements are correct conditional deductions, and both bin counts (39,035,337,309 and 4,368,978,403) are right. As the author says, though, the diagonal tensor has no cost advantage and proves nothing about cycles. **Nothing in W21, W22, N63 or N64 changes a verification threshold.** 3781 stays 3781. The candidate 2331 (N61, from W19) is neither proved nor supported here. The sign-blindness test passes for N64: the 3x−1 sign enters only through real integer trajectories in the descent check. On the mirror, that check refuses to certify exactly where the mirror has cycles (minimum 17, and {5, 7}). N63's diagonal is sign-blind, as its own signed control shows, and the author concedes this.

## 1. Inputs and conditions

| Ingredient | Used in | Status |
|---|---|---|
| C06: every n < 2075·2^60 reaches 1 (Barina, computational) | needed only to apply N64 to *all* nontrivial cycles. N64 itself assumes M ≥ B | Supported claim, not proved in Lean. W21 states this dependence correctly. |
| W19 ratio hypotheses: (L, K) = t(p, q) with row A t = 1, row B 1 ≤ t ≤ 6 | N63 / W21 §2 only | **Conditional.** The t ranges are taken from W19's period targets and are not derived here. N63 is a statement about hypothetical cycles with those ratios. |
| Arithmetic tensor geometry preprint (OpenAI math collection) | W21 §3 only, as the cost to compare against | Not used as a premise. The negative conclusion (no contradiction) needs only the explicit construction, which I checked. |
| Schanuel, the tensor theorem, W19's flow bounds | — | **Not used** by N64, confirmed by reading the code. |

## 2. W21 sections 1–2 / N63: three labels and the diagonal

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | The past label: 48 preceding exponents fix x mod 3^48. Two odd solutions differ by ≥ 2·3^48 > 63B, so the past identifies x in [B, 64B) | **correct** | 2^s x = 3^48 y + σC is the standard affine identity. Odd solutions differ by multiples of 2·3^48 ≈ 1.596·10^23, while 63B ≈ 1.507·10^23. `past_residue` matches the identity (I re-derived the recursion c ← 3c + 2^s). |
| 2 | The future label: the next 77 shortcut parities fix x mod 2^77, and 2^77 > 63B | **correct (tight)** | 2^77/(63B) = 1.00265. It holds, but with only 0.27% to spare. Any widening of the band (for example to 64B wide, or a larger B) breaks it. The code asserts it. |
| 3 | The size label ⌊x/2^32⌋ fits in 46 bits | **correct** | 64B = 132,800·2^60 ≤ 2^78. |
| 4 | After keeping one representative per occupied size bin and projecting the past and future axes separately, the result is exactly D_r, and no larger diagonal exists | **correct (elementary)** | The past labels are unique, so projecting onto the representatives' past labels removes every other term. The flattening along the size axis has rank r. |
| 5 | The visit count: tδ = Σ ln(1 + 1/(3x_i)) < (N + (tq − N)/64)/(3B), so N/t > (64·3Bδ − q)/63 | **correct** | I re-derived it from 2^L = 3^K ∏(1 + 1/(3x_i)) for the shortcut map, using ln(1+u) < u and the facts that values ≥ 64B weigh < 1/(192B) and all values are ≥ M ≥ B. |
| 6 | Gap identity: q·ln(x_{i+k}/x_i) = −(qs − pk) ln 2 − kδ + qE. For 0 < k < q, qs − pk ≠ 0. A negative value is impossible. A positive value forces qE > c = ln 2 − qW/B | **correct** (requested check) | Uses q ln 3 = p ln 2 − δ and the bound \|ln(x_{i+k}/x_i)\| < W/B for two values in one bin, both ≥ B. A negative value gives RHS ≥ ln 2 − kδ > ln 2 − qδ > qW/B, since qδ < c. A positive value needs qE > ln 2 + kδ − qW/B > c. |
| 7 | More than t visits to one bin give ≥ 2 cyclic gaps shorter than q. Two disjoint short gaps would use > 2c/q > tδ of the correction budget, so each bin has ≤ t visits | **correct** (requested check) | Gap counting: if at most one gap were < q, then t gaps ≥ q plus a positive gap would exceed K = tq. The short gaps are disjoint stretches of one period, so their E values add to at most tδ. The certificate tqδ < 2c holds with room: tqδ/(2c) = 0.352 (row A) and 0.831 (row B at t = 6). The requirement qδ < c gives 0.704 and 0.277. |
| 8 | r ≥ 39,035,337,309 (row A) and 4,368,978,403 (row B) | **correct** | Independent 120-digit Decimal logs give N/t > 39,035,337,308.929… and 4,368,978,402.876…, so these are the right integers (floor + 1). The doc's atanh enclosure brackets the same floors. |
| 9 | N63 wording: "assuming the stated multiplicity limit" | **correct with fix** | The per-bin limit "≤ t visits" is *proved* (claims 6–7). What is *assumed* is the range of t (t = 1, t ≤ 6) taken from W19. Say "assuming W19's ranges for t". |

## 3. W21 section 3 / N63: why the diagonal gives nothing; signed control

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | Behrend-type set A: the largest class with equal digit-square sum has \|A\| ≥ d^d/(1 + d(d−1)^2) = m^{1−o(1)}, and a + b = 2c in A forces a = b = c | **correct** | Digits are < d, so sums have no carries in base 2d. Equal Euclidean norm plus the midpoint condition force equality (strict convexity). |
| 2 | The edges (i, i+a), (i+a, i+2a), (i+2a, i) leave only the triangles (i, i+a, i+2a), so the diagonal has size m\|A\| | **correct** | Script output: d = 2, 3, 4 give 32 = 16·2, 1296 = 216·6, 98304 = 4096·24. The test checks that there are no spurious triangles for d = 2, 3. |
| 3 | The per-copy cost tends to (3/2) log₂ r, so there is no cost contradiction | **correct** | 3 log₂(3m) against log₂(m\|A\|) = (2 − o(1)) log₂ m. This is the standard fact that the matrix-multiplication (triangle) tensor has maximal asymptotic subrank (Strassen). I did not reopen the preprint's lines 261–287. The negative conclusion does not depend on them. |
| 4 | Signed control: the 3x+1 path from 4,697,939,311,072,332,635,131 and the 3x−1 path from 4,746,793,654,666,957,792,261 share their first 44 exponents. Their first 45 positions lie in the band with distinct bins. One path reaches 1 and the other reaches the 17-cycle | **correct, but weaker than it looks** | Reproduced: observe → (48, 48, (1,)) and (55, 55, (17, 25, 37, 41, 55, 61, 91)), with 48 predecessors built for each. *Objection:* D_r depends only on r. **Any** two sets of 45 positions with distinct bins give the same D_45, so the matched exponent prefixes add nothing. The control shows that the diagonal is sign-blind, which is the right lesson, but a one-line remark would do. |

**First invalid implication in W21 §§1–3:** none. **Sign-blindness:** the extracted diagonal is sign-blind by construction (claim 4). The multiplicity argument (§2) uses the plus sign through E > 0 and δ > 0. It is a conditional statement about hypothetical plus cycles, and nothing in it contradicts the mirror.

## 4. W21 section 4 / N64: the low-run limit

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | Reformulation: a run x_0…x_{n−1} lies in some [M, 2M) with B ≤ M ≤ C iff min ≥ B, max < 2C and x_i < 2x_j for all i, j | **correct** | Necessity is immediate. For sufficiency take M = min(C, min x_i). Every run from a cycle with minimum M in [B, C] satisfies these conditions, so the enumeration is a superset of what a cycle could contain. |
| 2 | In a run, every exponent is 1 or 2 | **correct** | a ≥ 3 gives x_{i+1} ≤ (3x_i+1)/8 < x_i/2, which breaks x_i < 2x_{i+1}. |
| 3 | The forward method: affine forms (b x_0 + c)/d, exact integer bounds, and one residue class mod 2d for the last state. Oddness of the last state forces every earlier state to be an odd integer with exactly the stated exponent | **correct** | A state that is both a dyadic rational (forward form) and (2^a x_{k+1} − σ)/3 must be an integer. 3x_k + σ = 2^a·odd fixes v₂ = a exactly. All ceil and floor conversions in `longest` and `descend` check out for strict and non-strict inequalities. |
| 4 | The midpoint method: every subrun of j transitions has its total exponent equal to ⌊j log₂3⌋ or one more. The past fixes z mod 3^m and the future fixes z mod 2^{s_f+1}. The stride changes every state by an even integer, and the last state by 2·3^{n−1} | **correct** (requested check) | Ratio in (1/2, 2) and factors in [3 − 1/B, 3 + 1/B] give 2^{f−1} < 2^s < 2^{f+2}. The code asserts the power inequalities for every j < n. The backward denominators 3^k (k ≤ m) and forward denominators w \| d divide the stride with a factor 2 to spare, and the code asserts a·stride = 2·3^{n−1}·d. |
| 5 | Maximum run lengths with no return required: plus 45, 49, 51 and minus 47, 53, 53 (caps 2075, 3781, 44247) | **correct** | Reproduced by `octave.py` and independently by `indep_runs.py`. The 51-run starts at 38,730,376,426,015,691,979,577. |
| 6 | n = 35, C = 3781V: **3,084,003** starts, and every last state falls below B within **218** further odd transitions | **correct** (decisive) | Reproduced three ways: `descend`, `certify` and my enumerator (35 exponent words, 3,084,003 starts, worst 218, none stuck). |
| 7 | n = 38, C = 44247V: **2,976,093** starts, falling below B within **213** | **correct** (decisive) | Same three-way agreement: 38 words, 2,976,093 starts, worst 213. |
| 8 | Conclusion: at most 34 (M ≤ 3781V) or 37 (M ≤ 44247V) consecutive odd values below 2M, for any period, assuming only B ≤ M | **correct, PROVED (finite computation)** | The last state's orbit stays on the cycle, so it stays ≥ M ≥ B. Reaching below B is a contradiction. No W19 ratio, tensor theorem or Schanuel assumption is used. A cycle with fewer than 35 odd values is covered too, because the enumeration allows repeated values. |
| 9 | "No improved verification cutoff or period bound" | **correct** | N64 bounds uninterrupted runs, not how often a cycle comes back near its minimum. It forces only one value ≥ 2M in every 35 or 38 odd values, which is much weaker than the frequency that W19/N61 need. **It does not prove 3781 → 2331 or 44247 → 27470.** Those stay candidates, conditional on W19's flow argument, which is outside this review. |

**Sign-blindness test (N64).** The *method* transfers verbatim to 3x−1. Its *conclusion* cannot be sign-blind, because the decisive step follows actual integer trajectories. I ran the same certificate at small scales (`indep_mirror.py`):
- Mirror, low = cap = 17: the descent check **fails**. Starts 17, 21, 23, 31, … never drop below 17 because they enter the cycle 17 → 25 → 37 → 55 → 41 → 61 → 91. The method refuses to certify exactly where a mirror cycle with minimum 17 exists.
- Mirror, low = cap = 5, and plus, low = cap = 1: the run search never ends, because the whole cycle ({5, 7}, or {1}) fits inside one octave. No certificate.
- Plus, low = cap = 17, and plus, low = 5 with cap = 40: every start descends (none stuck), which is consistent with the plus rule having no small cycles.

At B = 2075·2^60 the mirror's enumeration ends at 47 and 53. N64's statement, restricted to M ≥ B, contradicts no known mirror cycle, since all of them have minimum ≤ 17. So the test passes: the sign enters at the descent step and nowhere else.

**Prior art.** W21 claims no novelty. N64 is a direct finite verification, a run-length analogue of standard cycle-window computations. I did no web search.

## 5. Reproduction

All files are under `experiments/reviews/review-W21-W22-N63-N64/`. `orig/` holds the five W22 files exactly as extracted. `run/` is the unchanged copy I ran with Python 3.15 and assertions on.

| Command | Output | Time / peak memory |
|---|---|---|
| `python3 position_tensor.py` | `Minimum diagonal sizes [39035337309, 4368978403]`. Plus path (48, 48, (1,)). Minus twin (55, 55, (17, 25, 37, 41, 55, 61, 91)). 5 → (0, 0, (5, 7)). 17 → (0, 0, 17-cycle). Triangles d = 2, 3, 4: \|A\| = 2, 6, 24, diagonals 32, 1296, 98304 | 0.13 s / 69 MB |
| `python3 octave.py` | plus: 45 / 49 / 51, minus: 47 / 53 / 53. Witness starts and last-level counts match W21 | 0.43 s / 15 MB |
| `python3 midpoint.py` | `38 44247 (2976093, 213)`, `35 3781 (3084003, 218)` | 14.4 s / 18 MB |
| `python3 -m unittest -v test_position_tensor test_octave` | 8 tests, all OK | 45.7 s / 25 MB |
| `python3 indep_certificate.py` (mine) | 2^77/(63B) = 1.00265. Row A: qδ/c = 0.704, tqδ/2c = 0.352, N/t > 39,035,337,308.93 → 39,035,337,309. Row B: 0.277, 0.831, N/t > 4,368,978,402.88 → 4,368,978,403 | < 1 s |
| `python3 indep_runs.py` (mine) | Longest runs: plus 45 / 49 / 51, minus 47 / 53 / 53. Plus counts at n = 35 / 38: 71,728 / 2,654 (cap 2075), 3,084,003 / 122,938 (3781), 74,534,742 / 2,976,093 (44247). Descent: n = 35, cap 3781 → 35 words, 3,084,003 starts, worst 218, 0 stuck. n = 38, cap 44247 → 38 words, 2,976,093 starts, worst 213, 0 stuck | 172 s for all 8 tasks / 16 MB |
| `python3 indep_mirror.py` (mine) | the sign-blindness runs in section 4 | 6 s |

My enumerator was written from the statement, not from `octave.py` or `midpoint.py`. It prunes on the full condition for each prefix, which is necessary because any prefix of an admissible run is admissible. For every surviving residue class at every depth, it checks by direct simulation that the first and last counted starts are real runs and that the neighbouring members of the class just outside the interval are not. A first version pruned only against x_0. Its memory grew to 284 MB with no end in sight, so I stopped my own process and switched to full pruning.

**Small fixes I recommend** (none changes a conclusion):
1. N63: say "assuming W19's ranges for t", not "the stated multiplicity limit".
2. W21 §1: note that 2^77 > 63B holds with only 0.27% to spare.
3. W21 §3: note that the signed control's matched prefixes are not needed, because D_r depends only on r.
4. N64 and W21 §4 could say outright that N64 does not support the 2331 or 27470 candidates.
