# Referee report: the effective cycle bounds W139 and W140 (N193, N194)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W139 v1 and W140 v1 (the current versions on 14 December), map items N193 and N194 (revision 1117), and the author's request (collatz-check, after Astra's #1278/#1280). For the base result I read W138 v1, N190 and the earlier report `review-cycle-N189.md`. For gates and context I read W17 v6, W18 v2, N13, C07, RW29, RW37 and RW38. I wrote no map items, docs or notes, and I committed nothing.
**Primary sources opened:** Evertse and Ferretti, *A further improvement of the Quantitative Subspace Theorem*, Annals of Math. 177 (2013) 513–590: assumptions (3.1)–(3.7), Theorem 3.1 with threshold (3.9) and count (3.10) (p. 524), and Theorem 3.3 with m₁, ω₁ and C₁ (pp. 524–525). Simons and de Weger, Acta Arith. 117 (2005), Theorem 3 (pp. 55–56). For their Corollary 13 I relied on the N189 report, which checked it against the PDF. Hercher, arXiv:2201.00406v3: abstract, Definition 4 (X₀ = 704·2⁶⁰), proof of Theorem 23, Corollary 24 with Remark 25, and Corollary 29. Hercher's corrigendum of 14 June 2026 (JIS). I also skimmed the READMEs of J. Alick's *collatz-m-cycles-101-lean* and E. Benedict's *collatz-research*, which are secondary sources.
**Evidence:** neither document contains a script, so there was nothing to extract or rerun. I wrote five independent scripts (section 8). Each runs in under 20 s and uses a few MB of memory.

## 0. Verdict in one paragraph

**W139 and W140 are correct as far as I can check. I found no invalid step, and every written constant passes an exact recheck for r = 1, …, 49.** Both make W138's result *effective*: a hypothetical positive Collatz cycle with m local minima and least period P satisfies log P ≤ 6m/r + C_r for every r ≥ 1, with C_r written down explicitly. W139 has C_r = (2r+2)^{72(2r+2)²}, giving log P ≪ m·√(log log m / log m). W140 has C_r = 2^{60(2r+2)}, giving log P ≪ m / log m, which **supersedes W139**. The one deep input, the quantitative Subspace Theorem of Evertse and Ferretti, is quoted correctly, including thresholds and counts. The new bookkeeping is sound. It counts the *ranges* of bad lengths without locating them, and charges each range only once to the running record of heights. Both results rest only on refereed inputs (Evertse–Ferretti 2013; Simons–de Weger 2005 via Rhin 1987). So they are **proved, not heuristic**. **But they are useless numerically.** They beat the 2005 Simons–de Weger bound (log P ≤ 0.4606·m + O(log m)) only beyond **m ≈ 10^543** for W140 as written and **m ≈ 10^95,719** for W139. Even the most generous re-reading of their proofs puts the crossover above **m ≈ 10^100**. Today's frontier is m ≥ 92 (refereed) and m ≥ 112 (Lean, unrefereed). **They change no verification threshold.** Nothing here touches 2075, 3781, 28955 or 44247 (units of 2⁶⁰), and nothing yields 2331. **Sign test: passed.** Each document uses the "+1" of 3n+1 at exactly one place, a positivity step. Their counting lemma is false for 3n−1, where the start 1 stays odd forever and every length is "bad". **Most serious problem:** there is no logical error. The serious problem is practical. "Effective" here means "explicit but astronomically large". And the goal the author had in mind, raising the minimal number of local minima, has already been reached by others with a *finite-range* version of the same grouping idea: the 2026 "two-rise" and "three-rise" bounds (section 6).

## 1. Inputs and their status

| Ingredient | Where used | Status |
|---|---|---|
| Evertse–Ferretti, Theorem 3.1: solutions of (3.7) with H(x) ≥ C₁ = max((H*)^{1/(3RD)}, n^{n/ε}) lie in at most 10⁹·2^{2n}·n^{14}·ε^{−3}·log(3ε^{−1}RD)·log(ε^{−1}log 3RD) proper subspaces; requires (3.4) Σd_iv = −n−ε, 0 < ε ≤ 1, (3.5) d_iv ≤ 0, independent forms, A_v = abs(det)^{1/n} | W139 §4 | **Refereed (Annals 2013); quoted correctly**, checked against p. 524. W139's threshold max(H_*^{4D²}, D^{128D²}) is stronger than C₁, so it is safe. *Notation clash:* EF's "D" is the field-degree bound, which is 1 here, while the documents' D is 2r+2. Say so. |
| Evertse–Ferretti, Theorem 3.3: outside one proper subspace T, heights lie in [1, C₁) ∪ at most m₁ = ⌊10⁸·2^{2n}·n^{14}·ε^{−2}·log(3ε^{−1}RD)⌋ intervals [H_i, H_i^{ω₁}), with ω₁ = 3nε^{−1}·log 3RD | W140 §5 | **Refereed; quoted correctly** (pp. 524–525). |
| Simons–de Weger, Corollary 13: x_min < m·e^{13.3(0.46057+log K)} | W139 §5, W140 §7 | **Refereed; quoted exactly** (N189 report). Needs x_min > X₀ (their Lemma 8), which every nontrivial cycle satisfies; add one sentence saying so. It implies h₀ ≤ 20.73·ln P + 9.88, well inside the stated 100·ln(P+1). |
| W138's identity and positivity | both | Correct (N189 report; rechecked here in exact rationals). |
| Unrefereed 2026 preprints | — | **None used.** |

## 2. W139 / N193: counting separated exceptional lengths

| # | Claim (section) | Verdict | Strongest objection, correction or decisive test |
|---|---|---|---|
| 1 | Identity (3): S = x + Σ(R_s − R_e) = R_L T^L(x); completed differences are positive; the reduced numerator of S is nonzero and divisible by 2^L | **correct** | Exact rational check on 8,000 random words, both signs: 0 mismatches. For 3n−1 the sum enters with a minus sign. |
| 2 | §2: at most d marks and d groups; every coordinate and S is a form in z with H*(F) ≤ H_* = 2^{5DL₀} (Cramer) | **correct** | Entries of the cleared marked rows are at most 6^{L₀} (including 3^L·x ≤ 3^L·2^{L/2}). Minors are at most a!·6^{aL₀}, and forming S costs a factor D. This fits under 2^{5DL₀} because L₀ ≥ G (exact check). |
| 3 | (5): 2^{L/2} ≤ H(z) ≤ 2^{3L}; no rank-one group | **correct** | I re-derived the lower bound. Write z = ẑ/ẑ₀ with ẑ primitive. Then Σp_kẑ_k is a nonzero integer, divisible by 2^L because S's reduced numerator is, and at most a·H_*·H(z). Rank one forces z = (1). |
| 4 | §3 (6): one of at most 4D² systems has Π ≤ 2^{−ηL} and Δ ≥ 1/H_* | **correct** | *x-case:* x enters S with coefficient 1, because 1 and the endpoint columns were selected first and already span every endpoint form. Then Π ≤ x·2^{−L} ≤ 2^{−L/2}. *Otherwise:* the left and right failures of (7) give the products 2^{j−v₂F} and abs(F)_∞·abs(F)₃/2^j. The pivot bounds hold: abs(p/q)₂ ≥ 1/H_* and abs(p/q)_∞·abs(p/q)₃ ≥ 1/H_*. Count: 2D²+1 ≤ 4D². |
| 5 | §3: if all of (7) hold, projecting (3) below θL gives 0 = (positive) | **correct. The sign enters here** | θ ∈ (0.6, 0.9) exists, because the excluded set has measure (D−2)·2η < 0.2. x-dates are at most (½+η)L < 0.6L, and S-dates at least (1−η)L > 0.9L. Each endpoint projects whole, to itself or to 0. For 3n−1 the left side is x − (positive terms), which can vanish (section 5). |
| 6 | §4: replace at one place only and divide by the pivot; the new ratio is at most 2^{−3L/(64D)}; all values stay within the local norms; det = 1 | **correct** | The pivot loss is at most H_* at whichever place is chosen (∞, 2 or 3). Exact: η/2 − 5D^{−9} ≥ 3/(64D) for every D ≥ 4, and 2^{−3L/(64D)} = H^{−2ε} exactly at H = 2^{3L}. |
| 7 | §4: grid of exponents; (1 + (a+ε)·3a/ε)^{3a} ≤ (400D³)^{3D} | **correct** | The mesh ε/(3a) divides a+ε. Exact check for 2 ≤ a ≤ D ≤ 100. |
| 8 | §4: EF count × grids ≤ D^{64D}; threshold met since L ≥ G² | **correct** | Exact check, with each log replaced by a rational upper bound, for D = 4…100. The true exponent is about 25D + 49, so there is ample room. |
| 9 | M(d) = D + D·4D²·D^{64D}·M(d−1) ≤ D^{70Dd}, hence (2): at most D^{70D²} G-separated exceptional lengths | **correct** | 4D^{3+64D} + 1 ≤ D^{70D} (exact). The recursion never needs the subspace equations: each level recomputes its forms from the earliest independent rows. This is the step that makes the bound effective, and it holds. |
| 10 | §5: batch bound (8), L ≤ 2^{r+2}h and h′ ≤ h + L | **correct (loose)** | The geometric argument gives 3(2^r − 1)h. Exhaustive check over odd x < 2²⁰: worst L/h = 2.5, 3.5, 4.5, 5.5 for r = 1…4, with no violations. |
| 11 | §5: record charging. A batch with L ≤ 2h raises the record by at most a factor 3. Each band [U, GU) adds at most log(2^{r+3}G) in total, even over repeated visits | **correct**, and this is the main new idea | The record before such a batch is at least h ≥ U/2^{r+2}, and h′ < 1.5·L < 2GU. Increments of a running maximum are disjoint intervals. Numerical check on 1,800 real orbits with small G (2, 4, 16): the charging bound always holds (`batch_and_charging_check.py`). |
| 12 | (1): log P ≤ 6m/r + D^{72D²} | **correct** | 2(1 + ln 3) = 4.20 < 6, and ln(2^{r+3}G) ≤ D³. Exact for r ≤ 11, and by exponent margin (2D² − 4 ≥ 1) beyond. |
| 13 | §6 rate: log P ≪ m·√(log log m / log m), effective | **correct, superseded** | It starts only when r ≥ 1, that is ln m ≥ 10⁴·ln ln m, or m ≳ 10^{50,670}. W140's rate is better and its constants are smaller. |
| 14 | "The constants are far too large to rule out particular small m" | **correct, understated** | Against Simons–de Weger 3(d), (1) wins only for m ≳ 10^{95,719} (best r = 14). See section 4. |

**First invalid implication in W139:** none.

## 3. W140 / N194: rank gain at every time cut

| # | Claim (section) | Verdict | Strongest objection, correction or decisive test |
|---|---|---|---|
| 1 | §1: at most 2^{28D} profiles, with C(M+D, D) < 2^{12D} and M + 1 ≤ 2^{4D}, M = 1024D | **correct** | Exact binomial check, D ≤ 100. |
| 2 | §2: split at the last rank increase. The prefix has rank ≤ d−1; the tail lies in V with L ≥ G·L₀ | **correct** | — |
| 3 | §2: the low basis (increasing cost) and the high basis (decreasing weight) depend only on the profile and the marked span | **correct** | Greedy selection uses only the rounded costs and weights, the tie rules and linear (in)dependence on V, and these are fixed along the tail. |
| 4 | (3) rank gain: Σ_𝒰 w − Σ_ℒ c ≥ ½ | **correct. The sign enters here** | For ½ < t < 1, the form "x + signed endpoints of rounded date below t" lies in E_t ∩ F_t and is nonzero on V, because it is positive on a marked row. So dim E_t + dim F_t ≥ d + 1. Integration gives ∫₀¹ #{c_i < t} dt = Σ(1 − c_i), which yields (3). For 3n−1 this form can vanish (section 5). |
| 5 | §3: H_* = 2^{5DL₀}, (4) ½L ≤ log₂H(z) ≤ 3L, H_** = 2^{8D²L₀}, log₂H_** ≤ L/M | **correct** | Exact: D! < 2^{3D²G} and 8D²·M ≤ D^{20}. |
| 6 | §3: the binary basis F_i has 2-integral coefficients, det ±1, and (5) v₂(F_i(z)) ≥ (w_i − 1/M)L | **correct** | Each F_i combines U₁, …, U_i, whose weights are at least w_i, with coefficients of 2-adic size at most H_**. For endpoints, j ≥ t_j·L because rounding is downward. |
| 7 | §4: one exponent system for the whole tail; Σβ ≥ d + 1/16 | **correct** | Linear in W, so I checked exactly at W = 0 and W = 3 + 5/M for all 2 ≤ d ≤ D ≤ 100. The worst case needs ½ ≥ 16d/M + W/16 + 5/(16M), and the right side is at most 0.21. The rounding margins 6/M and 4/M are generous, since the true errors are below (1+α)/M. u_i + v_i = c_i for endpoints, and b ≤ ½ for x. |
| 8 | §5: EF Theorem 3.3 with ε = 1/16 and R ≤ 2d gives m₁ ≤ 2^{22D} and ω₁ ≤ 48D·ln(6D) < G/6; threshold met | **correct** | Exact check D ≤ 100. D^{14} ≤ 2^{7D} holds with equality at D = 4. |
| 9 | At most one row per interval, because log-heights grow by a factor ≥ G/6 > ω₁ | **correct** | — |
| 10 | A(d) = 2A(d−1) + 1 + 2^{22D} ≤ 2^{24D}; total ≤ 2^{54D} | **correct** | 2^{52D} already suffices. |
| 11 | §7: cycle reduction | **correct** | Identical to W139 §5 (rows 10–11 there). |
| 12 | (1): log P ≤ 6m/r + 2^{60D} | **correct** | Exact for D ≤ 100. |
| 13 | Rate log P ≪ m / log m via r = ⌊log₂m/240⌋; equivalently m ≫ log P·log log P | **correct** | Valid from m ≥ 2^{240} ≈ 10^{72}. The additive term is at most 2^{120}·√m (exact algebra). |
| 14 | "Too large to improve small-cycle searches" | **correct, understated** | (1) beats Simons–de Weger only for m ≳ 10^{543} (best r = 14). See section 4. |

**First invalid implication in W140:** none.

## 4. Does any effective version beat Simons–de Weger 3(d)? (task 2)

Simons–de Weger's Theorem 3(d) for m ≥ 131,993,765 gives K < 15.108·m·δ^m and L < 8.8372·m·δ^m with δ = log₂3. So ln P < m·ln δ + ln m + 3.18, where ln δ = 0.46056. The effective bounds have the form ln P ≤ c·m + C_r and win once (ln δ − c)·m > C_r. Results (`crossover_sdw.py`, 60-digit decimal):

| Reading of the proof | c (per local minimum) | W139 crossover | W140 crossover |
|---|---|---|---|
| A. As written, (1) | 6/r (best r = 14) | m ≈ 10^95,719 | **m ≈ 10^543** |
| B. The documents' own chain before rounding up to 6 | 2·ln 3/r (best r = 5) | 10^10,882 | 10^199 |
| C. Same proof, without the "½·log P" step | ln 3/r (best r = 3) | 10^4,048 | 10^133 |
| D. C plus the sharp normal-batch factor 1 + 2·log₂(3/2) ≈ 2.17 instead of 3 | ln 2.17/r (best r = 2) | 10^1,963 | 10^100 |

**Answer:** no effective version beats Simons–de Weger 3(d) for any realistic m. The crossover is m ≈ 10^543 as W140 is written, and at least 10^100 under every reading. For comparison, at today's frontier m = 92, Simons–de Weger gives P < 10^20.7, while W140 (r = 1) gives only ln P ≤ 552 + 2^240, so P < e^{10^72}. The bottleneck is the count of exceptional ranges, which is at least 2^{54D} ≥ 2^{216}. Any route that wants usable numbers must replace the Subspace-Theorem count by a finite computation over the relevant range. That is exactly what the 2026 few-rise bounds do (section 6).

## 5. Sign-blindness test (3n−1 mirror)

- **Does the argument hold verbatim for 3n−1? No.** For T(x) = (3x−1)/2 the identity becomes x − Σ(R_s − R_e) = R_L·T^L(x) (exact check, 4,000 words). Everything else carries over unchanged: S is still nonzero with 2-adic valuation ≥ L, the height bounds hold, and so does the Subspace bookkeeping.
- **Where the sign enters, exactly once per document:**
  - In W139 §3, last paragraph: "the left side retains all of x, positive completed odd-run differences, and at most one additional positive start".
  - In W140 §2: "Evaluation on any marked row is strictly positive".
  - For the mirror the projected or common form is x − (positive terms). At x = 1, which is odd forever under 3n−1 ((3·1−1)/2 = 1), it equals 1 − R₀ = 0 (`exceptional_and_sign.py`). Over random real 3n+1 rows and all cuts its minimum is positive. Over 3n−1 rows it reaches 0.
  - The negative Collatz fixed point −1 gives −1 + R₀ = 0 too, which is why positivity of x matters.
- **The counting lemma (2) is false for the mirror, as it must be.** For 3n−1, every length L is exceptional with witness x = 1 (all L ≤ 64 for r = 1 and all L ≤ 48 for r = 2, by exhaustive search), so G-separated lists are unbounded. For 3n+1 the exceptional lengths stop early. For r = 1 the largest up to L = 64 is 8, witnessed by x = 15. For r = 2 the largest up to L = 48 is 20, witnessed by x = 1023. For r = 3 every L ≤ 26 is still exceptional, consistent with the slow decay the N189 report found. All of these lie in W139's short band [1, G), since G = 4¹⁰ ≈ 10⁶ for r = 1.
- **Second sign-dependent step:** the batch bound (8) uses "an odd run of length j needs 2^j ∣ x+1". Under 3n−1 this becomes 2^j ∣ x−1, which fails at x = 1 with an infinite run.
- **The mirror's cycles** {1} (P, m) = (1, 0), {5, 7, 10} (3, 1) and the 17-cycle (11, 2) trivially satisfy the final inequality (1), so they cannot test it. The test bites at the lemma, and the lemma fails for the mirror exactly where the proof uses positivity.

## 6. What a dedicated worker should own next (task 3), after checking Hercher 2023 and 2026 prior art

**What Hercher 2023 proves.** No m-cycles for m ≤ 91, at X₀ = 704·2⁶⁰ ≈ 2^69.46. The method bootstraps a lower bound on K with continued fractions against Simons–de Weger's upper ceiling K < 1.4784·m·δ^m. The published chain is K > 5.2·10¹⁵, 3.97·10¹⁷, 4.64·10¹⁸, 2.74·10¹⁹, 7.76·10¹⁹, 2.05·10²⁰, then 7.94·10²¹ > 2.2·10²⁰. Corollary 24 gives K bounds for larger m. Remark 25 says only that a larger X₀ gives "slightly better results", without computing them. Corollary 29: K ≥ 1.375·10¹¹ from X₀ = 1536·2⁶⁰. The 14 June 2026 corrigendum repairs an inequality in Theorem 21 and keeps m ≤ 91.

**Ideas that are not new or not useful:**
- (a) *Re-run Hercher at 2⁷¹.* Benedict's repository reports that 2⁷¹ alone does not raise 91 (m ≤ 92 would need about 2^73.9).
- (b) *Combine W138–W140 with the Lean m-cycle machinery.* Section 4 shows the effective constants are vacuous below m ≈ 10^100.
- (c) *Raise m by grouping runs.* Already done in finite-range, effective form. Alick (2026, Lean, unrefereed) gets m ≥ 102 from Barina's 2⁷¹ and Rhin's bound. His new ingredient is a **two-rise bound**: for odd n < 2^N, the first two ascending runs have total length at most B₂(N) ≈ N + small (e.g. B₂(74) ≤ 84), by a finite 2-adic computation for N ≤ 23,446. That is the effective, finite-range analogue of W138's lemma with r = 2, restricted to rises. Marshall (2026, Lean) uses a three-rise bound to reach m ≥ 112 and reports m ≤ 127 computed. Further unrefereed claims reach 122, 130 (Daley, RW29), 137 and 169.

**Recommendation: one question, owned end to end.**
*"Do the refereed inputs (Barina's 2⁷¹ verification, Rhin 1987, Hercher plus corrigendum) really give m ≥ 112 through the three-rise bound? If so, lift C07 from 91 to 111 with an independent certificate."* This is a verification task, not new mathematics. I found no new theorem-level cycle question within reach that five or more 2026 groups are not already chasing. But it is the most likely way to change a number on the map, and it resolves a live conflict: Benedict says Hercher's method needs about 2^77 for m ≤ 101, while Alick and Marshall get past it with the rise bounds.

- **Deliverable**, in four checkable parts:
  1. An independent exact-integer program computing B₂(N) and B₃(N) by 2-adic tree search. It must match the Lean data tables for every N it covers. The calibration seed `few_rise_seed.py` gives brute-force values for N ≤ 22, e.g. B₂(22) = 26 and B₃(22) = 28. The definitions must first be matched to the sources.
  2. A re-implementation of Hercher's Theorem 23 bootstrap that **reproduces his published chain at X₀ = 704·2⁶⁰** to three digits (5.2·10¹⁵ … 7.94·10²¹). This is the calibration gate.
  3. The same bootstrap at X₀ = 2075·2⁶⁰, plus the rise-chain argument, listing the surviving (m, K) shapes for each m ≤ 111 and the reason each one dies.
  4. A one-page note on whether each 2026 claim follows from these refereed inputs alone.
- **Falsification tests:**
  - (i) Any N where the independent B₂ or B₃ exceeds the published table.
  - (ii) Any m ≤ 111 with a surviving shape below the Rhin ceiling.
  - (iii) Failure to reproduce Hercher's chain, which means the tool is wrong and nothing else counts.
- **Sign test (built in):** B_k(N) is infinite for 3n−1 (start 1), and X₀ is specific to 3n+1 (the mirror has cycles at 5 and 17 below any X₀). The argument therefore cannot transfer to the mirror.
- **Do not** assign a worker to tightening W139/W140's constants. Even a 2^{100}-fold improvement leaves the crossover above 10^70.

## 7. Numbers and thresholds: what stands

| Number or claim | Status |
|---|---|
| W139: (2) D^{70D²}; D^{64D}; (400D³)^{3D}; 4D² systems; G = D¹⁰; η = 1/(10D); ε = 1/(128D); (1) log P ≤ 6m/r + D^{72D²}; 0.1152 in §6 | **All correct** (exact check, r = 1…49; exponent margins beyond). **Proved**, conditional only on refereed theorems. Superseded by W140. |
| W140: 2^{28D} profiles; 2^{22D} intervals; ω ≤ 48D·ln 6D; A(D) ≤ 2^{24D}; 2^{54D}; (1) log P ≤ 6m/r + 2^{60D}; 2^{120}·√m at r = ⌊log₂m/240⌋ | **All correct.** **Proved**, conditional only on refereed theorems. |
| h₀ ≤ 100·ln(P+1) | **Correct** (actual h₀ ≤ 20.73·ln P + 9.88). |
| (8): L ≤ 2^{r+2}h | **Correct** (loose; 3(2^r − 1)h holds). |
| Asymptotic rates: log P ≪ m·√(log log m/log m) (W139) and log P ≪ m/log m (W140) | **Correct, effective, numerically vacuous:** they start at m ≳ 10^{50,670} and m ≥ 10^{72}, and beat Simons–de Weger only at m ≈ 10^95,719 and 10^543. |
| Verification thresholds 2075, 3781, 28955, 44247 (units of 2⁶⁰; N13, Cycles.lean F1–F6), and the later 2727, 31917, 2323 (CyclesGrid.lean) | **Untouched.** W139/W140 say nothing about verification levels. **They do not let the project replace 3781 by 2331**, or change any F-bound. |
| Minimal number of local minima (C07: m ≥ 92) | **Unchanged** by W139/W140. |

## 8. Reproduction (all in `experiments/reviews/review-cycle-route-W139-W140/`)

Neither document contains a script. All scripts below are mine. Outputs are saved as `out_*.txt` beside them. Run with `python3 <script>`. No packages are needed beyond the standard library.

| Script | What it checks | Result (time) |
|---|---|---|
| `constants_check.py [DMAX]` | Every numerical inequality in W139 §§2–6 and W140 §§1–7, for each even D = 2r+2 ≤ DMAX (default 40; run at 100), using exact integers and Fractions with rational upper bounds for logs. Also h₀ ≤ 100·ln(P+1) from Simons–de Weger Corollary 13 | **ALL CHECKS PASSED** for r = 1…49. h₀ ≤ 20.725·ln P + 9.878. (0.1 s) |
| `batch_and_charging_check.py` | (a) the batch bound (8), exhaustive over odd x < 2²⁰, r = 1…4; (b) the record-charging inequality on 300 real orbits per (r, G), with small G = 2, 4, 16 | (a) 0 violations; worst L/h = 2.5, 3.5, 4.5, 5.5. (b) charging bound never exceeded; minimal slack −9.5 in ln. (4 s) |
| `exceptional_and_sign.py` | Identity (3) in exact rationals (both signs); exhaustive exceptional lengths (r = 1 to L = 64, r = 2 to 48, r = 3 to 26) for 3n+1 and 3n−1; the W139/W140 positivity form on real rows | Identity: 0 mismatches. 3n+1: largest exceptional L is 8 (r = 1) and 20 (r = 2); for r = 3, all L ≤ 26. 3n−1: every L exceptional (x = 1). Early form: min > 0 for 3n+1, = 0 for 3n−1 (x = 1) and for Collatz at −1. (17 s) |
| `crossover_sdw.py` | Crossover with Simons–de Weger 3(d) under readings A–D, optimised over r ≤ 60 | Section 4 table. (0.5 s) |
| `few_rise_seed.py` | Calibration seed for the recommended task: brute-force B₂(N), B₃(N) for N ≤ 22; mirror remark | B₂(N) − N ∈ [0, 6], B₃(N) − N ∈ [0, 9] for N ≤ 22. (4 s) |

## 9. Corrections for the author

1. **Supersession.** Mark W139/N193 as superseded by W140/N194, which has the better rate and smaller constants. Keep W139 only for the reconstruction-from-shorter-rows device, which W140 reuses.
2. **State the crossover.** Add to both documents: "this beats Simons–de Weger Theorem 3(d) only for m ≳ 10^543 (W140) / 10^95,719 (W139); it gives no usable threshold." Add the onsets: m ≥ 2^240 for W140's rate, m ≳ 10^{50,670} for W139's.
3. **Notation.** EF's "D" in (3.2) and (3.9) is the field-degree bound, equal to 1 here. Rename the documents' D = 2r+2, or add a footnote.
4. **Simons–de Weger input.** Say "Corollary 13, valid for every nontrivial cycle since x_min > X₀ (their Lemma 8)". Note that the actual bound is about 21·ln P, not 100·ln(P+1).
5. **Sign remark.** Add one sentence to each: positivity is used exactly at W139 §3 (last paragraph) / W140 §2 (rank gain), and the counting lemma is false for 3n−1 (start 1).
6. **Prior art for the cycle side.** Cite the 2026 few-rise bounds (Alick two-rise: m ≥ 102; Marshall three-rise: m ≥ 112; both Lean, unrefereed) as the finite-range effective counterpart of W138's grouping. Then readers see why W139/W140 are of asymptotic interest only.
7. **N193/N194 text.** "Independent local audit passed" can now point to this report. Keep "no practical small-m bound".

## 10. Plain-language summary

1. **The claim.** In any hypothetical loop of 3n+1 numbers, the loop's length can grow only a little faster than its number of "valleys" (local minima), and W140 now gives a formula with explicit constants for how much faster.
2. **Is it right?** I checked every step and recomputed every constant exactly, and found no mistake. The hard ingredient, a 2013 theorem from the Annals of Mathematics, is quoted correctly.
3. **Is it useful?** Not for any loop we could ever meet. The constants are so large that the new bound beats a 2005 bound only for loops with more than about 10^543 valleys. Today's records rule out loops with up to 91 valleys (refereed), or up to 111 (computer-checked, not yet refereed).
4. **The 3n+1 versus 3n−1 test.** Passed. The proof uses the "+1" at one clearly marked step, and its key lemma is false for the twin rule 3n−1, as it must be.
5. **Thresholds.** No threshold changes: 3781 stays 3781, and nothing gives 2331.
6. **Next step.** Rather than polishing these constants, independently check the recent 2026 claims that loops need at least 102 or 112 valleys, and, if they hold, raise the project's own number from 91.
