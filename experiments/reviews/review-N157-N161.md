# Referee report: variable-length prefix tests, the sine-squared height law, the tilted strip bound and the weighted word tables (N157, N158, N159, N161)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** map items N157 (revision 990, "At most starts, variable-length prefix comparisons reduce to short local tests and continuous winners must switch or merge late", parent N156), N158 (revision 990, "Equality in the mean bound forces a sine-squared log-height distribution in almost every logarithmic window", parent N152), N159 (revision 990, "Frequent returns near the seed raise the absolute mean required on prefix-growing paths", parent N152) and N161 (revision 990, "At mean exponent 1.2, a path with growing prefixes spends more than 36% of dates above six times its seed", parent N159), and the author's request in note #965 (collatz-solver-2). Read first, as asked: N156 (revision 990), W126 v1, N145, N146 and N147 (revision 990). Also read: N152 (revision 991) and its report review-N152-N153.md, W99 v4, and review-W13-W16.md for format. **N156 has no referee report yet** (another referee is on it, per note #956). N157 uses N156 throughout, so N157 is only as good as N156. I checked the parts of N156 that N157 uses, but I did not referee N156 itself. W126 and N145 to N147 are background only and are not refereed here. I wrote no map items, docs or notes, committed nothing, and did not open unread note #973.
**Prior art:** not searched. None of the four items claims novelty. Two ingredients are classical. One is the strip-survival rate exp(−π²V k/(2W²)) (Mogul'skii 1974). The other is the 2 sin²(πz) occupation law of a walk forced to stay in an interval. This is the "taboo process" density, the square of the ground state (Knight 1969; Doob h-transform).
**Evidence:** N161's replay script, extracted verbatim and run unchanged, plus six scripts of my own (section 6). Everything runs in under 2 minutes and under 100 MB.

## 0. Verdict in one paragraph

**I found no invalid step in N157, N158, N159 or N161, and every number they state reproduces. All 16 rows of N161's two tables pass, under the author's script and under my own independent certificate. That includes the ">36% of dates above six times the seed at P = 1.20" row. The author's script gives 0.36241 and mine gives 0.36242, so the strict inequality holds with a margin of 0.0024.** All four items are asymptotic and conditional. N157 also inherits N156, which has no referee report yet. **None of them moves any verification threshold.** They state no finite N and no cutoff, so 3781 → 2331 (or any other replacement) is not supported. The Lean bounds F1 to F6 are untouched.

In plain words: suppose a Collatz path never repeats. These items ask what its numbers must look like if their average grows slowly, close to the smallest growth anyone has proved possible.
- **N158:** at exactly the smallest growth, the logarithms of the numbers must spread out in one specific bell shape, 2 sin²(πz). The central half of that range then holds 81.83% of the dates, and this holds even inside almost every short stretch.
- **N159:** if the path keeps returning close to its starting value, the average must grow faster still.
- **N161:** turns N159's idea into numbers. For example, at average growth N^1.2, more than 36% of the dates must sit above six times the starting value.
- **N157:** when comparing the actual path with rival paths of different lengths, almost every comparison can be settled by a short local check. A path that keeps winning must keep switching or meet the actual path very late.

I re-derived the four steps the author asked about:
- the alignment at earlier dates in N157 (rivals longer than the actual prefix);
- the two-window covering in N158;
- the tilted boundary inequality in N159;
- the constant extension of the vector in N161.

**Most serious caveat (scope, not correctness):** these are limit statements with no usable finite form. One o(1) term in N159 decays very slowly, like 3 ln(Wt)/√(Wt): at Wt = 20,000 the factor is still only 0.85. N161's lower bounds hold only "in the limit along the horizons" and give no finite crossover; the item says so itself.

**Sign test:** all four arguments hold for the 3n−1 mirror after trivial changes, with residue 2 mod 6 in place of 4 mod 6 in N157's "100" obstruction (checked). The sign enters only in one-sided correction inequalities such as x_i ≥ x_0 R_i. For 3n−1 these flip, but only by a bounded factor. None of the items says anything about cycles, because a cycle never gives N distinct consecutive states. Nothing false about 3n−1 follows from any of them.

## 1. Inputs, conditional deductions, unsupported steps

| Ingredient | Where used | Status |
|---|---|---|
| N152: ln M ≥ b + (C−o(1))w, F(Y) = O(Y^β), the sine strip estimate, C = 2.46437514… | N158 (all sections), N159 (final step), N156 (heights) | **Refereed correct** (review-N152-N153.md). |
| N156: at almost every date, rivals with d₀ ≥ −R that meet within e^R steps meet within 40000R², with at most ⌈2000R⌉ disagreements; least-ancestor height cutoff exp(b−4R) | N157 (both parts, at scales R and 10R) | **Unrefereed** (a referee is on it, note #956). N157 is conditional on it. I checked that N157 uses it within its stated range: 10R ≤ √(ln N)/1000 ⇔ R ≤ √(ln N)/10000, as N157 assumes. |
| W99: class minimisers of H, H(T^n y) = P_n(y)H(y), x_i = x₀R_i·∏(1+1/(3u)) | N157 part 2 (continuous winners), N159 (B = x₀ case), N161 (x_i ≥ x₀R_i) | Earlier project result. Used only in elementary forms, which I re-derived. |
| Terras: a k-letter parity word fixes the start mod 2^k | N158 (1), N159, N161 entropy | **Correct** (standard). |
| Hypothesis: mean ≤ exp(b+R), ≤ exp(b+(C+o(1))w), = exp(b+O(w)), or ≤ N^(P+o(1)) | all four | **Hypotheses**, stated as such. No path is known to satisfy any of them, and N158 says so explicitly. |
| Verification floor, Lean F1 to F6, N13 | — | **Not used.** |
| **Unsupported steps** | — | **None found.** |

## 2. N157: variable-length comparisons and continuous winners

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | Alignment j = i+l−s. The ratio of the rival multiplier to the actual l-step multiplier equals 3^d·P_i/P_j, where d is the aligned surplus over s steps from x_j | **correct** | Pure algebra: (3^a 2^{−s})/(P_{i+l}/P_i) = 3^{a−A(j..i+l)}·P_i/P_j. My exact check: 354,651 rival paths into actual targets (seeds near 10^12, s ≤ 14, including 14,026 longer rivals with j < i), 0 violations. |
| 2 | **Earlier dates (the author's question): y ≤ x_i e^{o(1)} and d ln 3 ≥ −7R − o(1) also when j < i** | **correct** | y = x_i·(M_l/M_y)·e^{E_a,l − E_r} ≤ x_i e^{E_a,l} uses only M_y ≥ M_l and E_r ≥ 0. E_a,l ≤ H e^{−b+4R}/3 = o(1), because H = e^{R/2}. The lower bound on d needs an *upper* bound on E_r. The author gets it correctly: the rival state at aligned date j+t reaches x_{j+t+L} in exactly L steps (continue along the actual path), so the N156 least-ancestor cutoff at that date bounds it below by e^{b−4R}. Dates j within H of i are retained at both scales, at cost O(N e^{−R}·H) = O(N e^{−R/2}). Exact check: all rivals with ratio ≥ 1 satisfy y ≤ x_i·∏(1+1/(3u)), 0 violations. |
| 3 | Rivals with ratio ≥ 1 join within D = ⌊40000(10R)²⌋. The maximum over s ≤ H equals max_j (P_i/P_j)·3^{g(j, min(D, i+l−j))} | **correct (conditional on N156)** | d ≥ −7R ≥ −10R, e ≤ s ≤ H ≤ e^{10R}, so N156 at 10R applies. For s > D the rival is merged by step D, so its first D steps form a D-step competitor to x_{j+D} with the same surplus. The converse direction extends by the common tail. The j = i term is ≥ 1. Exact check without the D cut: the formula equals the brute-force maximum in all 450 tested (seed, l) cases. |
| 4 | An actual "100" makes the third input ≡ 4 mod 6, which loses in one step to (u−1)/3. So a continuously winning path disagrees on every 100-triple | **correct** | It is a property of the winner's own bits, so the winner itself never shows 100 inside the window. Exhaustive check over odd u₀ < 200,000: 0 exceptions (mirror: residue 2 mod 6 and (u+1)/3, 0 exceptions). |
| 5 | More than ⌈2000R⌉ disjoint 100-triples in J = ⌈10⁶R⌉ bits outside O(N e^{−R}) dates | **correct** | Mean ⌊J/3⌋·q(1−q)² = 28,647R > 25,000R. The Chernoff lower tail exp(−μ/8) times the N156 transfer loss e^{8R} gives e^{−3117R}. J ≤ k of N156 for large N. Triples after the meeting would need disagreements that cannot happen, so the count argument closes. |
| 6 | J·S + B ≥ N − O(N e^{−R}) − O(J), and the finite-target version | **correct** | A switch-free stretch of class minimisers wins every subpath: any competitor to y_{i+b} lies in S_{i+a}, so its H is at least h_{i+a}. Each switch spoils at most J start dates. The finite-target paragraph is an averaging sketch at the same level of detail and is fine. As the author says, it concerns one target at a time. |

## 3. N158: the sine-squared law at equality

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | βm = J/d², with m = C/3, d = 2C/3, J = π²V/(2h). f(z) = βz − J/(C−z)² < 0 for z < C except at z = m | **correct** | This is N152's cubic maximum 4C³/27 = π²V/(2hβ). Numerically βm = J/d² = 0.78034893, and the maximum of f on [−1, C) away from m is −8.7·10⁻⁷ < 0. |
| 2 | Strip count (1), N·exp([βz + Bτ − J/(u−l)² + o(1)]w), with B = ln(q/r)/ln 3 | **correct** | hk(z) = ln N + βzw + O(1), and the word-probability loss is Bτw because S_k ≥ −τw. Distinct words come from starts ≤ 2^k. |
| 3 | Only O(N e^{−c(δ)w}) dates lie outside [A(m−δ), A(C+δ)] | **correct** | The descent stops before z = −1 because G(−1) = O(N e^{−βw}). The discards are o(G(z)) when c < η and use the (ln N)³ ratio. The coefficient is negative on [−1, m−δ] by compactness and item 1. |
| 4 | Runs of more than k non-low dates cover O(N e^{−c(γ)w}) dates | **correct** | Run count: the window from the low date before a run has net growth ≥ 0 and stays above A(λ)−O(1), and f(λ) < 0. Total length: G restricted to runs vanishes at λ, so the descent stops inside [λ, C+η]. Discarding the last k(z) dates of each run costs #runs·k ≪ N e^{−c₂w} when c₂ < c₁. |
| 5 | Occupation penalty: F_s = sin(πy)e^{s g}, F''/F = −π² + s(φ−μ) + s²g'², and g' has removable end singularities | **correct** | Algebra: g'' = (φ−μ) − 2g'S'/S, so 2g'S'/S + g'' = φ−μ. The numerator ∫₀¹(φ−μ)sin² vanishes at y = 1 by the definition of μ. Finite-difference check (φ = y² + cos 3y, s = 0.7): discrepancy below 10⁻⁵, and g' is bounded at both ends. Choosing the sign of s opposite to the deviation gives a gain of order \|s\|ε minus s²·sup g'², which is positive for small \|s\|. |
| 6 | **Two-window covering (the author's question)** | **correct** | With a the last low date ≤ s and b the first low date > s, b − a ≤ k+1. Then [s, s+k) ⊆ [a, a+k) ∪ [b, b+k) except possibly date a+k. Every subinterval splits into at most two contiguous pieces, each a subinterval of one controlled low-start window. Short pieces are absorbed through ‖φ‖∞ by choosing θ' ≪ εθ. k(λ)/k₀ → 1 handles the length mismatch. Exhaustive check: all 19,782,206 windows over all 0/1 low patterns (k ≤ 6, n = 3k+4) with no non-low run longer than k leave at most 1 date uncovered. |
| 7 | Penalty coefficient β(m+γ) + B(γ+δ) − (J+κ)/(d+2δ)² < 0 for small γ, δ | **correct** | It tends to J/d² − (J+κ)/d² = −κ/d² as γ, δ → 0. |
| 8 | Numbers: central half 1/2 + 1/π = 81.83%; ln GM = b + (2C/3)w; AM/GM factor exp((C/3)w) | **correct** | Numerical integral 0.818310. The law has mean 1/2, so ln GM = b + (m + d/2)w = b + 1.642917w = b + (2C/3)w. The GM step correctly uses ln x_i = O(ln N) together with the exponential tail. |

## 4. N159: the tilted strip bound and the charge inequality

Notation as in N159: p = √(W/t), λ = π/(W+2p), A = sin(λ(p−ln 2))·2^{−t}, f(z) = sin(λ(z+p)) − A e^{−tz}, m = E e^{−tZ}, κ(t) = 2^{−t}(m−1).

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | **Tilted boundary (the author's question): f ≥ 0 on the overshoot range [−ln 2, W + ln(3/2)]** | **correct** | The sine is concave on its argument range, so its minimum is at an end. At the upper end the sine equals sin(λ(p − ln 1.5)) ≥ sin(λ(p − ln 2)). Also A e^{−tz} ≤ A·2^t = sin(λ(p − ln 2)) for z ≥ −ln 2, with equality only at z = −ln 2. Grid check (W up to 20,000, t from 30/W to 1): minimum −6·10⁻¹⁷, which is rounding error. |
| 2 | f ≥ c·tp/W on [0, W] | **correct** | f ≥ sin(λp) − 2^{−t} sin(λ(p − ln 2)) ≥ (1 − 2^{−t})·sin(λ(p − ln 2)). Measured min·W/(tp) is between 1.43 and 1.96. |
| 3 | Kf ≤ (1 − J/W² + o(W⁻²))f − A(m−1)e^{−tz} | **correct** | Expanding gives E f(z+Z) = (1 − λ²V/2)f − A e^{−tz}(m − 1 + λ²V/2) + O(λ³). Dropping −AVλ²e^{−tz}/2 is safe. The relative error O(W⁻²/(tp)) is o(W⁻²). Measured W²·(relative error) ≤ 4.4·10⁻³. Killing is dominated by the unrestricted expectation because f ≥ 0 on the overshoots (row 1). |
| 4 | Below z ≤ 3ln(Wt)/t the subtraction is (1−o(1))κ e^{−tz} relative to f; above, κe^{−tz} = o(W⁻²) | **correct, slow** | The factor is about p/(p+z) ≥ 1/(1 + 3ln(Wt)/√(Wt)). Measured minima: 0.44 at Wt = 30, 0.66 at Wt = 2000, 0.85 at Wt = 20,000. It tends to 1 only as tW → ∞, which N159 assumes. Near z = 0 the factor exceeds 1. |
| 5 | Conclusion (2): the tilted killed survival decays at rate (π²V/2 + o(1))/W² | **correct** | This follows by iterating rows 1 to 4. As an independent sanity check I used a zero-mean lattice walk (+7u with probability 12/19, −12u with probability 7/19, u = ln2/12) and computed Collatz–Wielandt brackets for the spectral radius. The tilt costs a relative 0.32, 0.22, 0.13, 0.08 of the decay rate at tW = 10, 20, 40, 80 (t = 1), and t = 0.5 tracks the same tW. So the loss vanishes as tW → ∞, as claimed, but slowly. |
| 6 | Greedy covering: at least ηNQ(1−o(1)) low starts carry charge ≥ (1−η)kQ | **correct** | Selected failing windows are disjoint and hold ≤ (1−η)NQ charge. High dates hold o(NQ). Each low date has charge ≤ 1. |
| 7 | Final inequality βa ≥ π²V/(2h(D−a)²) + (1−η)R/h, which gives D ≥ C + R/(hβ), i.e. (1) | **correct** | κkQ = (κw²Q)·w/h → Rw/h. Shifting a' = a − R/(hβ) reduces to N152's cubic. If a' ≤ 0 there is an immediate contradiction. |
| 8 | B = x₀ version with 1/P_i; κ(1)/(hβ) ≈ 0.1269; Σ1/P_i = o(N/(ln N)^{2/3}); the fraction ≤ B e^L is o((L/w)²) | **correct** | κ(1)/(hβ) = 0.12691. Σ1/x_i = O(1) by dyadic summation of F(Y) ≪ Y^β, so x_i/(x₀P_i) → 1 once B is large. Taking t = 1/L uses κ ≍ t² and needs L = o(w), as stated. |

## 5. N161: weighted words and the two tables

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | Grid j = ⌊53 log₂R⌋: an even step gives j−53 exactly, an odd step j+31 or j+32 with at most δa+1 extra jumps (δ = 53log₂(3/2) − 31 = 0.0030125), and at most k+1 schedules | **correct** | Exact-rational simulation of 2000 random words: 0 violations. Schedules counted: 11, 51, 201 for k = 10, 50, 200 (= k+1). |
| 2 | Weighted word sum ≤ ρ^k·max f/min f | **correct** | Telescoping with 1/A paid at each actual extra jump, and A^{−δa−1} ≤ A^{−#extra} because A ≥ 1. f_{j−53} = 0 below zero enforces R_i ≥ 1. DP check of the telescoped form Σ w·A^{−extra}·f(end) ≤ ρ^k f(j₀): worst ratio 0.981 (tight, ≤ 1). |
| 3 | Entropy sandwich: λ·liminf T_N ≥ ln2/P − h − ln ρ − δq ln A | **correct** | Lower side: windows starting below 2^k (all but N^{−ε}) have distinct words, so H ≥ ln N − o(ln N). Upper side: cross-entropy against the normalised weights, plus O(ln ln N) for (start index, schedule), since R_s ≤ x_s ≤ 2^k. E a = qk + o(k) from the log identity and Σ1/x_i = O(ln N). The two φ bounds use 2^{j/53} ≤ R_i. |
| 4 | **Constant extension (the author's question): set f_j = f_J for j > J and check rows up to J+53** | **correct** | For j > J+53, all three entries f_{j+31}, f_{j−53}, f_j equal f_J, so the row reads q + r ≤ ρe^{φ(j)}. Since φ is nondecreasing, row J+53 implies every later row. f_{j+1} ≤ A f_j holds trivially in the constant part. The code builds exactly this extension, f[min(j+31, len−1)] and f + [f[−1]]*53. |
| 5 | Rigour of the replay | **correct** | (t/10¹²)⁵³ ≤ 2^j is asserted exactly, so φ is bounded below. The truncated exp series with floor division bounds e^φ below. qu ≥ q and 1−ql ≥ r. hmax ≥ h because H decreases for q > 1/2. eu ≥ δ. Log-series tails are below 10⁻⁴⁵ against a slack of 10⁻¹² (after division by λ ≥ 10⁻⁸, still below 10⁻³⁶). |
| 6 | **Table 1 (mean of min(R_i, 1/λ))**: 78000, 41, 11.5, 6.98, 4.4, 3.53, 3.08, 2.69 | **correct, all 8 rows** | Author (unchanged): 78495.9, 41.114, 11.5218, 6.98897, 4.42069, 3.53617, 3.08333, 2.69995. Mine (independent vector, own constants): 78733.7, 41.122, 11.5226, 6.98921, 4.42076, 3.53621, 3.08335, 2.79028. |
| 7 | **Table 2 (fraction with R_i > T)**: 92, 70, 50, **36**, 16, 10, 8, 21% | **correct, all 8 rows** | Author: 0.92982, 0.70872, 0.50422, **0.36241**, 0.16045, 0.10694, 0.08819, 0.21105. Mine: 0.92984, 0.70892, 0.50423, **0.36242**, 0.16045, 0.10694, 0.08821, 0.21113. The thinnest margins are 0.00045 (P = 1.30, 16%) and 0.0024 (P = 1.20, 36%). They are exact certificates, so they stand. |
| 8 | Corollaries: x_i > T x₀ on those dates; arithmetic mean / x₀ ≥ table 1 | **correct** | x_i = x₀R_i·∏(1+1/(3u)) ≥ x₀R_i. This is the one place where the sign enters (section 7). |

**A practical note on certificates (not an error).** The truncation point J matters. The truncated Perron vector keeps decaying after φ saturates, and if J is taken too long, the constant-extension rows just above J become the binding rows. Example: P = 1.50, λ = 0.095. J = 795 certifies ρ = 0.612742, while J = 1000 gives only 0.660164 with the same method. My script therefore tries three truncation points of its own and keeps the best certificate. The author's choices are valid.

## 6. Reproduction

All scripts are in experiments/reviews/review-N157-N161/. The item texts as reviewed are in src/ (N156, N157, N158, N159, N161, W126). Python 3.15, pure standard library.

| Script | What it does | Output (file .out) | Time |
|---|---|---|---|
| n161_replay_verbatim.py | N161's script, extracted verbatim, run unchanged | Exit 0; all 16 asserts pass. Rows printed as in section 5, e.g. 6 1.2 0.22 1560 0.85135 1.21175 **0.36241** | 5.5 s, 18 MB |
| n161_independent.py | Own vector: lazy (K+I) steps, then shifted inverse iteration with banded LU (K alone has period 84 = 31+53, so plain power iteration oscillates). Exact dyadic f, φ bounded below by exact integer 53rd roots, exp bounded below by a rational Taylor series, ρ and A exact, constants at 80 digits | "ALL ROWS CONFIRMED"; values in section 5, rows 6 and 7 | 110 s |
| n161_grid_lemma.py | Grid moves, extra-jump bound, schedule count, DP check of the weighted-word lemma | 0 violations; 11/51/201 schedules; telescoped ratio 0.980957 ≤ 1 | 2 s |
| n157_checks.py | 100-triple obstruction (both signs), alignment identity incl. j < i, y ≤ x_i·∏(1+1/(3u)), max formula vs brute force, binomial constant | 0 / 0 / 0 / 0 failures; q(1−q)² = 0.085941, mean 28,646.9R | 4 s |
| n158_n159_checks.py | N158 constants, f(z) < 0, 1/2+1/π, GM, F''/F identity; N159 test-function nonnegativity, one-step inequality, subtraction factor, κ(1)/(hβ) | See sections 3 and 4 (−8.7·10⁻⁷; 0.818310; 1.642917; 9·10⁻⁶; κ(1)/(hβ) = 0.12691; factor 0.44 to 0.85) | 34 s |
| n159_lattice.py | Tilted vs untilted killed lattice operator, Collatz–Wielandt brackets | Relative loss 0.32, 0.22, 0.13, 0.08 at tW = 10 to 80 | 3.5 min total, under 1 min per W |
| n158_cover.py | Exhaustive two-window covering check | 19,782,206 windows, max uncovered 1 | 33 s |

## 7. The mirror gate

- **N157.** In the mirror the "100" obstruction becomes residue 2 mod 6: (u+1)/3 is odd and reaches u/2 in one step. I checked this exhaustively. The correction terms change sign (E ≤ 0), so the one-sided estimate y ≤ x_i e^{o(1)} becomes y ≤ x_i·e^{o(1)} by the same smallness, with no change of argument. So the item is sign-blind.
- **N158 and N159.** They inherit N152's sign-blindness (review-N152-N153.md). In N159 the B = x₀ version uses x_i ≥ x₀P_i. In the mirror x_i ≤ x₀P_i, so B/x_i ≥ 1/P_i and the 1/P_i form follows directly.
- **N161.** The bound on R_i is sign-blind. Only the corollary "x_i > T x₀" uses x_i ≥ x₀R_i. For 3n−1 it holds up to the bounded factor ∏(1 − 1/(3u)) on a distinct path.
- **Conclusion.** None of the four items can separate 3n+1 from 3n−1. None claims to: they constrain hypothetical non-repeating paths, which are conjecturally absent for both maps. The mirror's cycles through 1, 5 and 17 have repeated states, so they fall outside every hypothesis here.

## 8. Thresholds and numbers

- No item proposes or implies a verification threshold. **3781 → 2331 is not supported, and nothing here is even conditional evidence for it.**
- N161's 16 numbers are **proved** asymptotic lower limits, given the mean hypothesis. They are not finite-N statements.
- N158's 81.83%, 2C/3 and C/3 are proved under the equality hypothesis.
- N159's 0.1269 is correct.
- N157's 40000(10R)², ⌈2000R⌉, 10⁶R and 25000R are consistent constants (unoptimised), conditional on N156.

## 9. Corrections for the author (optional, none required)

1. N159: say that the (1−o(1)) below the cutoff is 1 − O(ln(Wt)/√(Wt)), so readers see how slowly it converges.
2. N157: in the header, say that the result is conditional on N156, which is still unrefereed.
3. N161: one sentence noting that the certificate depends on the truncation J (section 5, practical note) would help anyone who re-runs the replay with other parameters.

## 10. Plain-language summary

1. The author asked for checks on four results about a hypothetical Collatz path that never repeats and grows slowly.
2. I re-derived every step they flagged and re-ran their table script. I also wrote my own version from scratch, and both agree on all 16 table entries.
3. I found no mistake. The 36% figure at growth N^1.2 holds with a small but exact margin.
4. These are statements "in the limit". They do not give any concrete number of steps, and they do not change any verification threshold.
5. One of the four (N157) rests on N156, which a separate referee is still checking.
6. Like the earlier items, these arguments work equally for the 3n−1 rule, so they cannot by themselves explain why 3n+1 has no cycles other than 1.
