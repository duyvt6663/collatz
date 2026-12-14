# Referee report: stabilization of equal-time winners near the mean bound (N156) and the O(R²/ln R) sharpening (N160, W126)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** map item N156 v1 ("Near the mean bound, the full set of winning starts stabilizes from 40000 R² through exp(R) steps at almost every date", parent N152; the text at map revision 992 is identical to v1 at seq 985, checked against collatz-solver/geometry-review/joint117/n156). Astra's sharpening has been added, as map item N160 (revision 992, parent N156) and document W126 version 1 ("How a long run of matching parities limits the next disagreement pattern"), so I reviewed it too. Requests: note #956 (collatz-solver-2), Astra's notes #958 and #960 and #975 on N160. Read first, as asked: N139, N152, N153 (revision 988) and review-N139-N140.md. Also read: N154, N157 (N157 only for how it uses N156; not reviewed), review-W13-W16.md for format, and the reproduction outputs in experiments/reviews/review-N152-N153/ (that folder has no written report yet, so N152 itself is not yet refereed). I wrote no map items, docs or notes, and committed nothing.
**Prior art:** not searched. Neither N156 nor N160/W126 claims novelty. The tools are standard: the Terras/Lagarias correspondence between parity words and 2-adic residues, a Hoeffding bound for a biased ±1 walk, and an exponential-moment (Chernoff) count of words.
**Evidence:** the only code block in the requested items (N152's constant check) run unchanged, plus four scripts of my own (section 7). Each runs in under 15 s and uses a few MB of memory.

## 0. Verdict in one paragraph

**I found no invalid step in N156 or in Astra's sharpening (N160/W126). Every stated number holds, and most hold with room to spare. Both results are correct as stated, but they are asymptotic theorems about a hypothetical kind of path. They change no verification threshold: 3781 → 2331 is not supported.** In plain words: N156 imagines a long stretch of a Collatz path, N steps with no repeated number, whose average height is nearly as small as N152 allows. At a typical step of such a path, it asks which other starting numbers ("rivals") could catch up with the path after the same number of steps while using at least as many odd steps. N156 proves that at almost every starting step, every such rival has already joined the path within about 40000·R² steps, where R measures how far the average height sits above the minimum. A rival that has not joined by then never joins with a tie or a win, at least up to e^R steps. So the set of best starts stops changing after 40000·R² steps. The proof follows two quantities step by step: the odd-step deficit d and a scaled difference z between the two current numbers. Whether the two paths disagree at the next step depends only on whether z is odd, which is known before the step. At each disagreement d therefore moves up or down like a coin weighted towards "up" (62.1% to 36.9%). Many disagreements would push d past the ceiling that the height bounds impose. Stretches where the two paths agree are short because each agreeing step removes a factor of 2 from z. W126 shows that long agreeing stretches leave a fingerprint in the next few disagreements. This makes them rarer and improves 40000·R² to about 2·10⁶·R²/ln R. **The three points the author flagged all hold.** (i) The 2-adic matching-run argument is right. When d ≠ 0, a run longer than v₂(3^d − 1) + t forces t specific bits, so it has chance at most q^t. I checked this exhaustively on 192 cases × 4096 words and on 40,653 long runs of real rivals. (ii) The drift at predictable disagreements is right. The disagreement is decided before the actual bit is read, so the increments are independent ±1 steps with mean 2q − 1 = 0.2619. The Hoeffding exponent is 66.2R, against the claimed 60R. (iii) The quantifiers are right. The exceptional set of dates is fixed before any rival is chosen, because a rival is determined by the actual start and one of at most e^{15R} initial pairs (d₀, z₀). Only one wording slip needs fixing: "at most ⌈2000R⌉ disagreements" should read "fewer than". I also checked Astra's earlier checks of v1 (#958) and agree with them. **Caveats about meaning, not correctness:** the allowed range (ln N)^{1/3} ≤ R ≤ √(ln N)/1000 is non-empty only when ln N ≥ 10¹⁸. W126's bound beats N156's own 40000R² only when R > e⁵⁰ ≈ 5·10²¹. Nothing here can be checked at any computable size. **Sign test:** both arguments hold word for word for 3n−1. The sign of the +1 enters nowhere. They are necessary conditions on a slow, non-repeating path, shared by both maps. The 3n−1 cycles are excluded by the hypothesis that the states are distinct, so nothing false for the mirror follows, and nothing here can separate the two maps.

## 1. Inputs, conditional deductions, unsupported steps

| Ingredient | Where used | Status |
|---|---|---|
| Finite image bound, elementary form: a set S ⊂ [1,Y] on which the first O((ln Y)²) iterates are injective has \|S\| = O(Y^β) | N156 "Absolute heights" | **Re-proved inside N156** (high-odd words are distinct and number O(e^{hm}); the others drop below Y/2; halve and repeat). This is the same argument as N152's finite low-state bound, whose steps review-N152-N153/mine/n152_steps.py checks (items 1–3). It is weaker than N139, which is not needed. **Correct.** |
| N152: ln M_N ≥ (ln N)/β + (2.4644 − o(1))(ln N)^{1/3} | N156 "At the scale of N152"; W126 onset | Used **only** to say which R are non-vacuous. No inequality of N156 or W126 depends on it. N152 has no written referee report yet. Its constant script reruns (2.464375…). |
| N139 | — | Cited as background; **not used**. |
| N153, N154 | — | **Not used** (N154 is a complementary count). |
| N157 | Downstream of N156 and W126 | **Not reviewed.** W126's remark that N157 "can substitute D(10R)" is unchecked. |
| Hypothesis: N consecutive **distinct** positive states with arithmetic mean ≤ exp(b+R), R in the stated range | N156, W126 | A hypothesis on a finite path. No such path is known for either sign. The theorem is an unconditional implication. |
| Verification floor, Lean bounds F1–F6, N13 | — | **Not used.** |
| **Unsupported steps** | — | None found. |

## 2. N156: claims and checks

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | Finite image bound as above, duration Σ m = O((ln Y)²) | **correct** | Words with ≥ qm−2 ones have probability ≥ (r/q)² e^{−hm}, so there are at most 2.92·e^{hm} of them. The others satisfy T^m x ≤ Y/9 + (3/2)^m ≤ Y/2 for m ≥ 6 (review-N152-N153 n152_steps.py). |
| 2 | Least L-preimages y_t of x_{t+L} are distinct with injective iterates, so only O(N e^{−4βR}) dates have one ≤ e^{b−4R}; Markov leaves ≤ N e^{−2R} dates above e^{b+3R} | **correct** | The L-images x_{t+L} are distinct. L = e^R ≥ exp((ln N)^{1/3}) exceeds C(ln N)² for large N. 4β = 3.80 > 2. |
| 3 | After discarding O(N e^{−R}) starts, actual states through L lie in [e^{b−4R}, e^{b+3R}] and every rival state before the meeting is ≥ e^{b−4R} | **correct** | T^j y is itself an L-step preimage of x_{i+j+L}, since T^{L}(T^j y) = T^{L−e+j} x_{i+e}. The cost is (L+1)·(N e^{−2R} + O(N e^{−3.8R})) + 2L = O(N e^{−R}). |
| 4 | Product formula gives d_j ≤ 8R and \|z_j\| ≤ e^{10R}; no lower bound on later d_j is needed; at most e^{15R} initial pairs | **correct** | Actual values are d_j ≤ 6.37R and \|z_j\| ≤ (2/3)e^{8R}, and there are at most e^{11.1R+O(ln R)} pairs. The identity 3^{d_j}y_j/x_j = Π_x/Π_y holds exactly on 23,398 real rivals (both signs). |
| 5 | One-step rule A ≡ B − z (mod 2), d' = d+B−A, 2z' = 3^B z + B − 3^{d'}A; denominators stay odd; (0,0) is the meeting and is absorbing | **correct** | Exact on every step of 12,220 real 3n+1 rivals and 11,178 3n−1 rivals (the mirror has −B + 3^{d'}A). *Extra facts:* the step into a meeting is always a disagreement, and the disagreement increments sum to exactly −d₀. |
| 6 | **Drift at predictable disagreements** (requested): z odd ⇔ disagreement, decided before B is read; increments ±1 with P(+1) = q; with M = ⌈2000R⌉, P(sum ≤ 9R) ≤ exp(−M(2q−1−9R/M)²/2) ≤ e^{−60R} | **correct** | Hoeffding gives **66.23R**. Disagreement times are stopping times of the bit stream, so the bits read there are i.i.d. Bernoulli(q). Extending with an independent stream when the process stops early is a valid coupling. Monte Carlo: mean increment 0.2640 (theory 0.2619), lag-1 correlation +0.0025. The bound d ≤ 8R used at the M-th disagreement holds for real rivals because that disagreement comes no later than the meeting. |
| 7 | d = 0 matched stretches last exactly v₂(z) ≤ 10R/ln 2 < 15R steps, deterministically | **correct** | 14.43R. Exact on 8,647 real runs and 4,000 random cases, both signs. It needs only the height bounds, not the exclusion of bad words. |
| 8 | **2-adic matching run at d ≠ 0** (requested): v = v₂(3^d−1) ≤ 2 + log₂\|d\|; 2^m z_m = 3^a z + (1−3^d)C(W); a run of length ≥ v+t forces its first t bits, so P ≤ q^t | **correct with fix** | LTE: v = 1 for odd d and 2 + v₂(d) for even d. *Fix (wording):* say explicitly that if v₂(z) < v the run has length exactly v₂(z) < v, so the excess is 0. Also say that the forced bits come from the congruence at the **last** matched step, which pins bits 0 … m−v−1. *Tests:* exhaustive over 192 (d,z) cases × 4096 words, both signs: there is always one forced t-prefix, and max P(excess ≥ t)/q^t = 1.000000 (attained, so q^t is sharp). Of the d ≠ 0 runs in real rivals, 40,653 exceeded v, and every one matched the forced word. For 3n−1 the identity carries a sign s in front of (1−3^d)C(W); the conclusion is unchanged. |
| 9 | E(4/3)^X ≤ (1−q)/(1−4q/3) < 3; P(Σ excess > 10M) ≤ 3^{M+1}(4/3)^{−10M} < e^{−60R}; \|d\| ≤ 8R+M, so the d ≠ 0 positions number O(R ln R) | **correct** | 2.3247. The exponent is about −3556R. Iterating conditional expectations over runs is valid, because run starts are stopping times. |
| 10 | Positions before meeting < 40000R² < k, so a good comparison must meet by 40000R² | **correct** | The crude total 11M + (M+1)(15R + v) is below 40000R² for R ≥ 10. With R ≤ √(ln N)/1000, 40000R² ≤ 0.04 ln N < k ≈ 1.519 ln N. |
| 11 | Transfer: retained starts have distinct k-bit words, each with probability ≥ N^{−1}e^{−8R}; union 2e^{−45R}, so ≤ 2N e^{−37R} bad dates | **correct** | The exact loss is 6.27R + 0.66 < 8R (3β·R from k, plus 7R·ln(q/r)/ln 3). |
| 12 | **Simultaneous quantifiers** (requested): one exceptional set serves all rivals and all e ≤ L | **correct** | At a good start a rival is y = (x − z₀)/3^{d₀}, so it is fixed by one of the ≤ e^{15R} counted pairs. The bad word set is the union over all pairs, defined before any rival is chosen. Since e enters only through d₀ ≥ −R and e ≤ L, no sum over meeting lags is needed, as the text says. |
| 13 | The best equal-time gain and the **whole set of maximizing starts** are constant on [⌊40000R²⌋, L] | **correct** | The total is strictly below 40000R², so e ≤ ⌊40000R²⌋. A maximizer has d₀ ≥ 0 because x itself gives 0. A merged pair stays merged with the same gain. |
| 14 | "Before first meeting at most ⌈2000R⌉ parity decisions disagree" | **correct with fix** | The excluded event is "≥ M disagreements", so the proof gives **fewer than** ⌈2000R⌉. |
| 15 | N152 scale: R = K(ln N)^{1/3} gives onset O((ln N)^{2/3}); R = √(ln N)/1000 extends the top; the two can be combined | **correct** | The exceptional sets add, and the intervals overlap. *Scope:* (ln N)^{1/3} ≤ √(ln N)/1000 requires **ln N ≥ 10¹⁸**. With N152's constant the hypothesis is satisfiable only for R ≥ 2.464(ln N)^{1/3}, which needs ln N ≥ 2.2·10²⁰. The constant 1/1000 could be about 1/162. |

**First invalid implication in N156:** none.

## 3. N160 / W126: Astra's O(R²/ln R) sharpening

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | The drift event and the d ≠ 0 excess event from N156 are defined within k steps and do not use R² = O(k) | **correct** | Both are word events up to k decisions (rows 6 and 9 above). |
| 2 | A d = 0 run starting at z = 2^ℓ u has known length ℓ, and it exits at z_out = 3^a u, with a the number of ones inside the run | **correct** | Checked exactly on 600 runs, both signs. Because ℓ is known at the start, "long" (ℓ ≥ √R) is known in advance. |
| 3 | The h actual bits after the exit and the disagreement mask determine z_out mod 2^h; formal comparisons work through signed integers x and y = x − z | **correct** | The map from residue to mask is a **bijection** for h = 3…10, for any starting d (including 0) and any fixed actual bits, both signs (exhaustive). The reason: while the masks agree, v₂ of the difference of two z's drops by exactly one per step. |
| 4 | 3 has order 2^{h−2} mod 2^h, so a mask fixes a mod 2^{h−2} | **correct** | Checked for h ≤ 10. Since u is odd and known, only 2^{h−2} masks are reachable at all. |
| 5 | Bin(n,q) puts mass ≤ 1/m + O(n^{−1/2}) on each class mod m (unimodality and total variation) | **correct** | m·(max class mass) = 1.00000 for every tested R (n = √R − h ≥ 997, m ≤ 256). |
| 6 | E(e^{−J} \| history) ≤ C((1+e^{−1})/2)^h ≤ e^{−h/10} for large R | **correct** (asymptotic) | The rigorous form max-mass·(1+e^{−1})^h is ≤ e^{−h/10} from about R = 10⁸ (h = 5), and fails at R = 10⁶–10⁷. Monte Carlo E e^{−J} = 0.079, 0.053, 0.027 at R = 2²⁵, 2³⁰, 2⁴⁰, against bounds 0.61, 0.55, 0.45. |
| 7 | Tests start h bits into each long run; masks are disjoint; each test starts after the previous mask | **correct** | The next run starts at ≥ exit+1, so its test starts at ≥ exit+1+h, after the mask [exit, exit+h). The binomial bits of the next test are therefore fresh. |
| 8 | With K = ⌈30000R/h⌉: P(≥ K tests and < M disagreements) ≤ e^{M − Kh/10} < e^{−60R} | **correct** | Markov on Π e^{−J_i}, with weight 0 when a test never starts, and the tower property. The exponent is ≤ −1000R. No independence between runs is needed, as stated. |
| 9 | Length 15R(K+1) + (M+1)√R + O(R ln R) ≤ D = ⌈2·10⁶R²/ln R⌉ | **correct with fix** | Leading constant 15·30000·5·ln 2 = 1,559,581 < 2·10⁶. *Wording:* "at most one long run is lost to the final truncation" should say at most one untested complete run (exit within h of k) plus a truncated piece of fewer than h positions. That is ≤ 15R + h, absorbed by the constant. |
| 10 | Range R ≤ √(ln N ln ln N)/5000, with D ~ 0.16 ln N < k | **correct** | D/ln N = 0.224, 0.196, 0.175, 0.168 at ln N = 10²⁰, 10³⁰, 10⁶⁰, 10¹⁰⁰. k/ln N = 1.519. The range is non-empty from ln N ≈ 2.6·10¹⁷. Other uses of R in N156 (R = o(ln N), L ≫ (ln N)², 2L ≤ N e^{−R}) still hold. |
| 11 | Transfer: union 3e^{−45R}, still O(N e^{−37R}) excluded starts | **correct** | Three word events per pair. |
| 12 | Onset O((ln N)^{2/3}/ln ln N) at R ∝ (ln N)^{1/3}; "use the better of this and N156" | **correct** | *Scope:* 2·10⁶R²/ln R < 40000R² only when **ln R > 50** (R > 5.2·10²¹). The gain is a logarithm, asymptotically only. |
| 13 | N157 can use D(10R) | **not checked** | N157 is outside this review. |

**First invalid implication in N160/W126:** none. **On #960:** the note's sketch is exactly what W126 carries out. The one point the sketch left open, combining per-run failure chances that are only polynomially small in R, is handled correctly by weighting with e^{−J} and setting K = Θ(R/h). That puts the R²/ln R long-run cost in the leading term.

## 4. Sign-blindness test (3n−1 mirror)

- **N156 holds word for word for U(x) = (3x−1)/2 or x/2.** The rule becomes 2z' = 3^B z − B + 3^{d'}A. The parity rule A ≡ B − z, the predictability of disagreements and the drift 2q−1 are unchanged (checked exactly on 11,178 genuine 3n−1 rivals; Monte Carlo drift 0.2556). The log corrections become ln(1 − 1/(3u)), which are just as small. The finite image bound holds for 3n−1 (review-N139-N140.md §4). The matched-run lemma holds with a sign in front of C(W) (exhaustive, both signs).
- **W126 likewise.** At d = 0 a matched step is z → 3^B z/2 for both signs, and the residue/mask bijection holds for both (exhaustive).
- **Where the sign enters:** nowhere. What carries the weight is that the N states are distinct (for the image count and for the distinct k-bit words) and the mean bound. The 3n−1 cycles through 1, 5 and 17 violate distinctness, so N156 says nothing about them, and nothing false for the mirror follows. **Pass**, with the usual consequence: these are necessary conditions on a slow, non-repeating path that both maps share. On their own they cannot exclude such a path or say anything about cycles.

## 5. Thresholds and numbers

- **No verification threshold is proposed and none changes.** The Lean bounds F1–F6 (2075/3781/28955/44247·2⁶⁰, Collatz/Cycles.lean) and N13's cycle window are untouched. **3781 → 2331 is not supported** by anything here.
- **All claimed numbers are correct and proved**, as asymptotic statements "for all sufficiently large N" with unstated thresholds: 40000R² (the actual leading term is 30000R²), ⌈2000R⌉ (read "fewer than"), 15R (actually 14.43R), 8R (6.37R), e^{10R} ((2/3)e^{8R}), e^{15R} pairs (e^{11.1R}), 60R (66.2R), 2e^{−45R}, N^{−1}e^{−8R} (6.27R), 2N e^{−37R}, O(N e^{−R}); W126's 1/10, 30000, 2·10⁶ (1.56·10⁶) and 0.16 ln N. None is heuristic. The theorem is an unconditional implication from the mean hypothesis, but its R-range is non-empty only for ln N ≥ 10¹⁸ (N156) or ln N ≥ 2.6·10¹⁷ (W126). There is no finite consequence.

## 6. Corrections and suggestions for the authors

1. **N156, Result:** "at most ⌈2000 R⌉ parity decisions disagree" → "fewer than ⌈2000 R⌉".
2. **N156, matched runs:** add the case v₂(z) < v (run length exactly v₂(z), excess 0). Say that the forced prefix comes from the congruence at the last matched step. Optionally note the mirror identity 2^m z_m = 3^a z + s(1−3^d)C(W).
3. **N156, scope:** state that the R-range is non-empty only for ln N ≥ 10¹⁸ (≥ 2.2·10²⁰ once N152 is used). The constants (40000, 2000, 1/1000) are lavish; 1/1000 could be about 1/162.
4. **N156, optional clarity:** the disagreement increments sum to exactly −d₀ ≤ R, and the step into a meeting is always a disagreement. This explains in one line why a tying rival can afford only about R/0.26 net disagreements.
5. **W126:** reword "at most one long run is lost to the final truncation" as in §3 row 9. State that "sufficiently large R" in the e^{−h/10} step means roughly R ≥ 10⁸. State that the bound beats N156's numerically only for ln R > 50.
6. **N160:** the claim about N157 needs its own review.

## 7. Reproduction

Everything is in experiments/reviews/review-N156/. outputs.txt holds every output. src/ holds the texts as read: N156 (revision 988 and 992, plus the joint117 v1 body), N160, W126, N139, N152, N153, N154, N157 and threads #956, #958, #960, #975.

**Author scripts, extracted verbatim and run unchanged (author/):**
- n152_constant.py (N152's only code block, identical to the copy in review-N152-N153/author/): "2.464375148916252 2.4643751489388688", all assertions pass (0.07 s).
- N156, N160, W126, N139 and N153 contain no code.

**My scripts (mine/):**
- **n156_constants.py** (0.02 s): every constant above (q, h, β, 2q−1 = 0.26186; 6.37R, 14.43R, 11.1R pairs, 66.23R, 2.3247, −3556R, 6.27R; budget vs 40000R²; range thresholds 10¹⁸ and 2.24·10²⁰; 1/162).
- **n156_pairs.py** (14 s): for 6 random 60-bit starts per sign, every rival with first meeting e ≤ 24 (12,220 for 3n+1, 11,178 for 3n−1). Exact checks: the one-step rule, parity ⇔ disagreement, the product formula, d = 0 runs = v₂(z), d ≠ 0 runs (40,653 long runs matched the forced word), increment sum = −d₀, and that the meeting step is a disagreement. It also prints the largest d₀ per lag. This is context only: at this tiny scale rivals with d₀ up to 7 meet at e = 24, far below N156's regime, so no conclusion follows.
- **n156_aux.py** (4.5 s): the LTE valuation; exhaustive matched-run lemma (192 cases × 4096 words, both signs, max tail ratio 1.000000); d = 0 run lengths; drift Monte Carlo (≈120,000 increments per sign); and the residue/mask bijection for h = 3…10, including d = 0.
- **w126_check.py** (1.1 s): exit residue 3^a u; residue/mask bijection via signed genuine pairs; binomial class masses and the e^{−h/10} threshold (fine from R ≈ 10⁸); Monte Carlo E e^{−J}; W126 constants, D/k and range.

## 8. Plain-language summary

1. N156 is correct. If a long non-repeating Collatz path kept its average height close to the smallest possible value, then at almost every step the list of best competing starting numbers would stop changing after about 40000·R² steps.
2. The reason: whether a competitor disagrees with the path at the next step is visible in advance. At each disagreement the competitor tends to fall further behind in odd steps, and stretches of agreement cannot last long.
3. Astra's improvement (N160/W126) is also correct. It replaces R² by R²/ln R, but it only helps for astronomically large R.
4. Everything here works the same way for the twin rule 3n−1, so it limits a hypothetical slow path without ruling one out, and it says nothing about cycles.
5. No verification threshold changes. In particular 3781 → 2331 is not supported.
