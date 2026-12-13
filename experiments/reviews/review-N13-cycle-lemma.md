# Referee report C: the N13 cycle lemma

**Reviewer:** C (independent Claude referee), 13 December 2026.
**Object:** map item N13 v2 ("Can a shortcut cycle below 1,411,629,234,715 steps stay above 28,955 times 2^60?"), note thread #596, claim C08 (cited in N13 section 4), with W08 as the brief.
**Evidence:** \`experiments/reviews/n13-recount/\`. It holds \`recount.py\` (independent recount and the section 1 arithmetic), \`section4.py\`, \`test_dp_bruteforce.py\`, \`control_section2.py\`, and all outputs in \`recount_out.txt\`. I wrote the code from the N13 text alone. The author's \`cycles.py\` and \`reverse_count.py\` (the "collatz-solver folder") are not in this repo or anywhere on this machine, so I could not diff against them.

## 0. Verdict in one paragraph

I found **no invalid implication**. The lemma is **correct with presentation fixes**, as a computer-assisted, unconditional statement: every positive cycle of the shortcut map T(x) = (3x+1)/2 or x/2 with least period L < 1,411,629,234,715 has minimum M < 28955·2^60 (about 2^74.82). My independent code reproduces the window deficit **exactly: 565,835,263,630**. The final constant closes at **28954.39 < 28955**, so the margin is thin (0.002% on the constant, 0.33% on the deficit). One sentence in section 1 is false as written. It needs the δ term, and the step is then true with margin 1.22. Taken alone the lemma excludes **nothing** today. It needs verification up to 28955·2^60, and the frontier is about 2075·2^60 (Bařina), short by a factor of about 14. It does not separate a minimum of 1 from a larger minimum. That separation comes entirely from the finite verification. Its analogue on the 3n−1 control passes: it does not exclude the cycles through 1, 5 and 17.

## 1. Claim-by-claim verdicts

The tables below give each step a verdict, the strongest objection, and a correction or decisive test.

### 1.1 Section 1: narrowing the ratios

| Step | Verdict | Strongest objection, then the correction or test |
|---|---|---|
| D = L ln2 − K ln3 = Σ ln(1+1/(3x_i)) ∈ (0, K/(3M)) | **correct** | Standard (Eliahou 1993). Needs M = min, x_i ≥ M, and ln(1+v) < v. |
| Brackets a/b < log₂3 < P/Q, Pb − aQ = 1 | **correct** (computed) | \`Pb−aQ = 1\`. Bracket verified at 80 digits. |
| Strictly between implies K ≥ b+Q, via K = b(PK−QL) + Q(bL−aK) | **correct** | Identity checked algebraically. Both brackets are integers ≥ 1. |
| K ≥ b+Q implies L ≥ a+P "by rounding" | **correct** (computed) | (b+Q)·log₂3 = a+P − 1.1·10⁻¹², so L > (b+Q)·log₂3 forces L ≥ a+P. The mediant lies just above log₂3, so this holds only narrowly. State the number. |
| "A ratio strictly above P/Q is at least P/Q + 1/(QK), outside the product bound" | **correct with fix** (first imprecise step) | **False as written** for large K. The crude comparison needs 1/(QK) ≥ 1/(3M ln2), that is K ≤ 3M ln2/Q ≈ 5.05·10¹¹. K can reach b+Q−1 ≈ 8.91·10¹¹ (ratio 0.567 < 1). **Fix:** use D = (LQ−KP)·ln2/Q + Kδ/Q ≥ ln2/Q + Kδ/Q and compare with K/(3M). At K = b+Q−1 and M = 28955·2^60 the ratio is **1.221 > 1**, so the step holds. Write this line explicitly. |
| L = tP, K = tQ, 1 ≤ t ≤ 6; M < Q/(3δ) < 44247·2^60 | **correct** (computed) | Q/(3δ)/2^60 = 44246.34, t_max = ⌊(b+Q−1)/Q⌋ = 6. |

### 1.2 Section 2: grid and integer heights (the "phase shift")

| Step | Verdict | Strongest objection, then the correction or test |
|---|---|---|
| y_i = iP/Q − Σ_{j<i}a_j + e_i, with \|e_i\| ≤ E = D/ln2 | **correct** | e_i·ln2 = (partial log sum) − iD/K. Both terms lie in [0, D] because K = tQ and D = tδ. Cyclic extension is consistent because tP − L = 0. |
| h_i + r_i − 2E ≤ y_i ≤ h_i + r_i; h_i ∈ ℤ_{≥0} | **correct** | h_i > y_i − 1 ≥ −1. Checked numerically on 848 real cycles of 3x+k, k ∈ {−1, 1, 5…397}, with no failure (\`control_section2.py\`). |
| **Phase shift:** phases are the grid {k/Q + E}, repeated t times | **correct** | QE can exceed 1 (QE ≈ 1.07 at t = 6), but the grid is still {k/Q + s'} with s' = E mod 1/Q. The counting in section 3 never uses the value of E. It works for any real Q·r_i in an integer interval [z, w), so the unknown shift is harmless. |
| mean(M/x_i) ≤ e^{2D}(1/(2ln2) + 1/Q − U) | **correct** (conservative) | For a decreasing f and a shifted grid, the left sum is at most ∫f + (f(0)−f(1))/Q = 1/(2ln2) + 1/(2Q). The text's +1/Q is looser and still valid. |

### 1.3 Section 3: window deficit ("variable terminal height", "residue spacing")

| Step | Verdict | Strongest objection, then the correction or test |
|---|---|---|
| A start with height ≥ 1 has u_i ≥ 1/4 | **correct** | 2^{−r} > 1/2 and 1 − 2^{−h} ≥ 1/2. |
| Cuts at (−jP) mod Q, f_j constant on [z, w), r_{i+j} ≤ R_j/Q, R_j ≤ Q | **correct** | f_j = ⌊r_i + jP/Q⌋ = ⌊(i+j)P/Q+E⌋ − ⌊iP/Q+E⌋, checked. The code asserts f_j constant and R_j ≤ Q on all 45 intervals. |
| Allowed heights 0 ≤ H < h + f_j − f_{j−1} (exponent ≥ 1) | **correct** | The DP matches brute-force enumeration of exponent sequences on 33 intervals: the real P/Q with windows of 5 and 6, and toy P/Q of 19/12, 65/41 and 84/53. 0 mismatches. |
| c_j = ⌊16(1−2^{−H})/(1+R_j/Q)⌋ ≤ 16·u_{i+j} | **correct** | Uses 2^r ≤ 1+r on [0,1] and R_j/Q ≤ 1. Implemented in exact integer arithmetic. |
| **Variable terminal height:** s = f_44 − H; one residue mod 2^{s+1} | **correct** | 2^s·x_{i+44} = 3^44·x_i + B with x_{i+44} odd fixes x_i mod 2^{s+1}. Because s depends on the final H, each terminal state gets its own modulus, which the DP does. s ≥ 44 always. |
| **Residue spacing:** at most 1 + ⌊W/2^{s+1}⌋ starts per (interval, path) | **correct** | The interval [M·2^{z/Q}e^{−2D}, M·2^{w/Q}) has width ≤ M(1.386(w−z) + 4DQ)/Q, with 4DQ ≤ 2.97 < 10. W uses the section 1 bound M < 44247·2^60, which is not circular. The starts are distinct integers because L is the least period. A closed interval of length W holds at most ⌊W/m⌋+1 integers of one residue mod m. |
| Deficit = 565,835,263,630 | **finite computation: reproduced exactly** | Independent DP: 45 intervals, 61,132,963,477 retained paths. The "1+" part is 348,599,825,902 and the W part is 217,235,437,728. Per-interval deficits range from 8.7·10⁹ to 2.2·10¹⁰. |
| 70K ≤ 984·K·U + deficit, so U > 0.06695 | **correct** (computed) | Each u_k appears in ≤ 44 windows and ≤ 1 high-start term. U ≥ (70 − deficit/Q)/984 = **0.0669570**. The step needs U ≥ 0.0669431. |
| M < Q/(3δ)·mean < 28955·2^60, a contradiction | **correct** (computed) | With e^{2D} ≤ 1/(1−12δ): bound = **28954.386·2^60**. The largest deficit that still closes is 567,714,692,569, a margin factor of 1.0033. |

**Proof audit verdict (sections 1–3): correct with fix.** The only repair is the section 1 sentence. All margins are thin, but I recomputed each one in exact or 80-digit arithmetic.
**Finite-computation verdict: reproduced.** The independent implementation gives the same deficit to the unit. Caveat: both codes come from the same text. A misreading in N13 that both of us share would not be caught, and only an audit of the text can catch it. I did that audit above.

### 1.4 Section 4: re-derivation of C08

| Step | Verdict | Note |
|---|---|---|
| 103768467013/65470613321 < log₂3 < 114208327604/72057431991, determinant 1 | **correct** (computed) | b₂ + Q₂ = 137,528,045,312 = Q and a₂ + P₂ = P, which is neat. |
| The upper ratio "fits the crude log bound" at M ≥ 2^71 | **correct** | Q₂/(3δ₂) = 1.846·2^71 = 3780.6·2^60. This matches Hercher's Remark 28 ("3781·2^60"). |
| A ratio above the upper fraction is excluded when K < Q | **correct with the same fix** | The crude comparison fails (0.495). With the δ term the ratio is **1.037**, which holds narrowly. |
| No second multiple (2Q₂ > Q) | **correct** | |
| Hercher Cor. 29 excludes K = 72,057,431,991 given X₀ ≥ 3·2^69 | **conditional (refereed, computer-assisted)** | Read in the JIS PDF. Cor. 29 says K > 1.375·10¹¹ if X₀ ≥ 1536·2^60. Its proof is a C++ run of 5 weeks that tracks residues mod powers of 2. Nobody has re-run it. The corrigendum concerns only Theorem 21. Bařina (J. Supercomput. 81:810, 2025) gives X₀ ≥ 2^71 > 3·2^69. |
| Hence L ≥ 217,976,794,617 | **correct conditional on Hercher Cor. 29 + Bařina** | C08 paraphrases Cor. 29 as "K ≥ 137,500,000,000". The paper says K > 1.375·10¹¹. This is harmless, since only K = Q₂ < 1.375·10¹¹ has to be excluded. |

## 2. Prior art, conditional inputs and unsupported steps

- **Prior art.** The convergent and Farey bracketing and the M < K/(3D) bound come from Eliahou 1993 (Discrete Math. 118). Simons–de Weger 2005 and Hercher 2023 are the m-cycle line; N13 bounds total length, not m, so they are not directly comparable. **Hercher 2023, Thm 27 and Cor. 29**, is the closest precedent. It lowers the X₀ needed for the next K threshold below the Eliahou value, by 3/4 analytically (3781 → 2836) and by a computer search that **tracks residue classes mod powers of 2** (→ 1536, factor 0.406). N13 does the same job for the following threshold (K ≥ 8.906·10¹¹, L ≥ 1.4116·10¹²) by another route: a uniform phase grid and windowed cost deficits. Its factor is 28955/44246 = 0.654. That beats Hercher's analytic 3/4, which would give about 33185·2^60 here, and is weaker than his computational 0.406. N13 rightly claims no novelty. I did not find the grid-average step 1/(2 ln 2) in Eliahou or Hercher, so its novelty is **unchecked**, not established.
- **Conditional deductions.** Section 4 and C08 depend on (H1) Hercher Cor. 29 (refereed JIS 2023, computer-assisted, not rerun) and (H2) Bařina's verification to 2^71 (refereed 2025). Sections 1–3 are unconditional. They use **no** 2026 preprint (Mazur, Leen, Petojević–Tamura): none is cited and none is needed.
- **Unsupported steps.** (U1) The section 1 sentence corrected above. (U2) The reproduction instructions point to a "collatz-solver folder" that is not in the project repo. Publish \`cycles.py\`, \`reverse_count.py\` and \`test_cycles.py\` with the item, or the stated reproduction cannot be run.

## 3. W08's core question: does it tell a minimum of 1 from a larger one?

**No, and it does not claim to.** The lemma bounds the minimum of every cycle with a short period, and it is satisfied trivially by the cycle through 1 (period 2, M = 1). It can rule out a nontrivial cycle only together with a verification frontier X₀ ≥ 28955·2^60. That frontier is the finite computation that certifies every number up to X₀ reaches 1, so all of the "1 versus other minima" distinction lives in the computation, not in the argument.

**3n−1 control** (\`control_section2.py\`, map x ↦ (3x−1)/2^a, where the inequalities mirror with −ln(1−v) ≤ v/(1−v)):

| cycle | K | L | U (actual) | mean(M/x) | section 2 bound on M | Eliahou bound | excluded? |
|---|---|---|---|---|---|---|---|
| 1 | 1 | 1 | 0 | 1 | 4.78 | 1.23 | no |
| 5 | 2 | 3 | 0 | 0.857 | 9.37 | 6.06 | no |
| 17 | 7 | 11 | 0.268 | 0.476 | 24.65 | 36.24 | no |

All three known cycles satisfy the mirrored section 2 chain. A correct lemma must never produce a bound below a known cycle's minimum, and this one does not. The lemma passes the control, but the test is weak. The deficit in section 3 is at least the number of cheap 44-step paths, about 3.5·10¹¹, which dwarfs K for any small cycle, so the residue counting is vacuous at control scale. The 3n−1 control can only test sections 1–2. Beyond 3n−1, I ran 845 cycles of 3x+k (k = 1, 5…397): none violates the section 2 inequalities. Their actual U is ≥ 0.25 whenever K ≥ 10, which is consistent with the lemma's U > 0.067.

## 4. Decisive tests and next steps

1. **Fix the section 1 sentence** with the explicit δ term, quoting the ratio 1.221. Apply the same fix in section 4 and C08 (ratio 1.037).
2. **Publish the author's code** in the repo and run \`recount.py\` against it. A third implementation in another language (C or Rust with exact integers) would remove the risk that both codes share a misreading of the text.
3. **Value check.** Before spending effort, note that the lemma has no consequence until verification reaches about 2^74.82, which is 14 times the current frontier. A Hercher-style residue search (his factor 0.406 at the previous threshold) might lower 28955 to roughly 18000·2^60, which is still above 2^71 (speculative). Treat N13 as a correct conditional tool, not as progress on W08's question.

## 5. Plain-language summary

1. The note claims that any loop in the Collatz process shorter than about 1.4 trillion steps must contain a number below about 33 sextillion (28955·2^60).
2. I checked each step by hand and recomputed its key count (565,835,263,630) with my own program. It matches exactly, and the argument holds once one sentence is reworded.
3. Computers have checked every number up to about 2.4 sextillion, roughly 14 times too low. So the result does not yet rule out any loop.
4. On the 3n−1 variant, which really has loops (through 1, 5 and 17), the same reasoning does not wrongly rule them out. That is a good sign.
5. It says nothing about why everything should end at 1 rather than at some other loop. That part still depends entirely on computer checks.
