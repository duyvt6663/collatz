# Referee report: the factor-three band and its time limit (W178 / N251, with N254, W177 / N250 and the use of N196)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W178 v1 ("How long can Collatz follow a rising trend?") and N251 (revision 1106). N254 (revision 1109), added at the coordinator's request (note #1247). W177 v1 and N250 (revision 1106), as needed. N196 (revision 1106), read in full but refereed only for how W178 and N254 use it. W179 v2 and solver-2's draft wide179.py, read for "mechanisms beyond factor three". Notes #1234 and #1236 as quoted in the request, plus #1242 and #1247. The gating tests are those in review-regroup-N174-N243.md. Copies of the texts I refereed are in review-W178-N251/src/. I wrote no map items, docs or notes.
**Evidence:** W178, N251, W177 and N250 contain no scripts. N254 §6 contains one, which I extracted verbatim and ran unchanged. I also ran solver-2's wide179.py unchanged. I wrote four independent scripts (section 6). Each finishes in under 80 s.

## 0. Verdict in one paragraph

**The main argument of W178 is correct, and so is the extension in N254.** W178 studies a rising Collatz path that stays inside a "tube": at each step its value lies between a steadily growing curve A·ρ^j and three times that curve. In such a tube, the step-by-step choice between halving and the 3x+1 step is almost completely forced. Only at evenly spaced "tie" dates may the path choose either way, and W178 proves the path can change its tie choice at most twice. I re-derived every step. An exact census of real integer paths, with A and ρ both free, found **0 violations** of the predicted pattern. That pattern depends on the sign of the +1. In the 3x−1 mirror the same census finds tube paths that switch **8 times**, so the argument is sign-aware and is not a sign-blind argument. **Two kinds of time limit follow:**

- **Elementary and unconditional.** Assuming distinct states, which every escaping orbit has, the path leaves the tube within 1000·log₂ x steps, where x is the start. The real constant is 186.
- **Sharp but conditional.** The path leaves within (1 + o(1))·log₂ x steps. This bound rests on N196, a long argument via the Subspace Theorem that **no referee has checked yet**. The step that uses it (fix the ratio λ, let N grow, then let λ go to 0) is done in the right order, and N254 uses it the same way.

N254's recurrence (1), its short-displacement induction and its conversion from tie spacing to discarded length all check out. Its two regimes, a fixed extra allowance c < 1, or a growing allowance on a trend with ρ ≥ ρ₀ > 1, are therefore sound, again with N196 needed for the sharp limit. **This constrains real orbits, not a model, but only weakly.** It forbids an escape that tracks one exponential trend (or a fixed number of them) within a factor of three for longer than about log₂ x steps. Converging orbits and 3x−1 orbits obey the same limit: on all starts below 2^22, both maps stay inside a tube for at most about 1.4–1.65·log₂ x steps at the top bit lengths. So the result says nothing about the hard case, a climb that wobbles more widely, and it gives no descent and excludes no cycle. **No threshold changes.** Nothing here bears on the Lean bounds (2075, 3781, 28955, 44247 × 2^60), and nothing would allow 3781 → 2331.

## 1. W178 / N251: claims and verdicts

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | §2: log₃(y_i/Aρ^i) = S_i − t_i + E_i with 0 ≤ E_i = O(N/x); hence t_i − δ ≤ S_i ≤ t_i + 1 + δ, and S_i = ⌈t_i⌉ off contacts | **correct** | Re-derived from (3y+1)/2 = (3/2)y(1 + 1/(3y)). The upper half unit costs O(1/A) and A > (x − ½)/3. Needs N = O(log x), which the truncations supply. |
| 2 | §2: ceiling-difference runs have ≤ k+1 distinct k-words; one contact costs ≤ 2 bits | **correct** | Standard (balanced / Sturmian words). mine/identities.py check 4: p(k) − (k+1) ≤ 0 on 400 random lines, k < 40. |
| 3 | §3: two contacts fix a line of slope p/d with d ≤ N, within δ(1+2N) = o(1/N); off the residue u mod d the count is forced; on it S ∈ {L, L+1} | **correct** | The slope error is ≤ 2δ/(v−u). Off the residue, the distance to an integer is ≥ 1/d ≥ 1/N, which beats the error. All contacts lie on one residue class. |
| 4 | §3: d = 1 gives at most one 0 bit; for d ≥ 2 an interior tie forces 0 < p < d and the pair 01 or 10 | **correct** | S_{i±1} = L_i − ⌊p/d⌋ and L_i + ⌊p/d⌋ + 1. Two bits give a difference ≤ 2, so ⌊p/d⌋ = 0. |
| 5 | §4: 01 ⇔ Z = Y/(2B) ≥ 1 (the half unit makes the two sides disjoint); pair maps (3Y+2)/4 and (3Y+1)/4; C₀₁ − C₁₀ = λ/3 > 0; F_i increasing with an upward jump; F_{i+d} ≤ F_i | **correct** | Exact symbolic check of the period maps for 8 slopes (identities.py check 1): C₀₁ − C₁₀ = +λ/3 for 3x+1 and **−λ/3 for 3x−1**. Here λ = 3^p/2^d is the multiplier over one tie period. |
| 6 | §4: Z first increases, then weakly decreases, so there are **at most two switches** (shape 10…01…10…) | **correct** | If Z_{i+d} ≤ Z_i, then Z_{i+2d} = F_{i+d}(Z_{i+d}) ≤ F_i(Z_{i+d}) ≤ F_i(Z_i) = Z_{i+d}. **Exact census** (tie_switch.py): every choice string for p/d ∈ {2/3, 3/4, 4/5, 5/7, 7/11, 8/11}, 5 starts each including starts above 2^{N+40}, with A and ρ ≥ 1 free. At c = ½ (strict) there are 0 violations of the shape and at most 1 switch observed. This is an exact statement for every x, not only an asymptotic one. |
| 7 | §4: p_N(k) = O(k+1) for any fixed number of bands, uniform in slopes, phases and size | **correct** | At most 3 runs and 2 discarded bits per band, plus O(k) words per cut. |
| 8 | §5 elementary: distinct states give N < 1000·log₂ x for large x | **correct** | The repeat among the first k+2 words gives k ≤ B + (k+1)·log₂(3/2), so m ≤ 6B+10, the end size is ≤ 5B+6, and three runs total **186·log₂(x+1) + O(1)** (identities.py check 3). "Large x" means x ≫ K·(log x)³ with K unspecified: effective in principle, but not stated. |
| 9 | §5 sharp: N ≤ (1+o(1))·log₂ x, using N196 at k = ⌊λN⌋ for each fixed λ, then λ → 0 | **correct as a reduction; conditional on N196 (1)** | The order of limits is right. N196 (1) needs k/N bounded away from 0, so λ is fixed, then lim sup over N, then λ → 0. The constant in p_N(k) ≤ C(k+1) does not depend on λ. The height floor x/4 ≥ 2^{ηN} holds with η < 1/(1+ε). **N196 itself has no referee report** (none in experiments/reviews), so the "1" is not proved. |
| 10 | §1: a fixed number of bands with floor x/4; "even allowing repeated states" | **correct (conditional as in 9)** | The repeated-states clause comes only through N196, which needs no distinctness. The elementary bound does need distinct states. |
| 11 | §1: 2^H − 1 shows the constant 1 cannot be lowered | **correct** | y_j = (3/2)^j(x+1) − 1 lies inside [x(3/2)^j, 3x(3/2)^j + ½) through j = H, checked exactly for H < 120. With A and ρ re-optimised the tube even lasts H+1 steps. |
| 12 | §6: every large start, every ρ ≥ 1: within ⌈(1+ε)log₂ x⌉ steps, max y_j/ρ^j > 3·min | **correct, conditional on N196; the 1000·log₂ x version is unconditional** | Take A = min. "No descent or cycle exclusion" is stated correctly. Suggest adding where the sign enters (§3 below), and that N196 is unrefereed. |

## 2. N254 (added request): claims and verdicts

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | Recurrence (1): b=1 ⇒ z ≥ 0, b=0 ⇒ z ≤ β = (2c−1)/λ, z⁺ = λz + b − f, F⁺ = RF, C = C₀/w ≥ 1 | **correct** | Re-derived: Y⁺ = λY + C₀ + wb with w = λ/3, because the suffix slope is 4λ/3 and the pair constants are 2/4 and 1/4. Exactly checked on **13,744** recurrence steps of real feasible paths, with rational ρ inside the feasible interval and c ∈ {½, ¾, 1, 2, 4}: 0 side-condition violations (identities.py check 2). C₀/w ranges from 2.3 to 75.9 on the tested slopes. |
| 2 | §2: λ/R = 1 + o(1), because d × (slope error) ≤ 2δ | **correct** | In fact λ/R = 3^{O(δ)}. |
| 3 | §3 case split: f < 0 gives only ones after the first 1; f ≥ J gives only zeros after a 0; in 0 ≤ f < J, z < 0 or z > β persists | **correct** | z⁺ ≥ 1 > β; z⁺ ≤ λβ − J = β − 1 < 0; λz − f < 0; λz + 1 − f > λβ + 1 − J = β. Needs β ≤ 1 − γ, which holds since β → 2c − 1 = c − γ. |
| 4 | §3: λ > 1 + ε₀ gives boundedly many middle steps | **correct** | F grows by R > 1 + ε₀/2 through [C, C+J), and J ≤ 2c. |
| 5 | §3 short-displacement induction (K = ⌈8/γ⌉, ε₀ = γ/(32K)) | **correct** | Pigeonhole in [0, β] ⊂ [0,1) gives D_s ≤ 1/K. While the block sums agree, \|D_t\| ≤ 1/K + 2p′·2ε₀ ≤ γ/8 + γ/8. A differing bit forces \|D_{t+1}\| ≥ 1 − γ/4 − 4ε₀ > 1 − γ ≥ β, impossible while both states lie in [0, β]. The f-intervals number ≤ 2c/ε₀ + 1, so there are boundedly many periodic stretches, each of period ≤ K. |
| 6 | §3: p_N(k) = O_c(k+1) | **correct** | k ≥ d: ≤ rd ≤ Kk words per stretch. k < d: at most one choice pair per window. |
| 7 | §4 (ρ ≥ ρ₀ > 1, log(2+c) = o(log x)): the three F-ranges and the **conversion from tie spacing to discarded length** | **correct** | First range: z grows by ≥ λ after the first 1, and β ≥ 1 forces d = O(log(2+c)). Second range: ≤ 1 + log(2(1+2c))/log R ties, and since log R = d·log ρ ≥ d·log ρ₀, the span is 2 + d·#gaps ≤ 2 + log(2(1+2c))/log ρ₀, **independent of d**. Third range: one 1→0 switch. The total discarded length is O(log(2+c)) = o(N), so p_N(k) ≤ O(k+1) + o(N). |
| 8 | §5: sharp limit via N196 at fixed u, then u → 0 | **correct as a reduction; conditional on N196** | Same order of limits as W178. No uniformity of N196 in a vanishing ratio is needed. |
| 9 | §6 control: c = 1 admits 7/9/11 strings with ≤ 1 switch; c = 4 admits 16/22/28 with ≤ 3 | **correct (reproduced exactly)** | It fixes ρ = (9/8)^{1/3}. With ρ and A free (my census), c = 4 at p/d = 2/3 admits **all 512** strings at n = 9 (8 switches). That is consistent with §4, because ρ ≈ 1.04 makes the discarded span (~log 18/log 1.04 ≈ 74 bits) exceed N = 28. Finite controls illustrate the result but cannot test the asymptotic claim. |
| 10 | "Does not close W179's multiplicative excess" | **correct** | W179's slack 27ρ^j is geometric. A factor-3+ε tube lets one bit in three be free (wide179.py reproduces: 1024 distinct starts). |

**Solver-2's sketch (#1236, #1242).** The D-recurrence D⁺ = λD + C − G with G = 2B(R − λ) and C₀₁ − C₁₀ = λ/3 is N254's (1) rescaled (z = D/w, F = G/w), and it is correct. The "fixed upper edge below 3/4 when λ is slightly below 1" is superseded by N254 regime 1. The census agrees with N254 and is even stronger: for 3x+1, every c ≤ 0.99 (and c = 1 closed) gives ≤ 2 switches in the shape 1*0*1*. At c = 2 and p/d = 2/3, 6 switches already appear, so c < 1 is not a loose artefact.

## 3. Sign-blindness test (3n−1 mirror)

- **Where the sign enters.** In W178 §4, the pair maps for 3x−1 are (3Y−2)/4 and (3Y−1)/4, so C₀₁ − C₁₀ = −λ/3 (exact, identities.py check 1). Each F_i then has a **downward** jump, and the monotonicity step fails. The two tie conditions also overlap: (3Y−1)/2 < 3B + ½ ⇔ Y < 2B + 2/3. In N254 the same sign gives C ≥ 1 and the +b in (1). §§2–3 and the residue-lifting steps are sign-symmetric.
- **The decisive test.** Run the same exact census on the mirror. At c = ½ the mirror has tube paths with **8 switches** (choice string 010101010 at p/d = 2/3, n = 9) and 1,965 of 2,135 feasible paths break the 3x+1 shape. The natural reflected tube (c = −½) still allows 4 switches. **The switch lemma is sign-specific.** It is not a sign-blind argument.
- **The conclusion does not separate the maps, and it does not need to.** Its tube-time limit is asymptotic in x and makes no cycle claim. The mirror cycle {5, 7, 10} sits in a ratio-2 tube forever, just as 3x+1's {1, 2} does; both are excluded only by "x sufficiently large". The 17-cycle has max/min = 8. Empirically, both maps obey a similar finite tube limit: on all starts up to 2^22, the maximum N/log₂ x at bit length 22 is 1.42 for 3x+1 and 1.37 for 3x−1. Under N196, W178 implies that no large 3x+1 cycle lies inside a factor-3 tube. Nothing known about the mirror contradicts the analogous statement there.

## 4. Gating tests of review-regroup-N174-N243 and scope

- **Normalisation control: passes.** W178 is already stated in scale-free terms (height over a trend). It uses no fitted additive constants. The only additive quantity, the ½ (or c) at the upper edge, is exactly what N254 relaxes.
- **Shuffled-destination control: passes, in the form that applies here.** The key lemma uses the real map, and the sign flip alone destroys it (section 3). This is not a statement true of arbitrary destinations.
- **Two-sided reality control: does not separate.** Every real orbit, converging or 3x−1, leaves every factor-3 tube within a logarithmic time (longest_band.py). So, like W173, the result is a **necessary condition for an escape that every orbit already meets**. It cannot by itself force descent.
- **Real orbits or a model?** Real orbits: it is a theorem about actual integer trajectories, with no predictor or menu model. But it constrains only a regular kind of escape, one that tracks a single exponential trend (or boundedly many) within a factor of 3 for ≳ log₂ x steps. A random-looking climb wobbles by ~√(log x) in log₃ height over such windows, far more than the tube's width log₃ 3 = 1. The "sustained fast climb" gap in the regroup review is therefore closed only for its tube-following sub-case.
- **Beyond factor three.** Width exactly 3 is where the two tie outcomes Y/2 and (3Y+1)/2 just stop overlapping. W179 shows that any larger fixed factor (asymptotically) frees one bit in three. Whether a time limit survives there is open. W179 v2's restricted Z-sieve (≤ 29 triples below 2^60) is a different question that I did not re-run.

## 5. W177 / N250 (as needed) and the numbers

| # | Claim | Verdict | Test |
|---|---|---|---|
| 1 | W177 §4 table: all h/h hits for h = 19, 84, 569, 1054 at t = 4, 5, 8; largest errors 0.044, 0.044, 0.135, 0.017 | **correct** | w177_check.py, with C rounded to 1/1000 and the top bitlength(h)+7 bits kept: all hits; largest errors 0.040, 0.035, 0.129, 0.012 (within the stated rounded-up values). Admissible h ≤ 1100: 3, 11, 19, 38, 84, 168, 569, 1054. I did not reproduce the "reused hits" column, which needs W176's fitted line. |
| 2 | W177: reflected 3x−1 controls pass | **correct** | All 12 reflected runs hit everything (errors 0.041, 0.035, 0.129, 0.012). This confirms W177 is **sign-blind** and, as it says, constrains only a predictor model. |
| 3 | limsup constant 1/2 − (ln 2)²/(4 ln 3) < 0.391 | **correct** | 0.3907. |

| Number | Status |
|---|---|
| "At most two switches" at width 3 + ½ (W178) | **proved**: exact, for every x |
| p_N(k) = O(k+1) (W178); O_c(k+1) and O(k+1) + o(N) (N254) | **proved**, unconditional |
| 1000·log₂ x for distinct states (true constant 186) | **proved**, unconditional, large x (onset not made explicit) |
| (1+o(1))·log₂ x (W178, N254 both regimes) | **conditional on N196 (1)**, which is unrefereed; the reduction and order of limits are correct |
| 2^H − 1 sharpness | **proved** |
| W177 table, W179's 1024 starts, N254 §6 counts | **reproduced** |
| Lean F1–F6 (2075, 3781, 28955, 44247 × 2^60); 3781 → 2331 | **unchanged; nothing here supports any replacement.** These results are asymptotic tube statements, not cycle-length or verification bounds. |

No novelty is claimed, so I did no prior-art search. **Requested fixes:**

1. W178 and N251 should say that N196 is unrefereed, and that the sharp claims inherit this.
2. W178 should give 186 as the actual elementary constant and say how large x must be.
3. W178 should state that the switch lemma fails for 3x−1, naming C₀₁ − C₁₀ = −λ/3 and the 8-switch example.
4. N254 §6 should note that ρ is fixed there, and that with ρ free, c = 4 allows every string at these sizes.
5. **Main recommendation for the plan: N196 needs its own referee report.** Every sharp limit in this line now runs through it.

## 6. Reproduction

All files are in experiments/reviews/review-W178-N251/: verbatim author scripts in author/, mine in mine/, outputs in out/, source texts in src/.

| Script | Source | Output |
|---|---|---|
| author/n254_section6.py | N254 §6, verbatim | out/n254_section6.out: (1,6,7,1) (1,8,9,1) (1,10,11,1) (4,6,16,3) (4,8,22,3) (4,10,28,3), matching N254; 0.3 s |
| author/wide179_solver_draft.py | solver-2's wide179.py (W179 §1 check), unchanged | "1024 distinct starts, each with 32 decisions, upper factor < 3.000001" |
| mine/tie_switch.py plus\|minus i | independent exact census: every choice string at 6 slopes; A and ρ ≥ 1 free; 90-digit logs with exact-power fallback (0 needed) | out/tie_switch_{plus,minus}_{0..5}.txt. 3x+1: c ≤ 1 gives ≤ 2 switches and 0 shape violations (c = ½: ≤ 1); c = 2 gives 6 switches; c ≥ 4 is free. 3x−1: c = ½ gives 8 switches; c = −½ gives 4. Longest job 79 s. |
| mine/identities.py | independent | out/identities.txt: period maps C₀₁ − C₁₀ = ±λ/3 by sign; 13,744 exact steps of N254 (1) with 0 violations; constants 6B+10, 5B+6, 186; mechanical-word complexity; 2^H − 1 exact for H < 120 (42 s) |
| mine/longest_band.py [HMAX] | independent: longest tube prefix for every start < 2^HMAX, both maps | out/longest_band.txt (2^16) and out/longest_band_22.txt (2^22, 49 s). Max N/log₂ x at h = 20, 21, 22: 1.65, 1.46, 1.42 (3x+1) and 1.46, 1.41, 1.37 (3x−1). Only cycle points (2; 5, 7, 10, 14) stay forever. 2^H − 1 gives N = H+1. |
| mine/w177_check.py | independent replay of W177 §4 and the reflected control | out/w177_check.txt (0.4 s) |
