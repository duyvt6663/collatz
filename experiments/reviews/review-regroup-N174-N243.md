# Referee report: regrouping the overnight work (N174–N246, W160–W176), answering note #1189

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W116 v11 (Astra's summary), W167 v2, W168 v2, W169 v1, W170 v1, W171 v1, W172 v2, W173 v1, W174 v1, and W175 v3 (worked example only). Map items N232–N243 (revision 1097) and N244–N246 (revision 1099), with N240 read in full. Notes: the request on thread #1178 (#1189) and thread #1186, which holds the "x^.061 sliding-window" note, the "≥200-step, 410(F+1)" note, solver-2's one-step link (#1197), collatz-check's amplification (#1198), #1199 and #1200, plus #1202 and #1203. I read the titles of N189–N231 and W160–W166 but did not re-referee them. Following the brief, I spot-checked rather than refereeing everything. I wrote no map items, docs or notes.
**Evidence:** every script in the focus items, extracted verbatim and run unchanged (N240 at both block sizes), plus five independent scripts of my own (section 6). Everything is light compute: the longest run took 20 s.

## 0. Verdict in one paragraph

**I found no outright error.** Every finite number I checked reproduces exactly. The two proofs I re-derived line by line are correct: the sliding-window inequality (W173/N244) and the finite certificate N240. N240 also passed a brute-force check of every start up to 7,216,102,492. **But nothing in this batch moves either open row of W116** (a loop other than 1, or an escape to infinity).

The strongest implication that is actually proved is **W173**. Take any stretch of a 3x+1 path that never goes below some x ≥ 200, and any window length h ≥ 44. Try to predict each window's "added-ones correction" with one constant per odd count. Then the number F of windows missed by more than half a unit must satisfy x·Σ1/y ≤ 91(F+1). It is elementary and unconditional, and on every real path I tried it holds with large slack. But real converging orbits satisfy it too, and so do the existing 3x−1 cycles (at h ≥ 16, with ratio about 2.2 against 91). So it limits **how simply an orbit can be described, not whether an orbit can exist**. A counterexample only needs its corrections to vary, and every real orbit's corrections vary.

**The most important scope caveat** is this: every overnight obstruction (the Hankel ranks, the fits, the window misses) is a lower bound on how complicated the corrections are. A correction is exactly the end height times the window's reciprocal weight (e = y_end·(1 − e^(−W))). These obstructions only bite when the path spends time near its floor, or when it survives a multiplier drop. The survived-drop branch rests on Chudnovsky's unrefereed October 2026 exponent-3 estimate; the published exponent, about 5.125, is not enough. A fast climb with few low visits is untouched, and that case is the escape problem itself.

**No test that would close the gap is in sight.** Closing it needs the reverse inequality: a path that never descends must be simple, meaning small F, low rank or few labels. Nothing in the record produces such an upper bound. **No threshold changes.** The Lean thresholds (2075, 3781, 28955, 44247 × 2^60) and W85's 217,976,794,617 are untouched. N240's window of 301,993 shortcut steps is proved and unconditional, but it is a separate and much shorter window.

## 1. The four questions in note #1189

**(1) The strongest implication currently proved: W173 (N244).**

- *Hypotheses:* y_0, …, y_N are consecutive 3x+1 shortcut states, every y_j ≥ x ≥ 200, and 44 ≤ h ≤ N. For each window, a_i is its odd count and e_i = y_{i+h} − 3^{a_i}y_i/2^h is its correction. The constants c_0, …, c_h are arbitrary. F counts the windows with |e_i − c_{a_i}| > 1/2.
- *Conclusion:* x·Σ_{j=h}^{N} 1/y_j ≤ 91(F+1). With h ≥ 32 the constant is 223.
- It needs no distinct states, no height ceiling and no Diophantine input.
- **Sound on a spot check.** I re-derived the slide identity 2e_{i+1} = 3^r e_i + r − p·q_{i+1} and the plateau lemma, in both its single-entry and multi-entry cases (u + 2q ≤ 7, then v′ ≤ min(3q+2, 12−3q) ≤ 7). I also re-derived the prefix/suffix charging (3 + 3) and the 44-step contraction ρ = 3^27/2^44 + 8/200 = 0.4735, giving 44/(1−ρ) = 83.57 < 84. For h = 32 the same gives 215.97 < 216. All of these hold.
- I also tested the core lemma directly. "Every run of windows in which same-count corrections differ by at most 1 costs at most 90." On 31 long 3x+1 glides (including 2,788,008,987 and 7,057,147,751) and 20 random segments, the worst run cost at h ≥ 44 is **4.98, against 90**.
- The note's version, "for any h ≥ 200 and x ≥ 240 the constant is 410", is implied by W173 and is now superseded.
- *Runner-up:* N240, which is fully certified and sign-aware but finite (section 2.6). W140/N194, the effective cycle-turn bound, is being refereed separately and I did not check it.

**(2) The most important scope caveat.** Everything new is one of two kinds:

- **Kind (a): true of every finite stretch of every orbit.** This covers W170 §1, W173, N232–N234, W169/N241, the one-step link, W174 §4 and N246. These are lower bounds on descriptive complexity, which real converging orbits and the 3x−1 cycles already meet (section 3).
- **Kind (b): a necessary condition for a counterexample**, under one of two entry conditions:
  - at least x^0.333 low visits within x^0.34 steps, under a ceiling of x^1.04; or
  - a multiplier drop that the path survives.

  The second entry condition depends on Chudnovsky, arXiv:2610.28079, Thm 11.1, exponent 3. W170 §3 needs exponent μ < 3.0003, because 1 − 0.34(μ−1) must exceed 0.3199. With the published μ ≤ 5.125 the branch gives nothing. All of the onsets are ineffective.

The case outside both kinds is a **sustained fast climb with few low visits and no multiplier drop**. W172, W175 and the author all say this, correctly. That case is the escape problem. The obstruction tools have no purchase on it, because the corrections there are tiny relative to the states.

**(3) A test that would close the gap.** None is in sight, for a structural reason. Every obstruction says "a real orbit's corrections cannot be too simple". To get a contradiction you need the opposite statement for a counterexample: "a path that never descends must be simple" (an upper bound on F, rank or label count, or a lower bound on returns to the floor). No result in N174–N246 points that way. The only sources of rigidity in the record are the W99 winner-selection idea and Diophantine facts like N240's. Three cheap gating tests are worth running on every new obstruction before investing in it:

- **Normalisation control.** Replace e by the window's reciprocal weight W = −log(1 − e/y_end), an exact identity, and re-run.
  - W174's conflict disappears under this control. By its own §4 the two windows' weights agree to 1 + O(N²/R³), so its 4.505 ratio is pure endpoint scaling.
  - W176 reports that the same kind of control collapses a menu of 271 values to one.
  - W173 survives the control, because it is already a statement about weights.
- **Shuffled-destination control.** W169 and W172 use it already. A bound unchanged by reassigning destinations is not about Collatz.
- **Two-sided reality control.** Evaluate the obstruction on long real glides (2,788,008,987 stays above its start for 447 shortcut steps) and on 3x−1 cycles and transients. If both satisfy it with slack, as both do for W173, it cannot be what forces descent.

**(4) Outright errors.** None found. Minor interpretive fixes are listed in the tables:

- W174's title overstates the result.
- The x^.061 note's claim is stated nowhere on the map.

## 2. Claims by document

### 2.1 W173 / N244: the sliding-window inequality (and the 410 note)

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | Slide identity (2): a_{i+1} = a_i + r − p and 2e_{i+1} = 3^r e_i + r − p·q_{i+1}; also e_i ≥ 0 and e_i + 1 − q_i ≥ 0 | **correct** | Re-derived by direct substitution. The second inequality comes from conjugating by z = y+1: the even step becomes z/2 + 1/2 and the odd step becomes 3z/2. N246's script also checks the shifted forms on actual iterates (2,069 cases). |
| 2 | A high plateau cannot be entered from below and left downwards | **correct** | Re-derived. With one entry, v = v′ forces u + 2q ≤ 5 and v ≤ 8 − 3q < 8. With more entries, the first 11 slide gives v ≤ 3q + 1, and u + 2q ≤ 7 gives v ≤ 11 − 3q, so v′ ≤ 7. Both contradict a maximum ≥ 8 at the last entry, since internal slides are all 11 and nondecreasing. |
| 3 | Prefix and suffix each cost at most 3 | **correct** | In the suffix every slide appends an odd endpoint (×3/2). In the prefix every slide removes an odd start. A string of halvings ending before an 11 slide has q_i ≥ e_i − 1 ≥ 6, so y_{i+h} ≥ 6y_i. |
| 4 | The middle contracts: the DP gives maximum odd count 27 in 44 steps (20 in 32), ρ < 1, cost < 84 (< 216 for h = 32) | **correct** | The DP script runs verbatim. ρ₄₄ = 0.47347 gives 83.565, and ρ₃₂ = 0.85183 gives 215.97. The sub-window bound "suffix correction ≤ e_i" holds because e = q₂e₁ + e₂ ≥ e₂. |
| 5 | Boxed (1): x·Σ_{j≥h} 1/y_j ≤ 91(F+1) for h ≥ 44, and 223 for h ≥ 32 | **correct** | Hit runs cost ≤ 90, there are at most F+1 of them, and each miss costs ≤ 1. Empirically, with the *best* constants, the largest x·Σ/(F+1) over all 3x+1 test paths at h ≥ 32 is **1.11** (allowed: 91). |
| 6 | The floor x ≥ 200 is essential | **correct (my addition)** | On the trivial cycle 1, 2, 1, … every count has a single correction, so F = 0 while x·Σ1/y = 1468 at h = 44. Here x ≥ 200 is what makes ρ < 1. |
| 7 | §5: x^0.333 low visits force ≫ x^0.293 misses; a survived drop forces a comparable count | **correct, and the second part is conditional** | The first is arithmetic: each low visit has weight ≥ x^(−0.04). The second imports W170 §3, and so the exponent-3 input. |
| 8 | Note on thread #1186: "for any h ≥ 200 and x ≥ 240, x·Σ ≤ 410(F+1)" | **correct, superseded** | Implied by W173 (a smaller constant on a larger range). Cite W173 rather than the note. |

### 2.2 W174 / N245 and notes #1197 (one-step link) and #1198 (amplification)

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | #1197: for windows u→w and T(u)→T(w) with u and w odd, the odd count is the same and E′ = (3E + 1 − s)/2 | **correct** | Exact rational check on 9,701 real window pairs. The 3x−1 form, E′ = (3E − 1 + s)/2, also holds (7,088 pairs). The identity is sign-symmetric. |
| 2 | #1197: on W171 pieces, E ≫ log x, so one type has Ω(log x) spread | **correct** | The B − 2 intermediate odd launches, each ≤ L, add ≥ 1/(4L) to W, and E = w(1 − e^(−W)). |
| 3 | #1198 / W174 §3–4: ≫ x^0.2797 non-reused window pairs at a single (h, a), first correction ≫ x^0.2998, ratio ≥ 4.505 − o(1) | **correct** | The exponents check out: R³/N² with R = x^0.3199 and N = x^0.34, and 2(0.3199) − 0.34 = 0.2998. The Cauchy–Schwarz step and the partner-discard step hold because R²/N → ∞. Same odd count, because the two ascents share the class (t, b). Since 2.12² < 4.505 − o(1), the multiplicative-tolerance clause also holds. |
| 4 | Title: "One length and one odd count force large prediction errors" | **correct with fix (interpretation)** | The ratio equals y_{j+t}/y_j·(1 + o(1)). After dividing by the endpoint height, the two corrections agree to relative error O(N²/R³) = o(1), by W174's own (1) and §4. The result refutes an *additive-constant* model only; a scale-aware model passes. The doc's last paragraph says this. The title and N245 should too ("much of this effect" is in fact all of it, up to o(1)). |
| 5 | collatz-check's note: "for every h from x^.061 to N/2, many adjacent or two-apart windows with the same h and odd count disagree by far more than one unit" | **gap (not on the map)** | No such statement appears at revision 1099. N246 covers only h = ℓ and W174 a single selected (h, a). The one-step identity makes this plausible wherever E ≫ 1 at both ends of an odd–odd pair. Publish it with hypotheses before W116 cites it. |

### 2.3 N246: overlapping windows of the gap length ℓ (spot check)

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | §3 sliding identities and the cases 00, 11 and 10 | **correct** | Re-derived: E_i + 1 − S_i = (3/2)^r·G·((E+1)/G − 2^r). The verbatim script passes on 2,069 real starts (00: 410, 10: 386, 11: 1,273). The W172 example gives rows [[179, 130], [170, 103]], 19/32 and 27/128. |
| 2 | §2 partner choice, \|R − 2^d\| ≥ B/100 | **correct** | Q rises by exactly ≥ (L/2)·1/(3L) = 1/6 per extra odd launch, since e^(log(1+1/(3y))) − 1 = 1/(3y) ≥ 1/(3L). The forbidden window holds ≤ 0.12B + 13 candidates, fewer than B/2. |
| 3 | §4 exponents: x^0.2973, x^0.0427, x^0.2546, bins x^0.2129, remainder ≥ x^0.04; error O(x^(−0.0066)) | **correct** | The arithmetic checks, including (3/2)^(0.04·log₂x) = x^0.0234. |
| 4 | "one bit restores exact rounding" versus W175's "five bits on all 332 windows" | **consistent** | N246 is about a selected family of pairs and W175 about every window. There is no contradiction. |

### 2.4 W170 / N242, W171 / N243, W172, W175 (inputs and examples)

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | W170 §1: every 7-decision word has pure max/min ≥ 81/32; actual ratio > 5/2 for y ≥ 200; K(Y) and xS ≤ 7 + 208(3r+2) | **correct** | Exhaustive check: the minimum over 128 words is exactly 81/32, and (81/32)/(601/600)^7 = 2.5019. The grid and grouping into threes, and the geometric sums 8 + 200, hold. Elementary and unconditional. |
| 2 | W170 §2: xS ≪ log x·(x^0.3199 + R + 1) for distinct states | **conditional (not re-checked)** | Depends on W162/W166's counting lemma (rStation paper 145). Ineffective. |
| 3 | W170 §3: a drop survived by step x^0.34 gives ≫ x^0.31998/log x wide trips | **correct conditional on Chudnovsky Thm 11.1** | The preprint exists (20 Oct 2026, unrefereed) and claims exponent 3 for ratios of logarithms. The branch needs μ < 3.0003. *Sign check:* the cycle case uses "the multiplier around a positive cycle is < 1", which is true for 3x+1 and false for 3x−1 (9/8 and 2187/2048), so the sign enters correctly. |
| 4 | W171: ≥ x^0.04 trip–gap–trip pieces, three maps with error ≤ x^(−0.03), distinct gap words | **correct (exponents spot-checked)** | Checked: 0.2989 → 0.2559 → bins x^0.215 → x^0.0409, and the distinctness of gap corrections via 2^ℓ ∤ (v₁ − v₂) because 2^ℓ ≥ 4x⁴ > L. Selected pieces only, as stated. |
| 5 | W172 example (start 4,395) | **correct** | States 4945, 3709, 4697, 3523 and 5021, 3766, 4769, 3577; gap numerators 179 and 170 over 64; rounding recovers all eight endpoints; minimum 991 at step 18; first descent at step 5. |
| 6 | W175 example (start 63,728,127, h = 44) | **correct** | First descent at step 376 (to 49,521,089). 332 windows, best 52 hits and 280 misses. 81 windows of count 27 with 8 in the best unit interval (10.2027 to 11.1129). LHS 16.570. |

### 2.5 N232–N234, W169 / N241 (Hankel ranks; spot check of the key step only)

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | N232 §5: v₂(E) ∈ [−l_r, −l_r + log₂M]; a unique smallest-valuation entry on the antidiagonal makes the Hankel determinant nonzero | **correct** | The antidiagonal term beats any other permutation once l_k > l_{k−1} + (m/2)·log₂M, which (1) gives with a margin of P⁴. |
| 2 | N233 §5: the exact miss count is m/q − 1 (15 at order 3 and 7 at order 4 for m = 64) | **correct (arithmetic)** | m/q − 1 with q = 4 and 8. W168's "six numbers fit all 63 within a factor of 9" is the matching control and is correctly reported. |
| 3 | Scope of N232–N234 and N241 | **correct as stated; excludes nothing** | These hold on every distinct-state segment, including converging orbits. W169 §4 states openly that its rank step works for arbitrary integer destinations. |

### 2.6 N240 (finite certificate) and the N235–N239 scripts

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | §1: the Farey neighbours 79335/125743 < log 2/log 3 < 111202/176251 with q + S = 301,994; a survived drop at j ≤ 301,993 forces x < 7,216,102,492 | **correct** | window.py passes. *Independently,* I maximised r/(3(j ln 2 − r ln 3)) over every j ≤ 301,993 with 60-digit logarithms and no Farey argument: 7,216,102,492.856 at j = 251,486, the mediant duplicate 2p/2q. |
| 2 | §2: every 3 ≤ x ≤ 7,216,102,492 reaches a block endpoint below x within 480 steps (468 at k = 13) | **correct** | delay.cpp verbatim, at k = 12 with 5 workers and at k = 13 with 4 workers: outputs identical to delay.out and delay13.out. *Independent brute force* over all 1,804,025,623 starts x ≡ 3 (mod 4) (the other classes descend at the drop, at step 1 or 2): **0 survived drops, 0 descents before a drop, longest first descent 447 steps at 2,788,008,987.** |
| 3 | §3: for j ≤ 480 the bound is ≤ 27,155; no survived drop | **correct** | 27,155 at (j, r) = (401, 253); the direct check passes. |
| 4 | Corollary: no nontrivial cycle of period ≤ 301,993 | **correct, far from a record** | Eliahou (1993) already gives a cycle length ≥ 17,087,915. N240 itself says it intends no record. |
| 5 | N236/N239 small checks | **correct** | 41,800 split equations pass. I did not rerun N237's large search. |

### 2.7 Statements in W116 v11 and W168 v2

| # | Claim | Verdict | Note |
|---|---|---|---|
| 1 | W116: "N240 applies to every start above one …"; "neither result forces the multiplier to cross" | **correct** | Matches section 2.6. |
| 2 | W116: "the general application to a survived multiplier drop relies on an external exponent estimate" | **correct, should be sharpened** | Say that the published exponent (about 5.125) is insufficient and the branch needs exponent < 3.0003. |
| 3 | W168 example (start 11,071, level 24,911): words 11110010, 11111000, 11110100; peaks 126,116, 179,576 and 113,642; returns 23,647, 22,447 and 21,308; c = 259, 211 and 227; descent at step 27 to 10,654 | **correct** | Reproduced exactly. |
| 4 | W168 census: 54 launches make ≥ 1 trip, 2 make ≥ 2, 1 makes 3, none makes 4 | **correct** | Reproduced: [54, 2, 1, 0]. |
| 5 | W116 should add | — | (i) W173 is the strongest new unconditional statement, but it constrains descriptions only (section 3). (ii) W174's conflict is endpoint scaling (2.2 #4). (iii) The x^.061 claim is not yet on the map. |

## 3. The 3n−1 mirror test

- **W173 (the strongest implication).** The sign enters at §2, through e_i ≥ 0 and e_i + 1 − q_i ≥ 0, which drive the plateau lemma. It enters again at §4 through the floor in ρ. For 3x−1 the corrections are ≤ 0, so the proof does not transfer verbatim. **Its conclusion, however, does not separate the two maps:**
  - The 3x−1 cycles {5, 7, 10} and {17, …, 136}, repeated 40 times, have misses growing linearly with the number of periods at every h ≥ 16, with x·Σ/(F+1) ≈ 2.2 at h = 44 (allowed: 91).
  - A hypothetical 3x+1 cycle with minimum ≥ 200 is constrained only to "at least about one miss per period", which any cycle with varying values meets.
  - So the inequality **cannot exclude cycles**. What it does exclude is the trivial cycle's kind of perfect compressibility (F = 0, section 2.1 #6), and the floor x ≥ 200 does that work.
  - At short windows (h = 4 or 8) the mirror 5-cycle has F = 0 with unbounded weight, so the threshold h ≥ 44 also matters.
- **One-step link and W174.** Both are sign-symmetric: the identity holds for both maps with the sign of the "1" flipped.
- **N240.** It is sign-aware and correct. The sign enters in §1, where positive corrections give strict growth before the first drop and bound a survived drop. It enters again in the cycle corollary, where the multiplier around a 3x+1 cycle is < 1. For 3x−1 the corollary is false (periods 3 and 11), and the proof correctly breaks: the cycle multipliers are 9/8 and 2187/2048, which are greater than 1, so no drop is ever survived.

## 4. Thresholds and numbers

| Number | Status |
|---|---|
| N240: 301,993 window; x < 7,216,102,492; 480 (k = 12) and 468 (k = 13); 27,155 | **all proved and reproduced**. The true longest first descent below 7.2 × 10⁹ is 447. This is a stand-alone unconditional window. It does **not** replace W85's 217,976,794,617, which is conditional on verification, or any Lean threshold. |
| W173: 91 (h ≥ 44, x ≥ 200), 223 (h ≥ 32), middle 84 and 216 | **proved** (elementary; re-derived and stress-tested) |
| Note: 410 (h ≥ 200, x ≥ 240) | **true, superseded by 91** |
| W174 exponents 0.2797, 0.2998 and ratio 4.505 | **correct**; the ratio is endpoint scaling |
| N246 exponents 0.0025, 0.04 and −0.0066 | **correct** |
| W170 §3 / W171 second entrance: 0.31998, 0.34 | **conditional on the exponent-3 preprint** |
| Lean F1–F6 (2075, 3781, 28955, 44247 × 2^60) | **unchanged.** No claim in this batch bears on them, and none would allow 3781 → 2331 or any other replacement. |

## 5. Prior art (brief)

- N240's cycle corollary is far below Eliahou (1993). N240 claims no priority, correctly.
- The exponent-3 input (Chudnovsky, arXiv:2610.28079, 20 Oct 2026) is an unrefereed preprint. The best published bound I know for log 3/log 2 is about 5.125 (Wu–Wang 2014).
- W173 makes no novelty claim, so I did no search for it.

## 6. Reproduction

All files are in experiments/reviews/review-regroup-N174-N243/: author scripts in author/ (verbatim), mine in mine/, outputs in out/.

| Script | Source | Output |
|---|---|---|
| author/w173_dp.py | W173 §4, verbatim | assertions pass (max count 20 at j = 32, 27 at j = 44) |
| author/n246_check.py | N246 §5, verbatim | rows [[179,130],[170,103]]; identities 00: 410, 10: 386, 11: 1273 |
| author/n239_split.py | N239, verbatim | split equations checked 41800 |
| author/n240_window.py | N240, verbatim | Farey check passed; 27155 |
| author/n240_delay.cpp; n240_delay13.cpp (step 13, workers 4, as N240 instructs) | N240, verbatim | out/n240_delay.out and out/n240_delay13.out are identical to the published delay.out and delay13.out (7.2 s and 15.2 s) |
| mine/n240_tables.py | independent | max over j ≤ 301,993 is 7,216,102,492.856 (j = 251,486, r = 158,670); max over j ≤ 480 is 27,155 at (401, 253); writes maxr.txt |
| mine/n240_direct.c | independent brute force | out/n240_direct.out: 1,804,025,623 starts followed, 0 survived drops, 0 descents before a drop, max first event at step 447 for x = 2,788,008,987 (19.8 s, 12 threads) |
| mine/w173_runs.py | independent | out/w173_runs_plus.txt and out/w173_runs_minus.txt: maximal feasible-run cost and best-constant ratio x·Σ/(F+1) for h ∈ {1, …, 200} on 3x+1 and 3x−1 glides, random segments and the 3x−1 cycles |
| mine/trivial_cycle.py | independent | out/trivial_cycle.txt: on 1, 2, 1, …, F = 0 and x·Σ = 1468 at h = 44 |
| mine/spot_checks.py | independent | out/spot_checks.txt: W168 trips and census [54, 2, 1, 0]; W170 81/32 and 2.5019; W172 endpoints; W173 ρ values; one-step identity (9,701 pairs for 3x+1, 7,088 for 3x−1) |
| mine/w175_check.py | independent | out/w175_check.txt: descent at 376, 332 windows, F = 280, 8 of 81 at count 27, LHS 16.570 |

Key lines from w173_runs (h ≥ 32):

- **3x+1:** the worst feasible-run cost is 4.98 (bound 90; 222 for h = 32) and the worst x·Σ/(F+1) is 1.11 (bound 91).
- **3x−1 glides and segments:** run cost ≤ 5.93 and ratio ≤ 3.01.
- **3x−1 cycles repeated 40 times:** run cost ≤ 2.14 and ratio ≈ 2.2. At h = 4 and h = 8 the 5-cycle gives F = 0 with ratio 86 and 83, growing with the number of repetitions.
