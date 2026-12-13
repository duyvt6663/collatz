# Referee report D: W11, N48 and the runnable N13 code in W10

**Reviewer:** D (independent Claude referee), 13 December 2026.
**Objects:** W11 v1 ("Why the current cycle count cannot reach the verified cutoff"), map item N48 v1 (dead end under N13), W10 v1 (the three N13 Python files), with N13 v3 and W08 as context. I compared numbers with the Lush run in `experiments/w09-cycle-residue/` and the earlier N13 review (`review-N13-cycle-lemma.md`) only after doing my own computations.
**Evidence:** independent scripts were written from the text and kept out of the repo (scratch: `indep.py`, `controls.py`, `brute2.py`). The key snippets are reproduced in section 7. W10 and the W11 script were extracted verbatim from the docs and run unchanged.

## 0. Verdict in one paragraph

I found **no invalid implication** in W11, N48 or W10. Every number I was asked to check reproduces. The coefficient at the published deficit is 28954.38551. The zero-deficit value is 28769.381564266637 (three independent evaluations agree to all shown digits). The window-family floor is A(G−1/4) = 20855.4022, which clears 20855.4 by only 0.0022. The 44-step path is reproduced by an independent construction (2-adic lifting) that gives the same start. The ratio pair (114208327604+5P)/(72057431991+5Q) survives the raw strip at 2075. In fact **76 ratios with K < b+Q survive at 2075, 70 of them off the P/Q line** (81 and 75 at 2^71; exactly the six P/Q multiples at 28955). N48 is a sound **dead end for one proof structure**, and it says so. Its scope wording is correct. The strongest objection is that W11's window theorem is narrower than its headline. It covers schemes that charge high starts by their own u_i. A sharper version of the same algebra gives the general rule: any scheme that covers some starts by their own u_i alone certifies at most the smallest u in that class. To reach 2075, no start of height 0 or 1 may be covered that way (section 4). The proposed gate (closure inequality, W11 path, 3n−1 mirror) is the right direction but **not sufficient**. The mirror is vacuous for statements that assume the minimum is at least 2^71, because no known 3n−1 cycle is that large. I recommend adding a zero-deficit ceiling test and a rational-cycle control (section 5). On W08's core question: **no.** Nothing here distinguishes a minimum of 1 from a larger minimum. That separation comes only from the external verification (C06).

## 1. What is prior art, what is conditional, what is unsupported

| Item | Status |
|---|---|
| Cycle equation D = L ln2 − K ln3 = Σ ln(1+1/(3x_i)) and the ratio bracket in N13 §1 | **Prior art** (Böhm–Sontacchi 1978 cycle formula; Eliahou 1993 continued-fraction method). |
| Balanced (Sturmian/Christoffel) rational cycles used as a control in section 5 | **Prior art** (Lagarias 1990, rational cycles of 3x+1; cycles of 3x+k). |
| Parity word of length s fixes the start modulo 2^(s+1) (W11 §"window length", Lush k ≤ 32 run) | **Prior art** (Terras 1976 / Everett 1977 bijection). |
| N13 §2–3 grid, window cost and deficit; W11's ceilings derived from them | **Project work.** Elementary, computer-checked, no external hypothesis. |
| Bařina verification below 2075·2^60 (C06) | **External computational hypothesis.** It is published to 2^71. The 2075 figure comes from a live project page (C06 conditions). W11 uses it only as the comparison value. All W11 conclusions also hold at 2048 (checked). |
| Hercher Cor. 29 (N13 §4) | **External, refereed (JIS 2023), not rerun.** W11 does not depend on it. |
| Unrefereed 2026 preprints (Mazur, Leen, Petojević–Tamura) | **Not used** by W11, N48, W10 or N13. No conditional deduction rests on them here. |
| Unsupported steps | **None found.** N48's title says "cannot reach", which is proved only for the deficit-only family with the 4T charge. N48's body and W11 state that scope. |

## 2. Claim-by-claim verdicts (W11 and N48)

Notation as in W11: A = Q/(3δ·2^60), G = 1/(2 ln 2) + 1/Q, δ = P ln2 − Q ln3, B = 2075·2^60, D = tδ with 1 ≤ t ≤ 6.

| # | Claim (location) | Verdict | Evidence, strongest objection, correction or test |
|---|---|---|---|
| 1 | M < A·2^60·e^(2D)(G − U) on the P/Q branch, and reaching 2075 needs U_* ≥ G − 2075/A > 0.67445 (W11 "best possible outcome") | **correct** | From tδ = D < Σ1/(3x_i) we get mean(M/x) > M·3δ/Q, so M < A·2^60·mean(M/x). The §2 bound then applies. Computed at 110 digits: δ = 8.98654870862·10⁻¹³, **A = 44246.33908290**, **G − 2075/A = 0.6744509852** (margin 9.9·10⁻⁷ over 0.67445; the script's rational assert covers this). *Objection:* none. Using e^(2D) ≥ 1 makes this a necessary condition, which is the right direction. |
| 2 | Coefficient 28,954.38551 at F = 565835263630 (W11 bullet 1, N48) | **correct** (computation) | Mine: 28954.385507078928763 with the 1/(1−12δ) factor and 28954.3855067667 with e^(2D) = 1. Lush and the W11 script agree. F/Q = 4.1143, U_* = 0.0669570. |
| 3 | Zero-deficit coefficient 28,769.38156 (W11 bullet 2, N48) | **correct** (computation) | Mine: **28769.381564266637117077** (1/(1−12δ)) and 28769.381564266637117075 (e^(12δ)). The Lush value is 28769.381564266637117077. The bound depends on δ only through e^(12δ) − 1 ≈ 1.08·10⁻¹¹, so the choice of factor is irrelevant. U_* ≤ 70/984 = 0.0711382. |
| 4 | U_* = (T − F/K)/(16w + 4T) < 1/4 for every window length and target, so the coefficient is > A(G − 1/4) > 20855.4 (W11 "changing the window length", N48) | **correct with scope** | Derivation checked: T ≤ 4T·u_i for h_i ≥ 1 (u_i ≥ 1/4), T ≤ 16Σ_{j=1..w}u_{i+j} + deficit_i for h_i = 0. Summing gives TK ≤ (4T + 16w)KU + F. F ≥ 0 and w > 0 give U_* < 1/4. **A(G − 1/4) = 20855.40222**, so ">20855.4" holds by 0.0022 (rational-bound assert passes). *Objection:* the obstruction comes from charging every positive-height start by its own u_i. It is not a property of residue counting. W11 says this ("leave this charge … intact"), but N48's title does not. *Sharper statement (my derivation):* if a class S of starts is covered by its own u alone, then U_* < inf_S u_i. Since u = 2^(−r)(1−2^(−h)), reaching 0.6745 requires every self-charged start to have h ≥ 2 and r ≤ 0.153 (h = 2), or r ≤ 0.568 (h → ∞). **No start of height 0 or 1 may be self-charged.** Starts at those heights must be paid for by windows or by global counts. |
| 5 | A 44-word fixes the start mod 2^(s+1) with s ≥ 44, so tracking bits mod 2^32 adds nothing (W11) | **correct** | This is the parity-vector bijection. The Lush run confirms it at k = 12…32: terminal (H, cost) histograms identical on all 45 intervals, deficit unchanged. *Objection:* only "by itself". Bits combined with a second condition (e.g., the same M for all windows) could matter. W11 says this. |
| 6 | Start 3,517,347,690,354,921,331,707; 44 transitions within [start, 3B); mean B/x ≈ 0.49574; first drop below B at transition 66 (W11 "real trajectory") | **computation: correct** | Independent construction: I built the required T-parity word (s_j = ⌊j log2 3⌋, plus final oddness; 70 bits) and lifted it bit by bit. The residue mod 2^70 is unique, and the start in [B, B+2^70) **equals W11's number**. Own simulation: mean B/x over inputs 0–43 = 0.495744, max x/B = 2.907, first x < B at index 66. |
| 6′ | "A uniform estimate based only on staying above the cutoff within an isolated window fails" | **proof audit: correct, scope narrow** | Averaging windows gives the cycle mean, so a uniform per-window bound ≤ 2075/A = 0.046897 would suffice. The witness has 0.4957, 10.6 times larger. Real paths satisfy the P/Q grid relation to within 44·(P/Q − log2 3) ≈ 4·10⁻²² plus log corrections ≈ 44/(3B), so the witness is not excluded by phase consistency either. *Objection:* the witness is not special. Because 2^(s_44+1) = 2^70 < B, **every** 44-word is realized by some integer in [B, 2B + 2^70). The witness only shows that the balanced word is one of them. It says nothing against N13-type counting, which bounds how *many* windows are cheap. W11 does not claim it does. |
| 7 | K = 759697658551, L = 1204092300689: LQ − KP = 1, 0 < L ln2 − K ln3 < K/(3B), K < b+Q, L < a+P; "an improved proof must cover this pair" (W11 "separate obstacle", N48) | **correct; understated** | Verified exactly. A complete lattice enumeration in the unimodular basis (q0, p0), (Q, P) gives **76 survivors with K < b+Q at 2075**: 6 on the P/Q line and **70 off it**, with LQ − KP from 1 to 21. At 2^71 there are 81 survivors (75 off-line). At 28955 there are exactly the six tP/tQ, which independently confirms N13 §1. *Mitigation W11 hints at, made precise:* every survivor has L/K ≥ P/Q (the bracket forces this), so D/K ≥ δ/Q and M < A·2^60·mean(M/x) holds for all of them with the same A. Off-line ratios have strictly larger D/K. For the W11 pair, K/(3D) ≈ 0.50·Q/(3δ). They are therefore easier than the P/Q branch. What needs a new proof is only the extension of §2–3 (grid of size K with phases iL/K, DP cuts at −jL mod K) to 70 more ratios, or a ratio-free argument. This is bookkeeping, not a new obstruction. |
| 8 | "These obstructions apply to that proof structure, not to all residue methods" (N48) | **correct** | It is the right scope. Change N48's title to "…with the 4T high-start charge…" so the title states the same limit as the body. |

**First invalid implication:** none found.

## 3. W10 (runnable N13 code)

**Computation verdict: correct.** All three SHA-256 checksums match W10. `cycles.py` prints (217976794617, 1411629234715) and 565835263630. `reverse_count.py` prints 565835263630. Both unit tests pass (0.34 s). The W11 script runs and its asserts pass.

**Proof-audit verdict (code against N13 text): correct.** All rounding in the certificate goes the safe way. The value of A uses the lower δ bound, the mean uses 1/(2·lower ln2), and the loss uses floor costs. `ln_bounds` has a valid geometric tail majorant. `loss(r, h)` is exactly ⌊16(1−2^(−h))/(1+r/Q)⌋. `width` equals 44247·2^60·(1.4(w−z)+10)/Q, and `stride` = 2^(s+1) with s = f_44 − H. *Objection:* the brute-force test caps exponents at 5. *Test:* I reran it with caps 5 and 8 at (length, target) = (5, 16) and (6, 20). The totals are identical (14005166614257518973812 and 11200745964974201367990), so the cap hides nothing at these lengths. *Note:* W10 checks arithmetic and enumeration only. It cannot check the reduction from cycles to the DP. The earlier referee C and this report audit that reduction by hand.

## 4. What any successful inequality must achieve (derived, not speculative)

1. **Target.** To contradict M ≥ B, show mean(B/x_i) ≤ 2075/A = **0.0469** over the cycle's odd elements. Elements in [M, 2M) each contribute more than 1/2·(M/B) ≥ 1/2. So, at M = B, **fewer than 9.4% of odd elements may lie below 2M**, even if all the rest were infinitely high. Equivalently, the certified U must exceed 0.6745 out of a maximum of G = 0.7213.
2. **No self-charging at low height** (section 2, item 4). Starts with h ≤ 1 must be paid for by windows or global counts.
3. **Counting words is not enough.** The DP's per-path bound 1 + ⌊W/2^(s+1)⌋ is almost always 1. In that regime it counts parity words, not integers. N13 already retains 6.1·10^10 cheap 44-paths against K ≥ 1.375·10^11 starts. Longer windows have more cheap words. There are about 2^75 integers in [M, 32M), far more than K ≈ 2^37 elements of the cycle, so distinctness alone cannot force a small low-height fraction.
4. **Integrality at scale must enter.** Section 5 shows that the balanced rational cycle satisfies N13 §1–2 and every 2-adic window statement, and sits exactly at the U = 0 ceiling. N13's only gain over it (31917 → 28954) comes from counting integers in intervals of width W ≈ 2^42 against residue strides of at least 2^45.

## 5. Is collatz-check's gate right? What the inequality must look like

**Recommendation under review:** before more searches, require a cycle-closure inequality that passes the W11 path and the 3n−1 mirror.

**Verdict: right direction, insufficient as stated.**

- **The W11 path test is necessary and decisive for local arguments.** A proposed inequality must not depend only on per-window bounds, because each window shape is realized above B. Its strength must come from closure: the heights h_i form a path that returns to 0, Σa_i = L, all elements share one M and are distinct, and x_0 = Σ3^(K−1−j)2^(A_j)/(2^L − 3^K) is an integer.
- **The 3n−1 mirror is necessary but vacuous here.** I computed the four small cycles: 3n+1 at 1 and 3n−1 at 1, 5, 17. Their mean(M/x) values are 1.000, 1.000, 0.857 and 0.476. Each fits the mirrored N13 identity: for the 17-cycle, K·mean/(3|D|) = 16.90 against M = 17, and for the 5-cycle 4.85 against 5. Every scale-free form of item 1 ("mean(M/x) ≤ 0.047") is refuted by all four, **including the trivial 3n+1 cycle**. So any useful lemma must use the hypothesis M ≥ 2^71. Under that hypothesis no known 3n−1 cycle qualifies, so the mirror can refute only steps that never use size. It cannot test the size-dependent counting step, and that step does all the work.
- **Add two cheaper and sharper gates:**
  1. **Zero-deficit ceiling first (algebraic).** Before any search, state the replacement for "T ≤ 4T·u_i (h ≥ 1); T ≤ 16Σu + deficit (h = 0)". Compute the coefficient with perfect counting. Proceed only if it is ≤ 2075 with margin. This is exactly what the k = 12…32 residue run skipped.
  2. **Rational-cycle control.** The balanced rational 3x+1 cycle on the same ratio corresponds to a genuine cycle of 3x+k with k = 2^L − 3^K. It satisfies the cycle equation, the grid and every parity-word residue fact. I computed balanced cycles for L/K = 8/5, 65/41, 485/306 and 24727/15601. Their minimum equals (K/(3D))·mean(M/y) to within 0.5%, 0.015%, 2·10⁻⁶ and below 10⁻⁶. mean(M/y) tends to 1/(2 ln 2) = 0.72135 (0.72136 at 15601), and all heights are 0. On the P/Q branch its scaled minimum is therefore about **A·G = 31917** (in units of 2^60). Any inequality that would also exclude this object is wrong. The proposal must name the line where it uses that x_i are integers smaller than 44247·2^60.
  3. **Cost gate.** N13 already excludes all cycles below 1.41·10^12 steps if verification reaches 28955·2^60 ≈ 2^74.82, about 14 times the current frontier. Verification cost grows roughly linearly with the bound (heuristic). A new residue search is worth running only if it costs clearly less than extending verification by about 14 times.
- **Shape of an inequality that could pass all four gates:** a global low-height occupation bound #{i : h_i ≤ h} ≤ ε_h·K with Σ_h (ε_h − ε_(h−1))·2^(−h)·0.7213 ≲ 0.0469. It must be proved by charging every low-height start through windows that are shown to climb to height ≥ 4 and stay there. The number of cheap windows must be bounded by integers sharing a single M and a single closure word, not by distinct parity words. Simons–de Weger and Hercher do this only for cycles with few local minima (m-cycles, m ≤ 91), via Baker-type bounds. A cycle with K ≈ 1.4·10^11 odd elements can have far more runs, so no known prior method supplies this bound.

## 6. W08's core question

**Does the argument distinguish a minimum of 1 from a larger minimum? No.** W11 and N48 are negative results about a proof strategy. N13 is a bound on the size of a cycle's minimum. Combined with verification it excludes cycles whose minimum exceeds the frontier. The trivial cycle {1} is "allowed" only because 1 is below every cutoff, not because any step singles it out. The 3n−1 analogue of every step holds, and its cycles through 1, 5 and 17 pass. Every scale-free version of the needed inequality is refuted by those cycles and by {1}. So the only ingredient that separates 3n+1 from 3n−1 here is the computational fact that 3n+1 has no cycle with a small, nontrivial minimum. Nothing here addresses divergent orbits.

## 7. Reproduction snippets (independent code)

```python
# survivors of the raw strip, complete via the unimodular basis (q0,p0),(Q,P)
for m in range(-400,401):
  for n in range(-400,401):
    K=m*q0+n*Q; L=m*p0+n*P
    if 0<K<b+Q and 0 < L*ln2-K*ln3 < K/(3*c*2**60): keep((K,L))
# result: c=28955 -> 6 (all tP/tQ); c=2075 -> 76 (70 off-line, LQ-KP in 1..21); c=2048 -> 81
# witness: T-parity word = for each a_j=s_j-s_{j-1}: [1]+[0]*(a_j-1), then [1]; lift bit by bit mod 2^70,
# start = B + ((r-B) % 2**70) == 3517347690354921331707
```

## 8. Plain-language summary

1. One project argument (N13) says any loop in the Collatz process would have to start from a number below a certain size. That size is 14 times larger than the range already checked by computer.
2. W11 and N48 show that tightening N13's counting, even perfectly, can only bring this down by about 1%. Reaching the checked range would need a 14-fold improvement. I confirmed every number.
3. A real stretch of 44 steps that stays near the checked range shows that a "look at short stretches only" shortcut cannot work. Any fix must use the fact that a loop closes on itself.
4. The plan to test new ideas against the 3n−1 rule is sensible but too weak here: that rule's loops are tiny. New ideas should also be tested against "fractional loops", which pass every check except being whole numbers.
5. Nothing in these documents explains why 1 is the only endpoint. That still rests entirely on computer checks.
