# Referee report F: the additive-combinatorics route (W13, W14, W15, W16; N55, N56, N57, N58)

**Reviewer:** F (independent Claude referee), 14 December 2026.
**Objects:** W13 v1, W14 v1, W15 v1, W16 v2, map items N55–N58 v1, and the author's requests in notes 645, 647, 651 and 655. W08 (brief), W09 (gate) and reviewer D's report (`review-W11-N48.md`) were read for the gates. I wrote no map items, docs or notes.
**Primary source opened:** Green, *Roth's theorem in the primes*, arXiv math/0302311: Theorem 1.5 (p. 2), Theorem 2.1 and the definition of λ_{b,m,N} (p. 3), the proof of Theorem 1.5 (p. 15). For Petojević–Tamura (PT, arXiv:2611.39424v1) I relied on reviewer A's quotations in `review-W05-W07.md` (§11 Cor. 11.12/11.13, Remark 8.6, the U_h(c) bound) and did not reopen the preprint.
**Evidence:** the four doc scripts, extracted verbatim and run unchanged, plus independent scripts of my own (section 8). All of it is light compute (under 30 s each).

## 0. Verdict in one paragraph

I found **no invalid implication** in W13, W14, W15 or W16. Each proof is correct as a conditional deduction, and every finite number I was asked about reproduces exactly. The specific steps the author asked about (W13 steps 1, 3 and 6; W14's substitution, the fixed- versus growing-frequency split and uniformity over adaptive sets; W16's visit-label defect, Green's normalisation and the overlapping-pair factorisation) all hold. Green's inequality is cited exactly right.

The strongest objection is structural, not local. **W14 makes W13 an equivalence with no leverage.** Under PT's merging input, W14 applied to U = V = A∩[1,N] gives D(N)/a(N)² = 1 − p_{2N} + o(1). So W13's hypothesis "liminf D/a² = 0" is *equivalent* to its conclusion "limsup p = 1". It is not a stepping stone towards it. Likewise W14's "sufficient target" (two dense sets whose cross-sums almost all reach 1) and W16's "breakthrough" target (exclude one four-prime pattern) are each **equivalent to Collatz** under the named inputs. They are not weaker targets.

All four arguments **hold verbatim for the 3n−1 mirror**. PT state their coalescence results for 3x−1 basins explicitly, and 2T(x) − 3x = −1 generates the circle as well as +1 does. The mirror's conclusions are true there: every one of its three basins mixes under addition, and all 59,049 K5 colourings occur. **So none of W13–W16 distinguishes a minimum of 1 from a larger minimum.** Section 7 names exactly where the sign would have to enter.

## 1. Prior art, conditional deductions, unsupported steps

| Ingredient | Where used | Status |
|---|---|---|
| (H1) **PT fixed-shift (balanced) coalescence**: the share of n ≤ M with n, n+1 not merged by shortcut step h is f_h(1) + o(1), and f_h(1) → 0 as h → ∞ (PT main bound, Cor. 11.12); basin labels and finite-defect invariant sets agree for almost every adjacent pair, *including 3x−1 basins* (Cor. 11.13, Remark 8.6) | W13 "smaller test" and "missing estimate"; all of W14; W15 §1 by reference; W16 step 1 | **Unrefereed 2026 preprint.** Balanced merging by step h is a property of n mod 2^{h+1} (the affine maps must have equal multipliers), so the 2-adic statement gives natural density exactly. W16 needs the *tight* form (by a fixed h); W14 needs only label agreement. |
| (H2) **Mazur's predecessor theorem** (ProofAtlas; Lean build reported; unrefereed): c(a)X starts below X reach a for 3 ∤ a; supporting theorem: a counterexample forces failures of positive lower density | W13 last step; W14 "Consequence"; W16 step 3 (positivity of every d_a) | **Unrefereed, Lean-reported.** Applies to 3n+1 only. A 3n−1 analogue is not stated, but the mirror does not need one because its basins have density ≈ 1/3. |
| (H3) **Positive lower density of A** (N37: Lau / Banthia 2026, Lean-checked, unrefereed, constant 1/D with D ≥ 2^862,127,422; or H2 with a = 1) | W13 claim; W16 target 1 | Unrefereed. W13 uses c only qualitatively (k ≈ log₂(1/c), diameter ≤ 6/c), so the absurd constant is harmless for the logic and fatal for any quantitative use. |
| **Green 2005, Thm 2.1 (Bourgain) with m = 1, b = 0, as in the proof of Thm 1.5, p. 15**: ∫|Σ_{p≤N} a_p e(pθ)|^q dθ ≪_q N^{q−1}(log N)^{−q} for q > 2, |a_p| ≤ 1 | W16 step 2 | **Refereed theorem (Annals 2005), checked against the PDF.** At q = 3 this is exactly W16's ‖·‖₃ ≪ N^{2/3}/log N on normalised Lebesgue measure. |
| PNT; Bařina's verification (plus-rule zero misses in W13) | W16; W13 counts | Standard / refereed. |
| RH, PT Thm 12.53, Leen | — | **Not used** by W13–W16. W13's "What RH gave us" is background only. W16 correctly says it needs no RH. |
| OpenAI family 007 (rescaling), family 384 (Vandermonde) | W14, W15 | **Techniques only, not premises.** Correctly labelled. |
| W13 steps 4–6 (symmetric-difference metric, almost-periods, bounded Cayley diameter for dense generating sets) | W13 | **Prior art** in standard additive combinatorics (Bogolyubov/Ruzsa-type almost-period arguments). Correctly framed: "no claim of novelty". |
| W14 (dilation invariance ⇒ Fourier uniformity ⇒ bilinear sums) and W16 (graph counting lemma, Chung–Graham–Wilson 1989; transference via restriction) | W14, W16 | **Standard methods**, correctly applied. The project-specific content is the input b(2n) = b(n), b(3n±1) = b(n). |
| W15 determinant: ∏ j! divides the Vandermonde product; 2-adic/3-adic exponent matching | W15 | **Prior art** (classical superfactorial divisibility; Terras/Lagarias parity-vector structure). |
| W15 §3: "progressions of every finite length by the reported theorem" (family 159) | W15 | **Correct with fix.** Green–Tao (Annals 2008) already gives this for any subset of the primes with positive relative upper density. No unrefereed reciprocal-sum theorem is needed. Similarly "two elements a square apart" is Furstenberg–Sárközy (1977–78). Cite the refereed results. |
| **Unsupported steps** | — | None found among the proof steps. The only unsupported items are the *targets* labelled open by the author (the missing sum estimate; a four-prime exclusion). |

## 2. W13 / N55: the reduction from rare bad sums to density one

| # | Claim (section) | Verdict | Strongest objection, correction or decisive test |
|---|---|---|---|
| 1 | Step 1: liminf D/a² = 0 gives N ≥ 2^{4j} with D(N)/N² ≤ 2^{−6j}; the density-increment walk ends after fewer than j moves at x ∈ [N/2^{2j+2}, N/2] with p(z) ≤ p(x)+1/j on [x/2, 2x] | **correct** (requested check) | liminf = 0 gives arbitrarily large N with D/a² arbitrarily small, and a ≤ N turns this into D/N². p starts ≥ c and rises by more than 1/j per move, so there are at most ⌊(1−c)j⌋ < j moves, each changing x by a factor in [1/2, 2]. From x₀ = ⌊N/2^{j+1}⌋ this keeps x within the stated window, and x is large enough for p ≥ c. Then D/x² ≤ 2^{−6j}·2^{4j+4} = 2^{4−2j}. *Cosmetic:* say "at most (1−c)j moves". |
| 2 | Step 2: (z, x] holds ≥ (ch − 1/j)x good shifts; some good m has o(x) good u ≤ N with u+m ∉ A; a(2m) ≤ 2a(m) + o(m) | **correct** | z ≥ x/2 for h ≤ 1/2, so the bound p(z) ≤ p(x)+1/j applies: a(x)−a(z) ≥ p(x)(x−z) − z/j ≥ (ch−1/j)x, which is positive once j > 1/c². Pigeonhole over those m bounds the count by D(N)/((ch−1/j)x) ≤ 2^{4−2j}x√j/c = o(x). p(m) ≥ p(x) − h, and 2m ∈ [x/2, 2x] gives p(2m) ≤ p(x)+1/j. |
| 3 | Step 3: passage to Z/mZ costs o(m²) pairs | **correct** (requested check) | Pairs with s+t ≤ m that miss S miss A: at most D(N) = o(m²). Pairs with s+t = m+u (1 ≤ u ≤ m) miss S modulo m only if s+t ∉ A (in D(N)) or u ∈ B∖S. |B∖S| = |B| − |S| + |S∖B| = o(m), with ≤ m representations each. s+t = m maps to residue m ∈ S, which is not a miss. Nothing is lost. |
| 4 | Step 4: d is symmetric and subadditive; Σ_{t∈S} d(t) = 2·(modular misses)/m = o(m); R ⊆ S with |S∖R| = o(m), max_R d = o(1) | **correct** | |(S+t)ΔS| = 2|(S+t)∖S|; Markov at √(mean). |
| 5 | Step 5: ≥ cm/(4k) odd good x ≤ m/2; some x and T(x) both in R; 2T(x) − 3x = 1 generates Z/m | **correct** | Odd parts of good numbers are good (the orbit of 2^e·o passes through o). At most k preimages per odd part. T is injective on odd inputs, so at most 2|S∖R| = o(m) candidates are lost. |
| 6 | Step 6: Cayley graph on Z/m with generators ±R has diameter ≤ 6/c + 3, independent of m; then max_t d(t) = o(1) and (1/m)Σ_t d(t) = 2p(1−p) forces p(m) → 1 | **correct** (requested check) | Closed neighbourhoods have size ≥ |R| ≥ cm/2. On a shortest path, those of v₀, v₃, v₆, … are disjoint, so (⌊D/3⌋+1)·cm/2 ≤ m and D ≤ 6/c. Σ_t |(S+t)∖S| = |S|(m−|S|) gives the average exactly. *Note:* the bound is uniform in m but astronomically large under H3's constant. That is harmless here because the argument is qualitative. |
| 7 | Final step: limsup a(N)/N = 1 plus H2 ⇒ Collatz | **correct, conditional on H2** | Uses Mazur's *supporting* theorem (a counterexample ⇒ failures of positive lower density), as reviewers A–C noted for W03–W05. Say "supporting theorem". |
| 8 | "A different equivalent target for the density route" (intro), N55 "would settle Collatz" | **gap (labelling)** | **Under H1 the hypothesis is equivalent to the conclusion.** W14 with U = V = A∩[1,N] gives D(N) = (1 − p_{2N})a(N)² + o(N²), so liminf D/a² = 0 ⇔ limsup_{N} p_{2N} = 1. *Decisive check on the mirror:* at N = 65,536 for 3n−1, D/a² = 0.668843 against 1 − p_{2N} = 0.668968 (from the W13 and W14 scripts). The additive reduction therefore transfers no difficulty. It is a theorem that holds without H1, but no route to its hypothesis avoids proving p → 1 directly. N55 should say "equivalent, given merging" rather than offer it as a sufficient condition. |
| 9 | "Smaller test": D(N) = 4M(N) + o(N²); T(u+2w) = T(u) + 3w for u odd; the 3n−1 example u = 1, w = 2 → 7 visits 5 | **correct, conditional on H1** | Translation in one coordinate changes a miss indicator only at o(N) adjacent label changes through 2N, each touching ≤ N pairs. The identity holds for both signs. 7 → 10 → 5 under 3n−1. |
| 10 | "Missing estimate": under W12's uniform coalescence, for log H = o(log N) only o(N) starts u ≤ N have different destinations from u+v, uniformly in v ≤ H | **correct, conditional on PT's main (uniform-in-c) bound** | With h = (log₂N)/4, reviewer A's form C√((1+ln(2+H))/(h+1)) tends to 0 exactly when ln H = o(log N), and 2^{h+1} ≪ N keeps residue fractions equal to densities. Fixed-c results (Duran, Gao) would not suffice. I did not re-derive PT's bound. |

**First invalid implication in W13:** none.

## 3. W14 / N56: uniform Fourier decay from adjacent merging (the author's priority)

| # | Claim (section) | Verdict | Strongest objection, correction or decisive test |
|---|---|---|---|
| 1 | Step 1: ∫₀^L |B(Mrt) − B(Mt)| dt = o(1) for r = 2, 3, and hence for every r ∈ G = 2^ℤ3^ℤ | **correct, conditional on H1** | r = 2: ⌈2Mt⌉ ∈ {2n−1, 2n} with n = ⌈Mt⌉; b(2n) = b(n) exactly, and b(2n−1) = b(2n) off the adjacent-change set. **This is where H1 enters**: without it the odd half of [1, 2M] is unconstrained. r = 3: ⌈3Mt⌉ ∈ {3n−2, 3n−1, 3n}, compared with 3n+1 (n odd, b(3n+1) = b(n)) or via n+1, within ≤ 6 adjacent steps. Inverses and products follow by the change of variables s = rt, because L is arbitrary. For basin labels b(n) = b(T(n)) holds with *no* defect. |
| 2 | Step 2 (fixed frequencies): ∫₀^r f_M = o(1) for each r ∈ G ∩ (0,1]; 1-Lipschitz primitives ⇒ sup |Φ_M| → 0 ⇒ F_M → 0 uniformly on |ξ| ≤ Ξ | **correct** (requested check) | ∫₀¹ f_M = 0 exactly because B(Mt) averages b over 1..M. The r-dilate of f_M is L¹-close to f_M, so ∫₀^r f_M = r∫₀¹ f_M(rt)dt = r·0 + o(1). A δ-mesh of G-points in [0,1] plus Lipschitz control gives sup|Φ_M| ≤ δ + o(1). Integration by parts with Φ(0) = Φ(1) = 0 gives |F_M(ξ)| ≤ 2π|ξ|·sup|Φ_M|. *Content made explicit:* the basin density is the same on every macroscopic sub-interval [1, xM]. |
| 3 | Step 3 (growing frequencies): the substitution r_iF_M(r_iξ) = ∫₀^{r_i} f_M(s)e(ξs)ds + o(1); K > 4/ε² almost-orthogonal exponentials give a contradiction | **correct** (requested check) | Substituting s = r_i t gives ∫₀^{r_i} f_M(s/r_i)e(ξs)ds exactly. Replacing f_M(s/r_i) by f_M(s) costs the step-1 L¹ error for the ratio 1/r_i ∈ G (the centring p_M cancels in the difference), uniformly in ξ. The tail [r_i, 1] costs ≤ ε/4. So |F_M(r_iξ_M)| ≥ 3ε/4 − o(1). Gram entries are ∫₀¹ e((r_i−r_j)ξ_M t)dt = O(1/|ξ_M|), and the frame bound gives Σ|F_M(r_iξ_M)|² ≤ (1+o(1))‖f_M‖² ≤ 1 + o(1) < Kε²/4. The r_i depend only on ε and are fixed before M → ∞, so only finitely many o(1) errors accumulate. |
| 4 | The split covers all ξ | **correct** | A bad subsequence (M_k, ξ_k) has a sub-subsequence with ξ_k bounded (contradicting step 2) or |ξ_k| → ∞ (contradicting step 3). F_M is defined for all real ξ, so values of r_iξ beyond M/2 cause no aliasing problem. |
| 5 | Step 4: |Σ_{n≤M}(b(n) − p_M)e(nθ)| ≤ (π/2)M·sup|F_M| = o(M) | **correct** | F_M(Mθ) = M^{−1}·(that sum)·(1 − e(−θ))/(2πiθ); |sinc| ≥ 2/π for |θ| ≤ 1/2. |
| 6 | Bilinear estimate Σ_{U×V} b(u+v) = p_{2N}|U||V| + o(N²), **uniform over all U, V ⊆ [1, N]** | **correct, conditional on H1** (requested check on adaptive sets) | The bound is ≤ ‖Ĉ‖_∞‖Û‖₂‖V̂‖₂ ≤ o(N)·√(|U||V|), a deterministic inequality, so U, V may depend on N, on b and on each other, and bounded complex weights are allowed too. Only a weight depending jointly on (u, v) is excluded, as stated. *Finite test of the uniform claim:* a greedy alternating search for the worst U, V (a cut-norm lower bound) on the 3n−1 basin of 1 gives max|Σ_{U×V}(b(u+v) − p_{2N})|/N² = 0.0074 (N = 2^10) → 0.0039 (2^14) → 0.0028 (2^17). Basin 17 behaves the same. This is consistent with o(N²) and decays slowly. |
| 7 | "Consequence": constructing two dense sets with almost all cross-sums reaching 1 would prove Collatz under H2 | **correct, but a gap as a strategy** | By claim 6 itself, any such U, V forces p_{2N} → 1 along those N, and conversely. The target is **equivalent** to the density statement, not a weaker certificate. Any "explicit arithmetic certificate" for a dense product set already certifies density one at scale 2N. W15 §1 and W09 call it "the strongest practical target". Demote it, or restate it as an equivalence. |
| 8 | Proof assumes no existence of a limiting share | **correct** | Centring at p_{2N} handles it. |

**First invalid implication in W14:** none. **Caveat on effectiveness:** every o(1) is ineffective and is controlled by f_h(1). By my sampling, f_h(1) is still 0.46 at h = 128, and the 3n−1 adjacent-label disagreement is still 37% at M = 2^21 (section 8). The theorem therefore has no quantitative content at any computable scale.

## 4. W15 / N57: survey and the cycle determinant (not a priority, checked briefly)

| # | Claim | Verdict | Objection / correction |
|---|---|---|---|
| 1 | 2^{A_ij}3^{B_ij} divides x_i − x_j | **correct** | Forward: 2^a(x_{i+1} − x_{j+1}) = 3(x_i − x_j), and at the first mismatch 2^a·(odd − 2^{b−a}·odd) has valuation exactly min(a, b). Backward: equal exponents give 3 | 2^a(x_i − x_j). The constant cancels for any odd c, as stated. |
| 2 | lcm(F, 2^{ΣA}3^{ΣB}) ≤ V ≤ H^{C(r,2)} | **correct** | Classical superfactorial divisibility. The least-period argument for cyclic words is right: equal words forever would multiply the difference by 2^L/3^K ≠ 1. |
| 3 | 2.96 vs 6.21 bits (3n−1, 17-cycle); 9.20 vs 71.54 (W11 path) | **computation: correct** | Reproduced exactly. *Unreported row of the same script:* the 3n−1 cycle {5, 7} gives **1.0 bit against an allowance of 1.0, i.e. equality**. A strengthening that adds even one 2-adic bit at that pair would wrongly exclude a real cycle. Add this to the gate. |
| 4 | Sign-blind; "do not start a larger enumeration" | **correct** | Agreed. |
| 5 | §3 screening notes (145, 148, 164, 383) | **correct** (159 and 182 need fixes; see section 1) | — |

## 5. W16 / N58: every finite pattern on sums of primes

| # | Claim (section) | Verdict | Strongest objection, correction or decisive test |
|---|---|---|---|
| 1 | Step 1: the visit label b_a has o(M) adjacent changes; b_a(2n) = b_a(n), b_a(3n+1) = b_a(n) off a finite set; W14 applies, ‖F_a‖_∞ = o(N) | **correct, conditional on the tight form of H1** (requested check) | Defects: b_a(n) = [n = a] ∨ b_a(next ordinary value), so b_a(2n) ≠ b_a(n) only if 2n = a, and b_a(3n+1) ≠ b_a(n) only if n = a. That costs O_a(1/M) in step 1's L¹ integrals. Before a balanced merge at step ≤ h, shortcut values stay ≥ n/2^h > a and skipped values 3x+1 exceed x, so no visit to a can differ. Merges at unequal times are impossible except at finitely many n per residue class. Limits in order: M → ∞, then h → ∞. *Objection:* this needs f_h(1) → 0 (PT's main bound), not merely label agreement (Cor. 11.13). W16 states the tight form. It should cite the main bound and note that Cor. 11.13's "finite-defect invariant sets" already covers b_a. |
| 2 | Step 2: Green's L³ bound ‖Σ_{p≤N} w_p e(pθ)‖₃ ≪ N^{2/3}/log N; ‖F_a‖₃³ ≤ ‖F_a‖_∞‖F_a‖₂² = o(N²); Hölder (3,3,3) gives o(N^{2/3})·N^{4/3}/log²N = o(π(N)²) | **correct** (requested check: normalisation verified against the source) | Green p. 15 applies Thm 2.1 with λ_{0,1,N}(n) = log n/N on primes and f = a_n/log n, getting ∫|Σ a_n e(nθ)|^p ≪_p N^{p−1}(log N)^{−p} for p > 2, with Fourier transforms over T in normalised measure. That is exactly W16's form. Parseval alone would lose one log: o(N)·π(N) = o(N²/log N). So restriction is genuinely needed. Weights are uniform and may depend on N, on the target and on the other primes. |
| 3 | Step 3: replacing one edge factor at a time gives ∏ d_{a_ij}(2N) + o(1); coincidences cost O_k(1/m) | **correct** (requested check: overlapping pairs) | With all primes but p_i, p_j fixed, every other unreplaced factor involves at most one of i, j, because a simple graph has one edge per pair. The product splits into U(p_i)V(p_j) with |U|, |V| ≤ 1, and step 2 applies uniformly. This is the Chung–Graham–Wilson counting lemma. No independence is assumed. |
| 4 | Positivity via H2 (targets coprime to 3); a failure plus target 1 realises every binary pattern | **correct, conditional on H2 (and H3 or H2 at a = 1)** | Halving to odd o, then one odd step gives 3o+1 ≡ 1 (mod 3), still failing. A sum visiting a failing a cannot have reached 1 first, since 1 → 4 → 2 → 1 avoids a. |
| 5 | "Breakthrough": excluding one four-prime pattern (one failing sum, five successes) for large primes would give Collatz | **correct; gap (labelling)** | It is **equivalent** to Collatz under H1, H2, Green and PNT (Collatz trivially excludes it). Say "equivalent". The minus control realises the analogous pattern (see row 7). |
| 6 | Common residue class mod 2^{h+1}: the main term keeps relative size ≥ 2^{−hk}; the three equal opposite totals persist for h shortcut steps | **correct** | The class indicator is a single-vertex weight. p_i ≡ c (mod 2^{h+1}) makes the half-sums ≡ c (mod 2^{h+1}), so they share h parities and one affine map preserves sums of pairs. The conclusion (a fixed-depth parity obstruction cannot work) is right. |
| 7 | 3n−1 control: all 59,049 K5 colourings, largest prime 132,329; example 3, 30,011, 60,083, 90,511, 122,029 | **computation: correct** | Reproduced exactly (0.5 s). Independently: all five are prime; 3 + 30,011 = 30,014 → 1; the other nine sums → 17-cycle. |
| 8 | "No RH needed"; "no bound uniform in k or targets" | **correct** | — |

**First invalid implication in W16:** none.

## 6. Finite computations (separate from the proof audits)

| Item | Verdict | Detail |
|---|---|---|
| W13 counts: 3n−1 misses 314,255,058 / 469,848,976 = 66.8843% at N = 65,536; 3n+1 zero misses in 4,294,967,296; all rows 2^8–2^16 | **correct** | Script run unchanged (1.5 s). Plus-rule zeros are implied by verification below 2^71. They are no evidence for the limit, as stated. |
| W14: 33.116% vs 33.103%; largest gaps 3.229, 1.710, 0.456, 0.246, 0.097 points | **correct** | Reproduced (2 s): 0.331157 vs 0.331032; worst gap 0.000969 at 65,536, for (5,5,1). *Objection:* the control does **not test W14's mechanism**. At this range 40% of adjacent 3n−1 starts still have different labels, so the agreement comes from b looking random, not from merging. A random set of density 1/3 would pass the same test. |
| W15 determinant rows | **correct** | Reproduced; see section 4 for the {5, 7} equality. |
| W16 K5 search | **correct** | Reproduced. |

## 7. The mirror gate and W08's core question

**Does each argument hold for 3n−1? Yes, all four.**

- **W13:** the lemma uses only (i) positive lower density, (ii) closure of A under odd parts and under odd x ↦ T(x), and (iii) 2T(x) − 3x = ±1 generating Z/m. All three hold for each 3n−1 basin (1, 5, 17). There the *hypothesis* fails (66.9% misses), so the lemma rules nothing out.
- **W14:** PT state Cor. 11.13 for 3x−1 basins, and f_h(1) is identical for the two signs (x ↦ −x−1 conjugates the pair). My sampling agrees: 0.683/0.616/0.565/0.514/0.461 (plus) against 0.688/0.613/0.566/0.514/0.454 (minus) at h = 8/16/32/64/128. W14's conclusion holds for each of the three basins.
- **W15:** the constant cancels. The 3n−1 cycles satisfy the inequality, and {5, 7} meets it with equality.
- **W16:** steps 1–3 hold for 3n−1 with basin labels, and need no Mazur analogue since each basin has density ≈ 1/3. Its conclusion is *true* there: every colouring occurs.

**So no argument in W13–W16 separates a minimum of 1 from a larger minimum.** Exactly where the sign would have to enter:

1. **W13:** only in proving the hypothesis liminf D/a² = 0. Under H1 that hypothesis *is* limsup p_{2N} = 1, so the sign must enter in the density problem itself, unchanged.
2. **W14:** nowhere, by construction. It is a theorem about every basin of both signs. The sign can only influence the *value* of p_{2N}, which W14 leaves untouched. Any statement over **product sets** U×V (or bounded single-variable weights) is decided by p_{2N} alone. The same holds, through W16's counting lemma, for every **fixed finite graph pattern** of pair sums. These are all "complexity-one" statements controlled by one Fourier coefficient.
3. **W16:** in an exclusion lemma for one pattern. That lemma must use something false for 3n−1 with "failure" read as "reaches 5 or 17". By W16's own residue caveat it must also act beyond every fixed parity horizon. Reviewer D's warning applies: the 3n−1 failures are *small* (5, 17), whereas a 3n+1 failure never drops below 2^71. A lemma that uses that size cannot be tested by this mirror. Add a large-cycle control (for example a 3x+k with k = 2^L − 3^K and a long cycle, as reviewer D proposed) before trusting any size-dependent step.
4. **Where something sign- or arithmetic-sensitive could still hide:** (a) statements with *joint* dependence on (u, v) or of higher complexity (three-term patterns such as b(n), b(n+d), b(n+2d) are controlled by U³, not by W14's U² input); (b) horizons growing with N; (c) the cycle equation with the verified cutoff (W09's priority 1). The "±1" in step 5 of W13 is the only arithmetic used anywhere in W13–W16, and it is symmetric in sign. With 3x+5, 2T − 3x = 5 generates only 5ℤ/m, and the multiples of 5 indeed form an invariant class that never reaches 1. So the step is arithmetic-sensitive but not sign-sensitive.

## 8. Independent checks (my code, scratchpad only)

- **3n−1 basins to 2^21** (shortcut map, labels by first smaller value). Adjacent-label disagreement: 0.454 (2^10), 0.419 (2^14), 0.399 (2^17), 0.377 (2^20), 0.371 (2^21). Densities at 2^21: 0.328 / 0.324 / 0.348.
- **Fourier sup** of the centred basin indicator, using a 16× oversampled FFT, max_θ |Σ(b−p)e(nθ)|/M. Basin 1: 0.033 (2^12), 0.021 (2^14), 0.014 (2^16), 0.011 (2^18), 0.009 (2^20). Basins 5 and 17 behave the same. The peak sits persistently near θM ≈ 20.5 and decays slowly. This is consistent with W14 step 2 (fixed frequencies decay) but shows no usable rate.
- **Worst-case product sets** (greedy alternating cut-norm search, three starts, both signs). For [1,N]²: 0.0074 → 0.0028 of N² for N = 2^10 → 2^17. Restricted to primes: 0.026 → 0.0034 of π(N)² for N = 2^10 → 2^17.
- **Balanced non-merging f_h(1)**, from 20,000 random 400-bit n per sign (rows in section 7).

```python
# label agreement and worst product set (numpy); row[n] = 3n-1 cycle label of n
dis = np.count_nonzero(row[1:M][:-1] != row[2:M+1]) / M
# g(u) = sum_{v in V} c(u+v) by FFT; alternate U = {g > 0}, V = {g' > 0} for 12 rounds
# f_h(1): x, y = n, n+1; for i < h: x, y = T(x), T(y); merged iff x == y at some i
```

## 9. Corrections for the author

1. **W13 / N55:** state that under merging (H1) the hypothesis is *equivalent* to the conclusion (D/a² = 1 − p_{2N} + o(1)). Keep the lemma as an unconditional reformulation, not as progress. Say "Mazur's supporting theorem" in the last step. Write "at most (1−c)j moves" in step 1.
2. **W14 / N56:** relabel the "sufficient target" as an equivalence. Add that the 3n−1 control does not exercise the merging mechanism (about 40% adjacent disagreement at that range). Note that all o(1)s are governed by f_h(1), which is 0.46 at h = 128.
3. **W15 / N57:** cite Green–Tao for progressions and Furstenberg–Sárközy for square differences. Add the {5, 7} equality row to the gate.
4. **W16 / N58:** cite PT's main uniform bound for the *tight* merging used in step 1, and Cor. 11.13 for finite-defect sets. Call the four-prime target "equivalent to Collatz under these inputs". Add a large-cycle control for any size-dependent exclusion.
5. **W09 plan:** the additive route can be closed with a short no-go note. Under H1, every product-set or fixed-graph-pattern statement about sums is decided by p_{2N} alone, for both signs. Any future additive attempt must use joint or higher-complexity structure, or growing horizons.

## 10. Plain-language summary

1. The author asked whether adding two numbers that reach 1 tells us anything new. The four documents prove, under three unchecked 2026 results, that it does not.
2. I checked every step the author flagged, including the citation of a published prime-number theorem, and re-ran all the counts. I found no mistake.
3. But the main theorem shows that a sum of two good numbers is good exactly as often as an ordinary number is, so this route just restates the original question.
4. Every argument works equally for the "twin" 3n−1 rule, whose numbers end in three different places. So none of them can explain why 3n+1 should end only at 1.
5. The one concrete open test (can exactly one of six sums of four primes fail?) is itself just as hard as the full Collatz problem.


## W16 v3 addendum (14 December 2026)

**What changed.** W16 v3 (updated 2026-12-13T18:28:17Z) has the same Markdown text, sections and order as the v2 I refereed. Five blocks carry a new block version: the conditionality paragraph, step 1's first paragraph, step 2's first paragraph, the coincidence paragraph in step 3, and the Mazur paragraph. Their visible text and links are word-for-word the v2 text quoted in sections 1 and 5 above, so the edits are presumably formatting or metadata. The limitation the coordinator describes ("all six sums can be required to follow the same parity decisions for any fixed number of steps after halving") is the section "A constraint on the four-prime experiment". Its blocks are unchanged since v1, and I audited it as W16 row 6 above.

**Is the limitation correct? Yes.**
- **Why it holds.** If all p_i ≡ c (mod 2^{h+1}), then every pair sum is ≡ 2c (mod 2^{h+2}), so all six sums share the halving step. The half-sums are ≡ c (mod 2^{h+1}), which fixes their first h+1 shortcut parities; the claim needs only h. One affine map x ↦ αx + β therefore acts on all six at each of those steps, and f(x) + f(y) = α(x+y) + 2β preserves s₁₂+s₃₄ = s₁₃+s₂₄ = s₁₄+s₂₃.
- **Why the positive share survives.** The class indicator is a weight on a single vertex, so the counting lemma gives at least (2^{−h})^k·∏d + o(1), which is positive for fixed h.
- **Sanity check (mine).** I took four primes in one random odd class mod 2^{h+1}, for h = 6, 10 and 14 and both signs. All six half-sums shared every parity for h steps, and the three equal totals held at every step.

**Does it change any verdict?** No.
- Every W16 row stands, and the first invalid implication is still "none".
- The mirror gate is unchanged. The constraint is purely 2-adic, so it holds verbatim for 3n−1. It does not bear on the sign: it rules out one kind of exclusion argument for both rules alike.
- It sharpens section 7, item 3. An exclusion lemma must use information beyond any fixed parity horizon, such as a horizon that grows with N, a step that depends on size, or the cycle equation.

**Anything new unproved?** Nothing new is asserted. The only open item is the one W16 already flags: an estimate whose horizon grows with the input size. Its last sentence correctly leaves that unanalysed. For fixed h the argument loses a factor of 2^{−hk}, so it says nothing once h grows like log N.
