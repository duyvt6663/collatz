# Referee report A: W05 (RH and abc) and W07 (prime transfer of endpoint and clocks), plus the W03 and W04 revisions

Reviewer A (Claude, independent), 13 December 2026. Brief: W08 v1. Documents read in full: W08 v1, W05 v1, W07 v1, W03 v5, W04 v7, E07 (map item), and the earlier reports \`review-W03.md\`, \`review-W04.md\`, \`lemma53-second-read.md\`. I read nothing from reviewer B and did not compare verdicts.

**Primary sources opened (13 Dec 2026).** Petojević–Tamura (PT), arXiv:2611.39424v1: abstract, §8 Remark 8.6, §11 Cor. 11.13, §12.1, Prop. 12.26/12.30, Cor. 12.27, §12.12 (Thm 12.42, Cor. 12.43–12.46), §12.14 (Conj. 12.52, Thm 12.53, Remark 12.54), references [23], [24], [31]. Leen, *Brownian motion in Collatz orbits*, Zenodo 23252395 (v1 PDF: §1, Thm 1, Thm 2, Cor. 1.3, Remark 7.6) and the v2 record 23269488. Clay news item of 4 Dec 2026. lean-lang.org news list. Sutherland's abc verification page (klein.mit.edu/~drew/abc, updated 12 Dec 2026). openai/math \`lean/docs/383.md\`. ProofAtlas page for Mazur's predecessor theorem. Tao arXiv:1909.03562 (latest), Lemma 5.3 on pp. 27–28.

**Independent computations** (my own C code, not the project's \`prime_transfer.cc\`): the E07 distances for 3n+1 and for the 3n−1 control through 2^24; the exact balanced non-coalescence fractions f_h(c) for h ≤ 24.

Verdict labels: **correct**, **correct with fix**, **gap**, **false**, **unchecked**. "Conditional" names the hypotheses.

---

## 0. Bottom line

1. **I found no invalid implication in W05 or W07.** W07's proof of both limits holds, given RH (through Selberg's mean-square estimate), PT's uniform balanced-coalescence bound (an unrefereed preprint, 29 Nov 2026) and tightness of the minimum in natural density (Leen Cor. 3.8, unrefereed, or PT Cor. 12.27, which uses Tao's theorem). The three questions in W08 come out as follows:
   - **Moving tests: yes, the residue bound controls them.** The error bound never depends on the test set.
   - **Order of limits: valid.** The distance being bounded does not depend on η, and the η-limit can be removed altogether (§2.3).
   - **Early visits: they do no damage.** Any early visit forces M > X^{1/4}, which is the negligible event M(z) > B.
2. **W07's finite numbers are correct.** I reproduced every one of them exactly with independent code. They say nothing about the limit. The rising endpoint distance is an artifact that can be predicted in advance (§3), not a finding about primes.
3. **W05 matches its primary sources.** Some citations need repair: cite Leen v2, list the dependencies of PT and Leen, and state that the RH consequence is an *equivalent reformulation* of Collatz, not a reduction.
4. **The W08 core question gets a negative answer.** None of W03, W04, W05 or W07 separates a minimum of 1 from a larger minimum. W07's argument carries over word for word to 3n−1. There the prime and integer shares of the three basins (1, 5, 17) agree to about 0.001 at 2^24.
5. **W03 and W04 revisions.** Most of the earlier report items are fixed. Two labelling gaps remain: W03's "smaller question … one minimum at a time" and W04's "precise remaining question" are each equivalent to Collatz, given Mazur, and the text should say so. Neither document mentions the Lemma 5.3 slip in Tao, which W04 depends on through Prop. 1.11. The slip has a fix.

---

## 1. W05: "What RH and abc can tell us about Collatz"

### 1.1 Source checks

| Claim in W05 | Primary source says | Verdict |
|---|---|---|
| Clay's 4 Dec update describes Alpöge's announcement of a formally verified RH proof and the remaining work toward human understanding | Clay, 4 Dec 2026: "The announcement by Levent Alpöge on 20 November 2026 that a proof of the Riemann Hypothesis had been found and formally verified … The journey … to the required state of rigorous human understanding will undoubtedly be arduous." | correct |
| Lean's site reports the verification | lean-lang.org news, Nov 2026: "Levent Alpöge releases a Lean-verified proof of the Riemann Hypothesis" | correct |
| Sutherland: classical and effective integer abc statements pass; the four-term challenge had a comparison issue; checking statements differs from matching them to the papers | Sutherland's page: ClassicalABC and EffectiveABC "every check passes"; MinimalFourTermException fails \`lake comparator\` ("Const does not match", an auxiliary instance proof term); "whether they say what the papers claim is a separate question" | correct |
| Scope of the formalization (383.md) | "For every real ε>0, Lean gives an explicit bound c ≤ K_ε rad(abc)^{1+ε} for coprime positive integers with a+b=c", with K_ε computable for rational ε | correct. W05 could add that K_ε is *computable*, which matters for any quantitative cycle bound |
| PT Theorem 12.53: under RH, the prime and integer proportions of a mark invariant above a threshold differ by o(1), uniformly when the threshold is bounded | Thm 12.53: "Assume RH. For every fixed K_0 ≥ 0, sup over E with K(E) ≤ K_0 of abs(π_E(x)/π(x) − F_E(x)/x) → 0", where K(E) = max(E △ T^{-1}E) | correct |
| "This preprint uses a short-interval prime estimate under RH and the fact that neighboring trajectories often merge" | Proof of 12.53: Selberg's mean square [34] + Cauchy–Schwarz, with the coalescence inequality (12.19) | correct |
| Mazur: a counterexample forces positive lower density of failures | ProofAtlas supporting theorem: "A positive counterexample implies positive lower natural density of nonconvergence." Lean build passed, accepted formalization | correct (W05 should say "supporting theorem", since the main theorem needs 3 ∤ a) |
| Leen: the scaled timing process tends to Brownian motion independently of the minimum, in ordinary time as well as shortcut time | Leen Thm 1 (shortcut, μ = 2/d); Remark 7.6: "The ordinary map satisfies the same theorem with μ and σ² replaced by 3/d and 2(log 6)²/d³"; "jointly with and independently of m(n)" | correct, with a version issue: see 1.3 |
| Each fixed minimum has a natural density, and the densities sum to 1 | Leen §1: "Each set {n : m(n)=r} has a natural density p_r, and Σ_r p_r = 1 (Corollary 3.8)"; Thm 2: every set invariant above a point has a natural density | correct (conditional on Leen) |

### 1.2 Deductions

| # | Claim (W05 section) | Verdict | Strongest objection, and the fix |
|---|---|---|---|
| W05-1 | "Why RH is useful": {M = m} is unchanged when the current input exceeds m | correct | M(n) = min(n, M(Tn)), so E △ T^{-1}E ⊆ [1, m] and K ≤ m. The failure set is exactly invariant (K = 0). |
| W05-2 | "Consequence for Collatz": with Mazur, a counterexample gives a positive lower proportion of failing primes. A subsequence of prime success fractions tending to 1 would settle Collatz | correct, conditional on **RH**, **PT Thm 12.53** (unrefereed) and **Mazur** (Lean-checked) | Without RH, PT Thm 12.42 gives only an *upper* bound on prime density, so the direction used here really needs RH. Strongest objection: this is an **equivalent reformulation**, not a reduction. Under these inputs, "the prime failure share tends to 0 along a subsequence" ⇔ Collatz. W05's "change of population" sentence is right, but it should say "equivalent" in so many words, as W03 now does for the fixed cutoff. |
| W05-3 | Cycle equation m(2^L − 3^K) = S with S = Σ 3^{K−i} 2^{s_i} | correct | Checked against 2^L T^L(m) = 3^K m + Σ 3^{K−i} 2^{s_i} (trivial cycle: m = 1, L = 2, K = 1, s_1 = 0 gives 4 = 3 + 1). |
| W05-4 | 3^K, D, 2^L are pairwise coprime; the effective abc statement gives 2^L ≤ C_ε (6 rad D)^{1+ε}; every prime of D divides S | correct | rad(3^K · D · 2^L) = 6 rad(D) because D is odd and prime to 3; D divides S because mD = S. |
| W05-5 | abc alone gives no contradiction; it would need an upper bound on rad(D) for every admissible parity word | correct | It passes the 3n−1 control. For 3n−1 the equation is m(3^K − 2^L) = S, and the real cycles satisfy the abc inequality: the 5-cycle (K=2, L=3, D=1) and the 17-cycle (K=7, L=11, D=139, which is prime, with S = 17·139 = 2363). Any abc-based exclusion must use an arithmetic difference that these cycles break. |
| W05-6 | Leen ⇒ the reciprocal-weighted averages over [y, y^1.001] converge to the same density, independent of the base. The odd-only version follows from M(2n) = M(n) | correct, conditional on **Leen** | Partial summation gives the same limit d for natural density d. The odd starts in E have density d/2, because 2E ⊆ E has density d/2. This settles question 4 of review-W04, given Leen. |
| W05-7 | A minimum with positive share could have the same limiting time distribution as orbits reaching 1 | correct | Leen says it in so many words: "such statistics cannot detect a cycle." |
| W05-8 | "Priority": prime comparison and preprints are inputs, not certified by the RH verification | correct | The Lean RH check certifies RH only, not Selberg's classical consequence as used here, and not PT or Leen. |

### 1.3 Citation repairs needed in W05

- **Leen: cite v2 (Zenodo 23269488).** The v1 record says "There is a newer version". The v2 note reads: "the consecutive-pair merger input of Theorem 3 is now supplied by written proofs in the companion papers 'Gao's dyadic density-one coalescence conjecture' (Zenodo 23268762) and 'Quantitative synchronization of Collatz trajectories' (Zenodo 23268755)". So in v1 that input had no written proof. The statements are unchanged, but the dependency chain is longer than W05 says: Leen v2 ⇐ two more unrefereed companion papers, plus Duran.
- PT cites Leen as [23] (natural density of invariant sets) and [24], *Exact rates in Collatz synchronization* (the published-style rate used in PT Cor. 12.43). A reader of W05 should know that PT and Leen are not independent inputs.
- Typo in the abc paragraph: "Its summands using just 2 and 3 gives…" should read "That its summands use only 2 and 3 gives…".

---

## 2. W07: proof audit (finite computation in §3)

Notation as in W07. T is the shortcut map. Z_X(n) = (T^h n, A_h n) with h = ⌊log₂X/4⌋. F = (M, τ, b).

### 2.1 Step table, first assertion: d_TV(Z_X(P_X), Z_X(U_X)) → 0

| # | Step (W07 "Proof for the endpoint and count") | Verdict | Check |
|---|---|---|---|
| 1 | {Z_X(n+c) ≠ Z_X(n)} depends only on n mod 2^h | correct | If A_h agree, T^h(n+c) − T^h(n) = (3^A c + r_{w'} − r_w)/2^h, a function of the two parity words. Those words are functions of n mod 2^h for fixed c. If A_h differ, Z differs. |
| 2 | That event is exactly PT's U_h(c) (failure of balanced coalescence by step h) | correct | PT §11: "membership in U_n(c) is exactly failure of balanced coalescence by step n". Converse direction: equal Z at time h *is* balanced coalescence at time h. |
| 3 | The residue fraction is at most C√((1+ln(2+H))/(h+1)) = O(√η) + o(1), with C independent of η | correct, conditional on **PT's main coalescence theorem** (or Leen [24]) | PT abstract: uniform in c and n, effective constant. (1+ηlnX)/(log₂X/4) → 4 ln2 · η. Uniformity in c up to X^η is essential. Fixed-c coalescence (Duran, Gao) is **not** enough, and chaining adjacent pairs gives c·f_h(1), which is too big. |
| 4 | Brun–Titchmarsh: prime share of a union of classes mod 2^h ≤ const × residue share + 1/π(X) | correct | (12.18) with q = 2^h ≤ X^{1/4}, φ(q) = q/2, log(X/q) ≥ (3/4) log X gives a factor 16/3 + o(1). |
| 5 | Replacing g(p) by (1/H)Σ_c g(p+c) costs O(√η) + o(1), for any g, including g that depends on X | correct | abs(g(p) − avg_c g(p+c)) ≤ (1/H) Σ_c 1[p ∈ U_h(c)]. **The bound does not involve g.** This is the precise reason the residue bound controls *every* moving test, which TV requires. W07 should say this in one sentence. |
| 6 | Reversal: (1/X) Σ_{n≤X} g(n) (θ(n−1) − θ(n−H−1))/H + O(H ln X / X) | correct | Same identity as in PT's proof of 12.53. The terms with n > X number at most H. |
| 7 | RH: mean of abs(window/H − 1) is O(ln X/√H) + prime powers + endpoints | correct, conditional on **RH** (Selberg 1943, classical given RH) | Cauchy–Schwarz on ∫abs(ψ(t+H)−ψ(t)−H)² ≪ H X log²X gives (1/X)(1/H)Σ abs(Δ) ≪ ln X/√H. Prime powers: each lies in at most H windows, total O(√X ln²X)/X. Again **independent of g**. |
| 8 | ln p weighting vs uniform prime weighting differ by o(1) uniformly | correct | abs(Σ g(p)(ln X − ln p)) ≤ π(X) ln X − θ(X) = o(X) by PNT. |
| 9 | limsup_X d_TV ≤ C'√η, then η ↓ 0 | correct | **The order of limits is valid.** d_TV(Z_X(P_X), Z_X(U_X)) does not depend on η: η exists only inside the proof. So limsup_X d_TV ≤ inf_η C'√η = 0. No exchange of limits is taking place. |

**Optional strengthening (my sketch, not part of the verdict).** Selberg's bound holds uniformly for 1 ≤ H ≤ X. So one can take H = ⌊(ln X)^3⌋ in place of X^η. The RH term becomes (ln X)^{-1/2}, and the residue term becomes C√((1+3 ln ln X)/(h+1)). This removes the η-limit altogether and gives the explicit rate d_TV(Z) = O(√(ln ln X / ln X)) under the same inputs. It still needs PT's uniformity in c.

**Rate is necessarily slow (decisive heuristic lower bound).** Odd primes have first parity 1. If they are equidistributed among odd classes mod 2^h (true for fixed h by the PNT in progressions; for h growing with X it is heuristic, or follows from GRH), then A_h(P_X) ≈ 1 + Bin(h−1, ½) while A_h(U_X) ≈ Bin(h, ½). The TV of the A_h marginal alone is 2^{-h} C(h−1, ⌊(h−1)/2⌋) ≈ 1/√(2πh). That is 0.156 at h = 6. So d_TV(Z_X) ≳ 1/√(2πh) ≍ (ln X)^{-1/2}. This does not contradict W07, but it rules out any visible decay at enumerable sizes.

### 2.2 Step table, second assertion: d_TV(F(P_X), F(U_X)) → 0

| # | Step (W07 "Recovering the first visit to the minimum") | Verdict | Check |
|---|---|---|---|
| 10 | For n ≥ √X, every value up to time h exceeds B = X^{1/8} | correct (W07 understates it) | Shortcut values are ≥ n/2^t ≥ X^{1/2}/X^{1/4} = X^{1/4}. The inserted values 3x+1 exceed x. |
| 11 | If M(z) ≤ B and n ≥ √X, then F(n) = G_X(z, a) = (M(z), h + a + τ(z), a + b(z)) | correct | The minimum cannot occur before z, because everything before z exceeds X^{1/4} > B ≥ M(z). The ordinary time to reach z is h + A_h, since each odd shortcut step is 2 ordinary steps. The odd count adds. |
| 12 | **Early visits.** An early first visit to the minimum does not break recovery | correct | An early visit means M(n) ≥ X^{1/4} > B, so it lies inside {M(z) > B}. For n ≥ √X we also have {M(z) > B} = {M(n) > B}. |
| 13 | P(M(U_X) > X^{1/8}) → 0 | correct, conditional on **tightness in natural density** | Leen Cor. 3.8 (Σ p_r = 1), or PT Cor. 12.27 (Tao's Remark 1.4 + PT Prop. 12.26/12.30). Both are unrefereed. W07 could cite PT Cor. 12.27 and so add no new preprint. Korec-type exponents (0.7925) are too weak here. Tao alone (log density) is not enough without PT Prop. 12.30 or Leen Thm 2. |
| 14 | {M(z) > B} is a function of the endpoint, so assertion 1 transfers its negligibility to primes | correct | It is a moving test, and it is covered by step 5. |
| 15 | G_X is a common deterministic map; TV does not increase; add the two exceptional probabilities | correct | abs(P(F(P)∈S) − P(F(U)∈S)) ≤ d_TV(Z(P), Z(U)) + P(bad_P) + P(bad_U). |

**Verdict on W07's theorem: correct, conditional.** The hypotheses, each named:

- (H1) **RH**. Formally verified per Clay and Lean; human review pending. Only Selberg's L¹ consequence is used, as PT Remark 12.54(b) notes.
- (H2) **PT's uniform balanced-coalescence bound**, unrefereed 2026. Equivalently, Leen's *Exact rates* [24], also unrefereed.
- (H3) Brun–Titchmarsh and the PNT. Classical.
- (H4) **Tightness of M in natural density**: Leen v2 Cor. 3.8, or PT Cor. 12.27. Unrefereed.

No predecessor bound and no Collatz hypothesis are used, as W07 says.

**Prior art.** The smoothing, coalescence and Brun–Titchmarsh/RH machinery is PT §12.12–12.14 almost line for line. The new ingredient is narrow: replacing "invariant set with bounded defect" by "equality of Z_X off U_h(c)", which permits tests that depend on X. W07's "Proposed extension … no claim of priority" is the right label. I found no statement of the clock transfer in PT itself (§12.12 Cor. 12.44–12.46 are about Col_min only).

**Edits that W07 should make (correct with fix, wording only):**

- (a) Say explicitly that every error term is independent of g. That sentence is what "total variation" rests on.
- (b) Cite which PT theorem supplies the uniform bound (§12.1 "Uniform coalescence", or Leen [24] Thm 2.11, as PT Cor. 12.43 does).
- (c) Cite Leen v2.
- (d) In the opening, "Early positions can still look strikingly different at every scale in our small experiment" should become "at every tested scale". By the parity lower bound in §2.1 the difference is largely forced by the oddness of primes.

---

## 3. W07 / E07: finite computation (separate verdict)

**Verdict: correct as arithmetic. No evidential weight for the limit** (W07 says so itself).

I recomputed with independent C code: a direct sieve, T^h and A_h, ordinary orbit to its minimum, and TV by merge-count of sorted keys.

| log₂X | h | primes | endpoint TV (W07 / mine) | clock TV (W07 / mine) | injective baseline 1 − π(X)/X |
|---|---|---|---|---|---|
| 12 | 3 | 564 | 0.8274 / 0.8274 | 0.2529 / 0.2529 | 0.862 |
| 16 | 4 | 6,542 | 0.8627 / 0.8627 | 0.1112 / 0.1112 | 0.900 |
| 20 | 5 | 82,025 | 0.8777 / 0.8777 | 0.0621 / 0.0621 | 0.922 |
| 24 | 6 | 1,077,871 | 0.8916 / 0.8916 | 0.0484 / 0.0484 | 0.936 |

The project's \`prime-transfer.txt\` numerators also match (for example, at 2^24: 32245470270190 / (2·X·π(X)) = 0.8916).

**Why the endpoint distance rises (a predictable artifact).**

- If n ↦ Z were injective, the TV would be exactly 1 − π(X)/X, which rises towards 1. At h ≤ 6 each fibre of Z has at most C(6,3) = 20 elements, so the map is nearly injective. The measured values sit a steady 0.035–0.045 below the injective baseline.
- Smoothing needs f_h(c) to be small for c up to H. My exact values are below. For c ≥ 31 and h ≤ 12, essentially no pair has merged, which already covers the tested range (h ≤ 6).

| h | f_h(1) | f_h(3) | f_h(31) | f_h(1000) |
|---|---|---|---|---|
| 8 | 0.680 | 0.953 | 1.000 | 1.000 |
| 16 | 0.615 | 0.861 | 0.977 | 1.000 |
| 24 | 0.585 | 0.811 | 0.936 | 0.995 |

The ratio f_h(c)/√((1+ln(2+c))/(h+1)) is still rising (1.3 → 2.5) at h = 24, so the asymptotic regime has not started.

**Decisive scale estimate.** Take C ≈ 2.5 (a fit from the pre-asymptotic range, so indicative only) and the Brun–Titchmarsh factor 16/3. The residue term alone drops below 0.5 only when h ≳ 1,700, that is X ≳ 2^{6800}. That is before the RH term is even counted. **No enumeration can test W07's limit.** A Monte Carlo of f_h(c) at h in the thousands, which is cheap through the 2-adic pair chain, would be the useful next measurement: it would estimate the effective constant in (H2), the step on which the whole rate depends.

---

## 4. W08 core question: does any of this separate a minimum of 1 from a larger one?

**No, and none of the documents claims to.** The 3n−1 control (shortcut T₋(n) = n/2 or (3n−1)/2; cycles with minima 1, 5, 17):

- **Do the hypotheses carry over?** Yes. T₋(N) = −T₊(−N) on Z₂, and the pair (N, N+c) maps to (M, M+c) with M = −N−c, so f_h(c) is *identical* for the two maps. PT treat this case explicitly (Remark 8.6, Cor. 11.13: "Membership in any specified cycle basin therefore agrees for almost every such pair", and "the analogous statements hold for finite-defect invariant sets of the 3x−1 map, including its cycle basins"). RH, Brun–Titchmarsh and the PNT do not depend on the map. So W07 assertion 1 holds verbatim for 3n−1. Assertion 2 would also need tightness of M for 3n−1. I did not check that against a primary statement. Empirically, every n ≤ 2^24 ends in one of the three cycles.
- **What does the transfer predict, and what is observed?** Equal prime and integer masses at *each* of the three destinations. At X = 2^24:

| Basin minimum | Integer share | Prime share |
|---|---|---|
| 1 | 0.3276 | 0.3269 |
| 5 | 0.3243 | 0.3247 |
| 17 | 0.3482 | 0.3484 |

  The endpoint TV for 3n−1 is 0.8916, the same value as for 3n+1. The clock TV for 3n−1 is 0.0580.
- **Conclusion.** W05's RH transfer, Leen's fate-independence, W07's TV transfer, W04's clock tightness and W03's short-path lemma are all **blind to the destination**. They hold equally when several minima carry positive mass, as they do for 3n−1. None of them rules out a known cycle, so none fails the control. Equally, none supplies an exclusion. W05's abc paragraph also passes the control: the real 3n−1 cycles satisfy the analogous inequality.
- **What a useful lemma must do.** A lemma that could separate minima must use an arithmetic fact that is true for 3n+1 and false for 3n−1 (for example, a statement about the sign of D = 2^L − 3^K, or a property of 1 that 5 and 17 lack under T₋). That is W08 priority 1, and nothing in these documents starts it.

---

## 5. W03 (v5) and W04 (v7) against the earlier reports

### W03

| Earlier item (review-W03) | Status in v5 | Verdict |
|---|---|---|
| Step 4: say the fixed-cutoff target is *equivalent* to Collatz and cite Tao Remark 1.4 | "Scope" now says equivalent, cites Remark 1.4 and Thm 3.1 | fixed |
| Step 12: "one minimum at a time" is also equivalent; q_X(m) ≡ 0 unless m is a counterexample | Scope: "does not remove that difficulty". But the section heading is still "A smaller question we can attack one minimum at a time", and the free sieve (q ≡ 0 for even m and m ≡ 1 mod 4; q → 0 for 3 ∣ m) is absent | **gap (labelling)**. Retitle it "An equivalent form, one minimum at a time" and add the free sieve |
| Cite "Remark 1.4, footnote 2" in place of "the discussion immediately after" | The body still says "Theorem 1.3 and the discussion immediately after it" | minor, not fixed |
| Bařina link broken | DOI now used | fixed |
| Credit Terras–Everett | "classical Terras–Everett parity argument" | fixed |
| Step 19: the short-path lemma never uses M(n) = m | Still phrased "starts with minimum m that reach it…" | minor, not fixed. The proof uses only "the first visit to m comes after step h", so the lemma is unconditional |
| Step 16 wording ("differ by a power of 3") | Separation exactly 2^r gives difference 3^{A_r} | correct as written for k = 1; no change needed |
| Step 17: the threshold j ≥ 370 for m ≈ 2^71; Hoeffding | Not added | minor |
| Label the W04 pointer | "candidate time estimate" | fixed |
| Green's footnote 3 | Not cited | minor (it is the reason behind W08 priority 3) |

No new invalid step was introduced in v5.

### W04

| Earlier item (review-W04) | Status in v7 | Verdict |
|---|---|---|
| Q1: how the TV error O(2^h/(y ln y)) enters E Z and P(Z > 0.001L) | "error in expectation at most hδ, second moment h²δ, each probability δ" | fixed |
| Prior-art search | Leen cited as stronger prior work; W04 relabelled "alternative argument" | fixed. Leen covers ordinary time (Remark 7.6). W04's tightness of the odd count follows from the *marginal* ordinary and shortcut laws, since b = τ_ord − τ_short and the centres subtract (3/d − 2/d = 1/d). A *limit law* for b would need the joint statement. Add that sentence |
| Q3: §5 needs no local lemma; cite Tao Thm 3.1 | Both done | fixed |
| Q4: does μ_Y depend on Y? | "Leen's minimum law also implies that the limit is independent of the base." The next paragraph says the comparison alone does not show this | correct, conditional on Leen. Reword so that the two sentences do not read as a contradiction |
| Q7: the fixed-m window question adds no leverage | Still presented as "a precise remaining question" | **gap (labelling)**. Given Mazur and the window tightness (true for almost all n), "no fixed m > V captures positive weight within R√ln n" ⇔ Collatz. Say so |
| Q8: §6 distances sit at the noise floor | "comparable to ordinary sampling fluctuations … no rate" | fixed |
| Step 27: a multiple of 3 has *no* odd predecessor | Still "might have few predecessors" | minor, not fixed |
| Reproduction files are local | Labelled local | acceptable |
| **Tao Lemma 5.3 slip** (lemma53-second-read) | Not mentioned in W03 or W04 | **gap (citation)**. I confirmed on p. 28 of the current arXiv version that the proof ends "c_n(X) ≪ Σ_{a∈N^{m_0}} 2^{-a_[1,m_0]/2} and the claim follows from summing the geometric series". Each geometric factor is 1+√2 > 1, so as written the sum grows like (1+√2)^{m_0}. I checked the arithmetic of the proposed fix (Σ 2^{-|a|}(1 + a_{m_0}) = 1 + E[Geom(2)] = 3, plus an o(1) tail). I did not re-derive (5.24)–(5.26). W04 depends on Prop. 1.11, and through it on Lemma 5.3, so it should carry a one-line note that the lemma holds with the fix |

No new invalid step was introduced in v7. Sections 2–4 remain as audited in review-W04, all steps valid.

---

## 6. First invalid implication

**None found** in W05, W07, W03 v5 or W04 v7. Everything that remains is one of four kinds:

- (i) conditional on named unrefereed inputs: PT (2611.39424, 29 Nov 2026), Leen v1/v2 and their companion papers, Mazur (Lean-checked), and RH (Lean-verified, under human review);
- (ii) a labelling gap, where an equivalent of Collatz is presented as a smaller question (W03 §"A smaller question", W04 "precise remaining question");
- (iii) a citation repair (Leen v2; Lemma 5.3 note; Tao Remark 1.4 anchor);
- (iv) a finite computation that is correct but carries no evidential weight for the limit.

## 7. Decisive tests and next checks

1. **Effective constant in (H2).** Estimate f_h(c) for h up to about 2,000 by Monte Carlo over random 2-adic residues. If the effective C stays near 2–3, W07's rate is real but astronomically slow. If it grows, W07 depends entirely on PT's proof.
2. **Rate sanity check.** Compute d_TV of the A_h marginal (primes vs integers) for h = 4…8 and compare it with 2^{-h} C(h−1, ⌊(h−1)/2⌋). A match confirms that the early-scale gap is the oddness of primes.
3. **Control gate for any new exclusion lemma.** Run it on T₋ with its basins 1/5/17 (shares ≈ 0.328 / 0.324 / 0.348 among integers and primes at 2^24). Reject the lemma if it excludes 5 or 17.
4. **Make PT Thm 12.53 / W07 independent of Leen.** Cite PT Cor. 12.27 for tightness. Then the inputs are RH, PT and Tao only.

---

## Plain-language summary

1. We checked whether a new argument (W07) really proves that, in the long run, prime starting numbers behave like all starting numbers in where their paths bottom out and how long the descent takes. As far as we can tell, it does, provided several recent unreviewed papers are correct.
2. The computer numbers in W07 are right: we recomputed every one of them. They are far too small to show the long-run effect, which would only appear for numbers with thousands of digits.
3. The summary of the RH and abc news (W05) matches the original announcements and papers. A few citations need updating.
4. None of these results can tell whether a path ends at 1 or at some other low point. A related puzzle (3n−1) has three different endpoints, and the same reasoning works there without trouble.
5. So these tools are useful facts about Collatz, but not a route to proving it. For that we would need an idea that works for 3n+1 and visibly fails for 3n−1.
