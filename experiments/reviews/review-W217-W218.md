# Referee report: first arrivals that persist (W217) and one local shortcut (W218), answering notes #1322 and #1326

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W217 v2 ("How long first arrivals must persist", with the max(1 − ρ, C) repair from #1326), W218 v2 ("A local shortcut behind four mergers"), map items N306, N300 and N304 (revision 1180), W211 v1. I read N305 for the constants it is compared with. I wrote no map items, docs or notes.
**Primary source opened:** Bilu, *The many faces of the Subspace Theorem*, Astérisque 317 (2008), Theorem 2.3 (Schlickewei), pp. 4–5 of the Numdam PDF.
**Evidence:** W217 and W218 contain no scripts. I ran N304's script (W218 depends on N304) verbatim. I also wrote eight independent scripts (section 6). All runs are light: the longest took 100 s and none used more than about 1 GB.

## 0. Verdict in one paragraph

**I found no error in W217 or W218. Both proofs hold as written, and every number I checked reproduces exactly.**

- **W217** proves something real but narrow. Fix any C below 3.81884. Then for all large enough bit lengths b, the set of numbers that the cutoff [1, Y] reaches *for the first time* at step ⌊Cb⌋ has at least 2^{βb} members, for every β < 1 − C/3.81884. In plain words, an "empty first-arrival layer" can never appear that early. So the W210 method of proving boundedness by finding an empty layer cannot succeed at any horizon below about 3.82 steps per bit.
- I re-derived the four steps the author asked about. All four hold:
  - **the dyadic denominator cancellation:** the 2^t factor in the archimedean bound is exactly offset by the 2-adic size of Z;
  - **the two kinds of shifted family:** the k ≥ m case, and the k < m case with its signed-integer prefix h;
  - **the passage to an earlier common layer;**
  - **the max(1 − ρ, C) repair:** the parameter box is now nonempty and j > 0 for every allowed C and ρ.
- The one deep input is the p-adic Subspace Theorem. It is a published theorem, cited and applied correctly, so the result is **unconditional but ineffective**. Nobody can say from which b onwards it holds, so it yields no finite threshold.
- **3.81884 is exactly log 3 / log(4/3) = 3.8188416793…**, and it is correct.
- It **does not replace any project threshold.** The Lean bounds 2075, 3781, 28955 and 44247 × 2^60 are untouched, and no step like 3781 → 2331 follows, because W217 says nothing about cycles.
- It holds just as well for the 3n − 1 mirror, which has cycles. So it excludes no cycle and no escape. It only limits one method.
- **W218** is a correct finite identity. It reproduces all four W211 shortcuts, including the dates, rival starts and common values, and it gives a correct exponential family that the N304 list provably misses. It shows that N304's halving-budget hypothesis cannot simply be dropped. It proves nothing about the 20b question, and it says so.

## 1. What the claims depend on

| Ingredient | Where used | Status |
|---|---|---|
| Schlickewei's p-adic Subspace Theorem (Bilu Thm 2.3): points x ∈ Z^m with ∏_{p∈S}∏_i \|L_{i,p}(x)\|_p ≤ ‖x‖^{−ε} lie on finitely many proper subspaces | W217 §2 separation (and N300, N305) | **Published theorem, checked against the PDF.** It is applied with S = {∞, 2, 3}, m = 2, and the fixed forms (X, X − Z), (X, Z), (X, Z). The forms do not depend on b, the family or the cutoff, so one application covers every case at once. It is ineffective. |
| Fair-coin (Hoeffding) tail bound | W217 §2 restarting | Standard. |
| Parity words of length L ↔ residues mod 2^L, on all of Z (Terras) | W217 §2 and §4 (signed h), W218 §3 | Standard. It also holds for negative integers, which is what the "temporarily extend to signed integers" step needs. |
| N304 offset criterion | W218 §3 ("outside the guarantee in N304") | Used only as a contrast, not as a premise. |
| W210, W211 finite data | W218 §2 | Reproduced independently (section 6). |

## 2. W217 v2: how long first arrivals must persist

Notation: α = log₂3, f = α − 1, g = 1 − α/2, S_i = α·a_i − i, and C_* = 1 + f/g.

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | C_* = 1 + f/g = 3.818841679…; the exponent at C = 3 is any number below 0.2144 | **correct** | C_* = α/(2 − α) = log 3/log(4/3) = 3.81884167930641800916… (50 digits, constants.py). 1 − 3/C_* = 0.21442148. |
| 2 | §2 separation identity: V_i = 2^{S_i}V + E_i with 0 ≤ E_i ≤ i/2 at a running minimum | **correct** | Each "+1/2" is later multiplied by 2^{S_i − S_{h+1}} ≤ 1. |
| 3 | §2 height: 3^{A+a}2^{−t−i} ≥ 2^{b−r−4} when V_i ≥ 2^{b−1} | **correct** | It follows from V_i ≤ 2^{S_i}·2·3^A2^{−t}·2^{r+1} + i/2. |
| 4 | **§2 dyadic denominator cancellation:** with X = 3^{A+a}(d − d′) and Z = 2^{t+i}(V_i − V_i′), the common real translation c cancels and 0 < \|X − Z\| ≤ 3Mb·2^{t+i} | **correct** | Re-derived: Z = X + 2^t3^a(e_d − e_{d′}) + 2^{t+i}(E_i − E_i′). Then 3^a ≤ 2^i (from S_i ≤ 0) gives the bound. X ≠ Z because 2^{t+i+L} divides Z but 2^L does not divide X, since \|d − d′\| < 2^{r+1} ≤ 2^L. |
| 5 | §2 Subspace product ≤ 3Mb·2^{r+1−L}; all collisions lie on finitely many lines; slopes → 1 force no collisions for large b | **correct** | Factors: \|X\|_∞ ≤ 3^{A+a}2^{r+1}, \|X−Z\|_∞ ≤ 3Mb·2^{t+i}, \|Z\|_2 ≤ 2^{−t−i−L}, \|X\|_3 ≤ 3^{−A−a}, and the other two factors are ≤ 1. The 2^t from the denominator appears once at ∞ and once at 2, so it cancels *exactly*. The height ≤ 2^{O(b)} and \|Z/X − 1\| ≤ 48Mb·2^{−m} → 0. This matches Theorem 2.3 exactly (normalisation ‖x‖ = max). |
| 6 | §2 restarting: the bad-word count 2^L·2r·exp(−2(ξ/α)²r), δ > 0, the restart advances > r/2, at most 4M/ρ + 3 windows, and (1) follows | **correct** | ξ < g/4 makes the endpoint increment (≤ −gr + ξr) lower than every first-half increment (≥ −gr/2 − ξr). With η·ln 2 < (ξ/α)² the exponent loss is positive. The union over a polynomial number of (family, i, a) costs only poly(b). |
| 7 | §2 uniformity across cutoffs ("simultaneously for every cutoff") | **correct** | The exceptional sets may depend on Y. Their size bound does not, and the single Subspace application covers collision pairs from every Y and b together, so the onset b₀ is uniform. |
| 8 | **§3 parameter box with max(1 − ρ, C) < C′ < C_*(1 − ρ)**; j = n − m > 0; Δ = f(1 − ρ) − g(C′ − 1 + ρ) > 0 | **correct (repair works)** | The box is nonempty because ρ < 1 − C/C_* gives C < C_*(1 − ρ), and C_* > 1 gives 1 − ρ < C_*(1 − ρ). Δ > 0 is equivalent to C′ < C_*(1 − ρ). Grid check over C ∈ (0, C_*) and ρ ∈ (0, 1 − C/C_*): 0 failures (constants.py). Without the max, C < 1 − ρ allowed j < 0. That was the earlier defect, and it is now fixed. |
| 9 | §3 the original path stays above Y through date j, and log₂(z/Y) ≥ (Δ − ε)b − O(1) | **correct** | log₂V − log₂Y ≥ fm − O(1) because x ≥ 7Y/8, and the positive additions give T^q(V) ≥ 2^{S_q}V. |
| 10 | §4 a shortest competitor satisfies u = 3^D2^{m−k}d + O(b) with D ≥ 1 | **correct** | Correction products are 1 + O(b/Y). The ratio u/x lies in [2/3, 8/7] + o(1). *Empirically (layers.py, b = 20–24):* max \|u − 3^D2^{m−k}d\| = 7, 1, 2, 2 over all actual competitors. |
| 11 | **§4 shifted family k ≥ m:** V = u = 3^D2^{−t}d + e_d with t = k − m and c = 0, grouped by (k, D, offset) | **correct** | Polynomially many groups. Here the 2^{−t} denominator is the one cancelled in claim 4. |
| 12 | **§4 shifted family k < m:** u = 3^D2^pd + h, the first p parities are those of h (signed), and V = T^p(u) = 3^{D+a_p}d + T^p(h) | **correct** | T^p is affine on the residue class mod 2^p, including negative integers. *Empirically:* the prefix parities matched in 27/27, 120/120, 15/15 and 256/256 actual competitors with k < m. |
| 13 | §4 the upper bound log₂(z/Y) ≤ fp − gq + εb + O(1); k ≥ m contradicts §3; k < m gives fk ≤ 2εb + O(1), so s > ⌊Cb⌋ | **correct** | With q = j when k < m, the two bounds differ only by fk. 4ε < f(C′ − C) leaves room. When k ≥ m the competitor cannot climb back to the height Δb above Y, since 2ε < Δ. |
| 14 | §5 distinct destinations; a shortest path's value at ⌊Cb⌋ is new; values are distinct; count ≫ 2^r/b² ≥ 2^{βb} | **correct** | An earlier arrival at date ⌊Cb⌋ could be extended along the common suffix, which would contradict minimality. Equal remaining lengths and determinism give injectivity. β < ρ. |
| 15 | Scope: ineffective, says nothing at 20b, no escape | **correct** | See section 4. |

**Minor presentation points (no change to the result).** The first is §2's phrase "restrict the domain to the actual qualifying parameters" (in §4). It would read more safely with one added sentence: the Subspace step is applied once, to all collision pairs from all cutoffs and families, so b₀ does not depend on Y. The second concerns the title of N306, "persist exponentially through any fixed C below 3.81884". It should say "for all sufficiently large b (ineffective)", as the doc does.

## 3. W218 v2: the local shortcut

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | §1 identity: if v + 1 = 2^a d (a ≥ 1 odd steps, then two even steps), 0 ≤ t ≤ i and 3^t divides v + 1, then u_t = 2^t(v+1)/(2·3^t) − 1 reaches z = (3^a d − 1)/4 in a + 1 + t steps, saving i + 1 − t | **correct** | Re-derived: from u_0 = (v − 1)/2, a − 1 odd steps reach 3^{a−1}d − 1 ≡ 2 (mod 4). One even and one odd step then give (3^a d − 1)/4. *Exhaustive check:* all 749,996 pairs (v, t) with v < 2·10⁶ pass. |
| 2 | §1 necessary conditions: v > 2Y + 1, and v + 1 > 2(3/2)^t(Y + 1) | **correct** | These are just u_t > Y written out. |
| 3 | §2 the four witnesses (x, i, v, a, t, u_t, saved) = (1,126,015, 54, 3,127,295, 11, 1, 1,042,431, 54), (1,394,431, 202, 2,557,759, 6, 0, 1,278,879, 203), (1,689,023, 53, 3,127,295, 11, 0, 1,563,647, 54), (2,091,647, 145, 3,683,791, 4, 0, 1,841,895, 146) | **correct** | All reproduce exactly. Dates i + a + 2 = 67, 210, 66, 151; rival lengths a + 1 + t = 13, 7, 12, 5; common values 67,625,867, 7,283,621, 67,625,867, 4,662,299. These match W211's table entry for entry. Every rival is below its start. Rows 1 and 3 share the run v = 3,127,295. Row 1 needs t = 1 because u_0 = 1,563,647 is larger than x = 1,126,015. |
| 4 | W211 (input): at step 209 the exact layer is nonempty precisely for Y ∈ [1,394,431, 1,841,895), with only destination 14,567,242; step 210 is empty | **correct** | Independent layer computation at Y = 1,394,430, 1,394,431, 1,500,000, 1,841,894 and 1,841,895 gives exactly this (w211_crosscheck.py). |
| 5 | §3 the family 1110 1^a 00 with a = ⌊θb⌋ has ≫ 2^{(1−θ)b} starts in [9Y/10, Y], all positive-time states are above Y, and u_0 = (v − 1)/2 saves 5 steps | **correct** | v = (27x + 19)/16. 300 random instances with b up to 400 and θ ∈ {¼, ½, ¾} all pass. |
| 6 | §3 x + 1 = 8h with h ≡ 13 (mod 16); the parities of w₁, w₂, w₃ are 110010, 10110 and 0… | **correct** | 27h ≡ −1 (mod 32) forces h ≡ 13 (mod 16). The parity claims were checked for every h ≡ 13 (mod 16) below 2^14. |
| 7 | §3 T^s(w_l)/z ≤ (2/3)^{n−s}(3^{l−1}/2^l + 27/x) ≤ 3/4 + 18/x for 7 − l ≤ s < n, so no shifted start reaches z early | **correct, and the bound is tight** | In exact rational arithmetic it holds on all instances. The ratio to the bound reaches 1 − 10^{−16}, so a floating-point check *falsely fails* in the 16th digit. Anyone re-checking this must use exact arithmetic. |
| 8 | The initial run length 3 is outside N304's guarantee (m ≥ 3e + 7) | **correct** | Here e = 3, so N304 would need m ≥ 16. |
| 9 | Headline: "eliminates exponentially many long, high paths" | **correct with fix (wording)** | The eliminated paths have length θb + 6 < b. "High paths of length about θb" is more accurate than "long". |
| 10 | "What this leaves open" | **correct** | Nothing here forces a qualifying turn on an arbitrary path. |

**N304 script (dependency, run verbatim).** It prints [43, 4], [60, 6], [182, 14] and [375, 22] at the four cutoffs. That is **706 comparisons, 46 of them with a faster path**, while N304's text says 704 and 44. Every assertion passes, and the special example reproduces: offset 381, x = 7,281,311,743, u = 3,640,655,871, z = 6,463,885,368,134. The count in N304's prose should be updated. This does not affect W217 or W218.

## 4. What W217 excludes, what is conditional, and the next test

- **Excludes:** an empty exact first-arrival layer at horizon ⌊Cb⌋ for any fixed C < 3.81884, for all large b and uniformly over the cutoffs in the band. So any W210-style boundedness certificate must use horizons of at least about 3.82b asymptotically. It does **not** exclude an empty layer at 20b, and it does not exclude cycles or divergent orbits.
- **Conditional:** nothing beyond the Subspace Theorem, which is published. The result is **proved but ineffective**: no explicit b₀, so no finite threshold or verification bound can be extracted. Finite data are consistent with it but far from testing it. At b = 20 the 3x+1 layers stay nonempty to 9.1b (182 steps) at Y = 1,223,338, and to 209 steps on W211's interval.
- **Supersedes:** N305's constants 1.53915 and 1.21234 (both recomputed: 1.5391545794 and 1.2123362570) and N300's ordinary-mark statement, if W217 is accepted.
- **Next test that could invalidate it.** No finite computation can refute an ineffective asymptotic statement. The falsifiable core is the separation step. My finite run (b = 32, r = 16) is in section 6. The next test should repeat it at b = 40 and b = 48 with L = ⌈1.25r⌉ and ⌈1.1r⌉ for all three family types, sampling parameters where exhaustion is too costly. A *growing* number of collisions at L = (1 + η)r would contradict the Subspace step. The second test is a second reader for §4's grouping claim, "polynomially many families cover every shortest competitor". I found no gap there, but it is where a hidden case would most likely sit.

## 5. Sign-blindness (3n − 1 mirror) and the gating tests of review-regroup-N174-N243

**Mirror.** W217's argument holds for the 3n − 1 map with sign changes only:

| Place | 3x+1 | 3x−1 |
|---|---|---|
| Start of the odd run | x = 2^m d − 1 | x = 2^m d + 1 |
| E_i at a running minimum | ∈ [0, i/2] | ∈ [−i/2, 0] |
| Lower bound in §3 | uses positive additions | loses an additive O(q·2^{2εb}), which is negligible |
| Corrections | ∏(1 + 1/(3v)) | ∏(1 − 1/(3v)) |
| Separation, Subspace step, §4–§5 | as written | unchanged |

**The sign enters nowhere essentially.** The mirror's cycles (1; 5, 7, 10; 17, …) all lie below any large Y, so they sit in L₀ and never count as new. Numerically the mirror's layers look the same:

- at b = 20, the layer at ⌊3.8b⌋ has 144 elements for 3x−1 and 109 for 3x+1;
- the last nonempty layer is 9.05b for 3x−1 and 9.10b for 3x+1.

This is **not a defect**: W217 makes no claim that fails for the mirror. But it means W217 **cannot** contribute to excluding nontrivial cycles or divergence, and it does not claim to. W218's identity has the same mirror form, with v − 1 = 2^a d. It is a finite shortcut with no cycle content.

**Gating tests.**

1. **Normalisation control:** not applicable. W217 is a lower bound on a layer, not a complexity obstruction, and its estimates are already in log-multiplier form.
2. **Shuffled-destination control: passed.** The separation step uses the true integer recurrence. With random starts of the same size, collisions persist at L = r + 12 (52 pairs). In all seven affine Collatz families they vanish by L = r + 12 or earlier (section 6). N300 already notes that W203's synthetic parity code breaks this step. So the result is genuinely about Collatz arithmetic, not a generic statement.
3. **Two-sided reality control:** both 3x+1 and 3x−1 satisfy the conclusion. So it cannot be what forces descent. It limits a method, which matches its stated scope.

**Prior art (brief).** W217 does not claim novelty explicitly. A brief search found no statement about exact first-arrival layers of [1, Y]. The nearest results concern total stopping times of single integers: Applegate–Lagarias (infinitely many n with total stopping time ≥ 6.143 log n) and a Lean repository on extreme stopping times. Neither implies W217, and W217 implies neither. The constant log 3/log(4/3) is the natural "run of odd steps, then typical decline" heuristic. The rigorous route through Subspace separation looks new to this project.

## 6. Reproduction

All files are in experiments/reviews/review-W217-W218/: the author's material in author/ (verbatim copies of W217 v2, W218 v2, W211 v1, N300, N304 and N306, plus N304's script), my scripts in mine/, and outputs in out/. Python 3 (numpy from /usr/bin/python3 for the layer scripts).

| Script | Source | Output |
|---|---|---|
| author/n304_offset_check.py | N304, verbatim | 65536 [43, 4]; 100000 [60, 6]; 262144 [182, 14]; 524288 [375, 22]; the special example 01000001 → ['00011100', '01011100'], t = 1, offset 381, 7281311743 → 3640655871 → 6463885368134. All assertions pass (0.2 s). The counts total 706/46, against the 704/44 in the text. |
| mine/constants.py | independent | C_* = 3.8188416793064180091648…; 1 − C/C_* table (0.21442148 at C = 3); N305's constants 1.53915457938 and 1.21233625702; 0 empty parameter boxes on the grid. out/constants.txt |
| mine/w218_check.py | independent | The §1 identity on 749,996 pairs; the four rows matching W211; the residue and parity claims of §3; 300 large random instances of the §3 family, with the bound checked in exact rationals (max ratio to bound = 1.0, i.e. tight). out/w218_check.txt |
| mine/separation_test.py | independent | See the table below (38 s). out/separation_test.txt |
| mine/concentration_scaling.py | independent | The fraction of random parameters with max\|S_q + gq\|/b > 0.1 falls 0.81 → 0.60 → 0.38 → 0.17 → 0.05 → 0.00 as b = 32 → 1024, consistent with (1). out/concentration_scaling.txt |
| mine/layers.py sizes plus / minus | independent | Exact layer sizes for 3x+1 and 3x−1 at b = 14–20; last nonempty layer 4.93b–9.10b (plus) and 6.83b–9.05b (minus). out/layers_sizes.txt |
| mine/layers.py construction b ρ C C′ | independent | W217's construction at (20, .5, 1.5, 1.75), (22, .5, 1, 1.1), (22, .4, 1.5, 1.7) and (24, .5, 1, 1.1). Competitor offsets \|u − 3^D2^{m−k}d\| ≤ 7, and the signed prefix matched in 418 of 418 competitors with k < m. Δb is only 0.7–4 bits here, so many paths still return or are beaten: these sizes are far from asymptotic. out/layers_construction.txt |
| mine/w211_crosscheck.py | independent | numpy layers equal plain-set layers (Y = 65536, 60 steps); W211's interval [1,394,431, 1,841,895) and destination 14,567,242 at step 209 confirmed, with step 210 empty (100 s). out/w211_crosscheck.txt |

Separation test (b = 32, r = 16, every d ≤ 2^17), counting colliding pairs (same family, i, a_i and V_i mod 2^L):

```
b=32 rho=0.50 r=16 m=16; 131072 parameters per family
original V=3^m d-1                           n=131023 colliding pairs: L=r-4:4018652 L=r+0:120751 L=r+2:16022 L=r+4:4207 L=r+6:1449 L=r+8:235 L=r+12:0
                                             max_q |S_q+gq|/b over the run above 2^(b-1): median 0.149, 99% 0.693, max 1.238
k>=m: V=floor(3^13 d/2^5)+0                  n= 87970 colliding pairs: L=r-4:999087 L=r+0:86097 L=r+2:22783 L=r+4:0 L=r+6:0 L=r+8:0 L=r+12:0
                                             max_q |S_q+gq|/b over the run above 2^(b-1): median 0.025, 99% 0.371, max 1.114
k>=m: V=floor(3^13 d/2^5)+7                  n= 87970 colliding pairs: L=r-4:999083 L=r+0:86083 L=r+2:22780 L=r+4:0 L=r+6:0 L=r+8:0 L=r+12:0
                                             max_q |S_q+gq|/b over the run above 2^(b-1): median 0.025, 99% 0.371, max 1.139
k>=m: V=floor(3^19 d/2^14)-3                 n=100800 colliding pairs: L=r-4:1431526 L=r+0:40821 L=r+2:191 L=r+4:10 L=r+6:0 L=r+8:0 L=r+12:0
                                             max_q |S_q+gq|/b over the run above 2^(b-1): median 0.025, 99% 0.421, max 1.114
k<m: h=-1 p=5 -> V=3^12 d-1                  n=127032 colliding pairs: L=r-4:2984343 L=r+0:109626 L=r+2:22470 L=r+4:71 L=r+6:26 L=r+8:4 L=r+12:0
                                             max_q |S_q+gq|/b over the run above 2^(b-1): median 0.074, 99% 0.545, max 1.213
k<m: h=3 p=6 -> V=3^9 d+2                    n= 21969 colliding pairs: L=r-4:48478 L=r+0:0 L=r+2:0 L=r+4:0 L=r+6:0 L=r+8:0 L=r+12:0
                                             max_q |S_q+gq|/b over the run above 2^(b-1): median 0.000, 99% 0.297, max 1.040
k<m: h=5 p=3 -> V=3^9 d+2                    n= 21969 colliding pairs: L=r-4:48478 L=r+0:0 L=r+2:0 L=r+4:0 L=r+6:0 L=r+8:0 L=r+12:0
                                             max_q |S_q+gq|/b over the run above 2^(b-1): median 0.000, 99% 0.297, max 1.040
control: random V of the same size           n=131031 colliding pairs: L=r-4:4266919 L=r+0:265850 L=r+2:66177 L=r+4:16580 L=r+6:4117 L=r+8:997 L=r+12:52
                                             max_q |S_q+gq|/b over the run above 2^(b-1): median 0.149, 99% 0.693, max 1.288
```

Collisions disappear by L = r + 4 to r + 12 in every Collatz family, including the dyadic (t = 5, 14) and the shifted (h = −1, 3, 5) ones. The random control still has 52 at r + 12. This is a finite illustration of the asymptotic separation claim, not a proof of it.
