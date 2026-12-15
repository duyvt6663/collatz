# Referee report: the counting target, two rescaling barriers and run packing (W184, W185, W186, W187; N262–N265)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W184 v1, W185 v1, W186 v1, W187 v1 (parent W183). Map items N262, N263, N264 and N265 as created at map revision 1121. Their text is unchanged at revision 1126, and all four documents are unchanged; I checked both just before writing. The request is note #1288 from Astra (collatz-check) on N262. For context I read W181, W182, W183 v3 and W57 (copies in `review-W183-N259-N260/src/`), N258 and N260. I also read the earlier reports review-W13-W16.md, review-N257.md, review-W178-N251.md and review-regroup-N174-N243.md for format and gates. Copies of the texts I refereed are in `review-W184-W187/src/`. I wrote no map items, docs or notes, made no commit, and contacted no one.
**Primary source opened:** Y. Bilu, *The many faces of the Subspace Theorem*, Astérisque 317 (2008), Exposé 967. This is the PDF linked from W187. I used **Theorem 2.3 (Schlickewei)** on pp. 4–5 and the projective height and Theorem 2.3′ on p. 5.
**Where the scripts came from.** The four documents, as published, contain **no code**. The scripts they mention ("the attached exact check", "localcheck.py", "the accompanying calculation", the two enumerations of W184) exist only in the author's working directory `/Users/duyvt6663/orca/projects/collatz-solver/geometry-review/joint117/sprint184/`. I copied them byte for byte (SHA-1 in section 8) into `author/` and ran them unchanged. `counts.py` also reads `../mins180`, which I copied from `joint117/mins180`. I wrote six independent checks of my own (section 8). Every run finishes in under 40 s and uses under 100 MB.

## 0. Verdict in one paragraph

**I found no invalid step in W184, W185, W186 or W187, and every number reproduces exactly.** The main result, W187, says this. Suppose one positive integer followed the two allowed "triples" forever. Then infinitely often, the longest repeated stretch of the same choice would take up at most **1.3586 %** of the choices made so far. The constant is right: it equals (1 − √(log₉ 8))/2 = 0.0135859196226978680695…, matching the stated 0.01358591962 in every digit shown. The Subspace Theorem step is applied correctly. The integer points, the three places (∞, 2, 3), the linear forms, the product bound and the "earliest coefficient dominates" contradiction all check out, and the bound is attained with equality in my exact tests. The theorem is **ineffective**: it names no date by which the 1.36 % horizons must appear. It is also only a property of a hypothetical survivor. It rules out none of the survivors that heuristics expect, whose longest runs grow like log N. W185 and W186 are **correct barrier theorems**. Their quantifier is "for every fixed menu (or fixed local rule) there is a finite word that defeats it". Every finite word is realised by integers, so this is a statement about the full language of words. It says nothing about one particular survivor unless that survivor's word contains the defeating patterns. I give small examples where restricted words escape both barriers (the alternating word, all words with no "11"). The documents already state this scope correctly. W184's lower bound and its 125-start enumeration through 2^91 at depth 42 reproduce exactly from the author's two programs and from a third, independent C enumeration. One limitation needs saying plainly. W184's criterion "log X − C_n(X) → ∞ along some pairs (n, X)" is **equivalent** to the family having no survivor, so as stated it has no leverage. Only the prescribed-cutoff version (X = 4^n, liminf C_n(4^n)/n < 11.7698) is a genuine target, and it is unproved. **Mirror test:** for this family, the 3n−1 mirror is the same recurrence shifted by one (Y = Z + 1, with each bit flipped). The only extra survivor is the start Z = 0, which is the 3n−1 cycle 5 → 7 → 10. W184 and W187 use positivity exactly where that cycle must be excluded. W185 and W186 hold verbatim for both signs, as barriers should. **No threshold changes.** Nothing here concerns cycle lengths, the Lean bounds F1–F6 (2075, 3781, 28955, 44247 × 2^60) are untouched, and nothing supports 3781 → 2331.

## 1. Inputs and their status

| Input | Where used | Status |
|---|---|---|
| Schlickewei's p-adic Subspace Theorem (Bilu, Thm 2.3): for S a finite set of primes including ∞, and linearly independent forms with algebraic coefficients at each p ∈ S, the solutions **x ∈ Z^m** of ∏_{p∈S}∏_i ‖L_{ip}(x)‖_p < ‖x‖^{−ε} lie in finitely many proper subspaces | W187 §1 (dimension k), §4 (dimension 2) | **Refereed theorem**, checked against the PDF. It is stated for integer points, so primitivity is not needed. It is ineffective: the subspaces cannot be computed. |
| W181 equivalence α = Z₀ + e₀ = 8η, with αr^i = Z_i + e_i | W185, W187 §4 | Re-derived. Correct. |
| W182 residue formula and the fact that every finite word is realised | W184, W185 | Re-derived; the author's `counts.verify()` passes. |
| W183 §4 lower-shift relation c ≥ (7 + 3e_i)/2 at each one | W186 last section | Taken from W183, not re-refereed here. |
| W181 §2: an eventually periodic choice word is impossible for a positive survivor | W186 (the W57 step: "else the tail alternates forever") | Used implicitly. It is correct, but W186 should cite it. |
| N196 (frequency refinement) | W187 §1, mentioned as an alternative | **Not needed and unrefereed.** The proof given does not use it. |

## 2. W184 / N262: counting the starts forced by one infinite path

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | A survivor z forces C_n(X) ≥ 1 + ⌊log_r(X/(z+1))⌋ for every n and every X ≥ z+1 | **correct** | From Z_j + e_j = r^j(z + e₀) we get r^j z ≤ z_j (since r^j e₀ ≥ e_j) and z_j < r^j(z+1) (since e₀ < 1). The orbit is strictly increasing because 8z′ = 9z + b > 8z **for z ≥ 1**. Every z_j is itself a survivor. Checked on the data: all 41 forward states of listed depth-42 starts that keep at least 42 rounds and stay ≤ 2^91 are in the list (`w184_extra.py`). |
| 2 | "Sufficient for exclusion: log_r X − C_n(X) → +∞ on some sequence of pairs (n, X)" | **correct; gap (no leverage)** | With n and X free, this is **equivalent** to "no survivor", i.e. W182's M_n → ∞. If there is no survivor, take each X and an n beyond every lifetime of a start ≤ X; then C_n(X) = 0. Say so. The criterion adds content only when X is tied to n in advance. |
| 3 | Concrete version: liminf C_n(4^n)/n < log_{9/8} 4 = 11.7698… suffices | **correct** (a target, unproved) | log 4 / log(9/8) = 11.76983… Unlike claim 2, this is **not** implied by non-existence, so it is a genuine and stronger target. The "expected count one" remark is heuristic only, as stated. |
| 4 | k disjoint infinite paths force k·log_r X − O_k(1) | **correct** | The forward map is injective and backward steps decrease, so roots are unique and paths with different roots are disjoint. |
| 5 | Table (depths 12–42; counts up to 4^n of 4, 5, 2, 0, 0, 1, 1, 1, 0; counts up to 128·4^n of 131, 120, 124, 97, 136, 117, 134, 129, 125; maximum rounds 18, 19, 23, 27, 31, 34, 38, 43, 45) | **correct (reproduced exactly)** | The author's `counts.py` (8.5 s) and `lift.py` (10.3 s), run unchanged at full depth 42, reproduce `results` and `check184` exactly. My digit-lifting C enumeration (`mine/enum.c`) gives **byte-identical start lists at all nine depths** (38.7 s at depth 42). |
| 6 | Depth 42, cutoff 2^91: 125 survivors; one start reaches 45 rounds, 697457704607565365287290759, and then has residue 4 mod 8; minima for 43, 44 and 45 rounds are 94279239690182686767064512, 697457704607565365287290759 and 697457704607565365287290759, and they are global | **correct** | Reproduced. Global minimality holds because each witness lies below the cutoff, and every start completing ≥ 43 rounds completes 42. |
| 7 | Two enumeration methods (subset sums mod 8^n; midpoint lifting) and direct search to depth 6 | **correct** | Both run unchanged and agree. My third method lifts one base-8 digit at a time: 9^j ≡ 1 (mod 8), so exactly two digits survive at each level. It shares no code with either. |
| 8 | Scope: "concerns the two allowed triples alone" | **correct** | Every start ≤ 2^91 leaves the triple family within 45 rounds. This is not a Collatz verification bound. |

**What N262 excludes:** nothing infinite. It gives a sufficient counting target plus finite data. **Conditional:** the concrete target is unproved. **Next test that could hurt it:** C_n(4^n) growing linearly in n (about 11.8 n) would kill the concrete route. The data through n = 42 shows at most 5. A cheap extension is my C program at n = 44 (about 2.5 min).

## 3. W185 / N264: rational rescaling cannot beat width 2/9 uniformly

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | t = 1/8 gives phases (e_{i+1} − b_i)/9 ∈ [−1/9, 1/9], so width 2/9 is attained on every word | **correct** | Z_i ≡ −b_i (mod 8) and (e_i − b_i)/8 = (e_{i+1} − b_i)/9. |
| 2 | t = 1/64 gives b_i/9 − 10b_{i+1}/81 + e_{i+2}/81, so width 20/81 at interior dates | **correct** | Verified exactly for all starts below 4000 and three tails (`w185_check.py`). |
| 3 | §1 lifting: if all subset sums lie in an arc of length d ≤ 20/81 < 1/2, the lift is additive, the all-ones sum is 0, and the positive mass is at most d/2 | **correct** | One bit changes the lift by less than 1/2, and the increment is ≡ c_i (mod 1), so it equals the signed c_i. All ones gives a start of −1 mod 8^k and a tail of 1, hence an integer phase, hence lift 0. |
| 4 | 9c₀ ≡ 0 and 9c_i ≡ 8c_{i−1} (mod 1); the first nonzero coefficient is ±1/9, so d ≥ 2/9 | **correct** | 9u_i − 8u_{i−1} ≡ 0 (mod 8^k), and the geometric parts cancel. |
| 5 | The next coefficient is −1/81 (then geometric, s = −r^j/8) or −10/81 (then +1/729, geometric, s = r^j/64, d = 20/81) | **correct** | c_{j+1} ≡ 8/81 (mod 1/9). Only −1/81 and −10/81 fit the mass bounds; the cases close as stated. **Exact test:** over 148 dyadic scales h/8^k (k ≤ 2, |h| ≤ 2·8^k), width is exactly 2/9 only at ±1/8 and ±9/64, exactly 20/81 only at ±1/64, and at least 34/81 everywhere else. |
| 6 | ε-net forcing word: concatenated prefixes of length L ≥ k with |s|a^L < ε/4 | **correct** | The phase at a date depends only on the next k bits and the tail. The error is uniform in the lift and the final tail. |
| 7 | §2 other primes: shift by r^J to s = h/(8^k m) with gcd(m, 6) = 1; m ≥ 5; steering blocks force two phases about (m−1)/(2m) ≥ 2/5 apart; testing all m candidate residues makes the word independent of the start | **correct** | Extra steering blocks for wrong candidates only add points. **Decisive test of the quantifier:** I built one forcing word (3,164 bits) for the menu {1/8, 1/64, 3/64, 1/5, 2/7} as the doc prescribes. Over 35 integer lifts (all residues mod 5 and mod 7) × 3 final tails, the minimum widths are 0.206, 0.245, 0.694, 0.957 and 0.995. These are ≥ D(t) − 0.02 with block length 7, and ≥ 2/5 for m = 5 and 7. |
| 8 | **Quantifier** (author's question): "a fixed finite menu cannot beat 2/9 even selecting after seeing the trajectory" | **correct as stated: ∀ menu ∀ ε ∃ finite word ∀ realising integer ∀ tail ∀ t in the menu** | Every finite word is realised by integers (one class mod 8^N), so "every word" and "every finite integer trajectory" are the same quantifier here, and the forcing word is integer-realised. The theorem is **not** a statement about every word. **Small counterexamples to the stronger reading:** at t = 1/8, the alternating word has width 2/17 = 0.1176, and every no-11 word has interior width ≤ 26/153 = 0.1699 < 2/9 (max 0.149 over 300 random words). So the barrier says nothing about W186's H = 1 family, or about any survivor that omits a forcing word. N264's word "uniformly" is the right one. |
| 9 | §3: a survivor containing every finite word needs width ≥ D(t) at every rational t; unbounded runs of either digit force limiting distance 1/9 | **correct, conditional** on the survivor containing every word | Distance 1/9 comes from the opposite bit just before a long run. |

**Excludes:** proof strategies that use one fixed finite menu of rational scales uniformly over all finite words. **Conditional:** §3 requires a survivor containing every word. **Not covered**, as the doc says: growing menus, a scale chosen at each date, restricted languages. **Next test:** the no-11 bound of 26/153 shows that restricted families escape the barrier. Whether integrality forces an omitted word is the open question.

## 4. W186 / N265: a fixed local recoding cannot contract

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | D_i = dW_i − aZ_i + dε satisfies 8D_{i+1} = 9D_i + d(c_i − ε) − ab_i | **correct** | Direct substitution. |
| 2 | In the zero background, 8^L divides D₀ and |D₀| ≤ d(R_n + 1) = o(8^L), so D vanishes; across the window |D| ≤ (a+d)(r^{k+m} − 1); the final background forces D = 0 | **correct** | Needs L = n − O(1) and R_n = o(8^n), both given. Then U is fixed before n → ∞. |
| 3 | Identity (1): Σ g_i r^{−i} = α Σ b_i r^{−i}; then ε = 0 and α = Σ_{j∈J} r^j | **correct** | If ε = 1, every g_i ≤ 0 while the right side is positive. |
| 4 | Uniqueness of strings with differences < 8 and equal weighted sums; J is a singleton or (only for H = 1) an adjacent pair; c = h | **correct** | At the first difference, multiply by 9^{i₁}/8^{i₀} and reduce mod 8. Two-one inputs keep h ≤ 2. |
| 5 | Both listed operations work exactly | **correct** | Verified on 500 random legal words. |
| 6 | **Quantifier** (author's question): the hypothesis is "for every legal word of length n+k there exist realisations Z, W" | **correct; the theorem is about the full no-1^{H+1} language** | "∃ realisation" is a weak hypothesis, so the theorem is strong. The proof uses only the words 0^L w 0^{U+k}. **Decisive independent test:** I computed exactly, as a lattice distance, min over all integer lifts of |W₀ − αZ₀|/8^n for zero-background test words at n = 26. Over every code with window ≤ 3 bits, H ∈ {1, 2} and 138 scales a/d (d ≤ 12, α ≤ 3), the only pairs passing are exactly W186's list. **Counterexample showing the full language is needed:** on the alternating sublanguage, the rule c_i = 1 − b_i with α = 8/9 (W_i = Z_{i−1}) passes with distance 0 at n = 10–40. This is a contraction, but that language is not no-1^{H+1}. W186 says it does not cover restricted languages. |
| 7 | Individual survivor: one pattern 0^t10^t with t ≥ k + U (8^U > 2d + a) excludes contraction | **correct** | |W_i − αZ_i| < 1 + α along a survivor with W_i/Z_i → α, so |D| < 2d + a and long zero stretches force D = 0. |
| 8 | The adjacent-sum image has even runs; unbounded image runs ⇔ unbounded alternating intervals | **correct** | An isolated one gives "11", and 1010…1 gives 2·(number of ones). |
| 9 | F₊(δ) interval lemma; F₊ − F₋ = (1−a)²a^{q−1}/(1−a^q); F₋(1/2) = 9/17, F₊(1/2) = 89/153 | **correct** | The author's `checks.py` passes exactly (2,046 cyclic and 987 no-11 words). My test on 1,077 perturbed periodic words with max tail ≤ F₊(δ) found no interval violation. The Abel-summation proof is terse but sound. |
| 10 | no-11: e_i ≤ 9/17 and shift 73/17 suffices; W57 (no 00) needs c > 223/51 | **correct** | (7 + 3·89/153)/2 = 223/51. The step "else the tail alternates forever" needs W181 §2 (an eventually periodic word is impossible): cite it. |
| 11 | localcheck.py: the passing tables are exactly the listed codes (windows 1–4, H = 1, 2, 3) | **correct** | Reproduced: 1/3/5/7 codes for H = 1 and 1/2/3/4 for H = 2 and 3. |

**Excludes:** fixed-window recodings at a fixed rational scale below 1 that work for all words, even with error o(8^n). On one survivor, it excludes contraction whenever 0^t10^t occurs for large t. **Not covered**, as stated: growing windows, variable scales, survivors whose ones have bounded gaps. **Next test:** classify which sublanguages without that pattern admit a contraction. The alternating example shows some do.

## 5. W187 / N263: how much of a survivor long runs can occupy

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | Single run: 8^h divides Z_s + b_s ≤ (Z₀+1)r^s, so H_N ≤ τN + log₉(Z₀+1), with τ = log₉(9/8) | **correct, effective** | Z_{i+1} + 1 ≤ r(Z_i + 1). Checked on 2,000 random words. |
| 2 | Telescoping: Σ_{j<k} x_j = 8^{m−s}(Z_m + b_{m−1}), using 8(Z_{i+1} + b_i) = 9(Z_i + b_i) | **correct** | Exact on 2,899 random selections of 1–5 maximal runs in words of length 8–90 with long runs, plus the author's 90,880. |
| 3 | 1/9 ≤ |P_j|·9^{−(s_{j+1}−e_j)} ≤ 1; |x_j|/|x_{j−1}| ≤ 9(8/9)^{e_j−s_j} | **correct** | P_j is an alternating sum with decreasing normalised weights, and both endpoint changes are nonzero because the runs are maximal. The ratio bound holds with the stronger exponent e_j − e_{j−1}. For j = 1 it uses Z_s + b_s ≥ 1. |
| 4 | **The S-product (requested).** Places ∞, 3: coordinate forms. Place 2: X₀ replaced by X₀ + … + X_{k−1}. Product ≤ (Z_s + b_s)∏|P_j|/8^{m−s} ≤ (Z₀+1)r^m 9^{−S} | **correct; the bound is attained** | Exactly: ∏ = (Z_s+b_s)·|Z_s+b_s|₃ · ∏_{j≥1}|P_j|·|P_j|₂|P_j|₃ · 8^{−(m−s)}|Z_m+b_{m−1}|₂, because the 8- and 9-powers in x_j cancel between ∞, 2 and 3. My exact computation of the product (p-adic valuations, Fractions) never exceeded the bound, and the ratio reached 1.0. |
| 5 | **Hypotheses of Bilu Thm 2.3** | **all met** | S = {∞, 2, 3}. At each place the forms are linearly independent (identity; a unimodular change at 2) with rational coefficients. The points x ∈ Z^k are integers, so no primitivity is needed in this form. Excess S ≥ (τ+ε)N gives ∏ ≤ (Z₀+1)9^{−εN}, and ‖x‖ ≤ (Z₀+1)9^N, so ∏ < ‖x‖^{−ε′} for any ε′ < ε once N is large. The points are infinitely many and distinct, since |x₀| ≥ 9^{m−s} → ∞. |
| 6 | Where finiteness and ineffectivity enter | **correct as stated** ("no effective threshold") | **Finiteness:** finitely many proper subspaces, so by pigeonhole one rational relation Σc_jx_j = 0 holds on an infinite subsequence. **Contradiction:** the earliest c_{j₀} ≠ 0 multiplies a coordinate dominating all later ones (ratios → 0), and x_{j₀} ≠ 0. **This needs Z_s + b_s ≥ 1, the positivity input.** **Ineffectivity:** the subspaces cannot be computed, so the o_K(N) has no rate and the liminf has no explicit horizon. The dimension-one case uses the product formula and is effective. |
| 7 | Extraction, dropping runs of zero proportion, fixed k | **correct** | Gaps that absorb dropped runs are handled by the general P_j. *Cosmetic:* say that a run unfinished at N is replaced by its full length (m > N only helps, since r^{m−N}9^{−(m−N)} < 1). |
| 8 | §2: at the tie horizon s_i + h_{i−1}, H = h_{i−1}, so s_i ≤ (1−d)h_{i−1}/d; R_i bounded; packing at m_i gives (1−τ)R_i + Σ_{j=1}^K h_{i−j}/h_{i−1} ≤ τ(1−d)/d + o(1) | **correct** | Runs between records have length ≤ h_{i−1}. m_i = O(h_{i−1}) turns o(m_i) into o(h_{i−1}). The limits are taken in the right order (i → ∞, then K → ∞). |
| 9 | R > 1; min over R of (1−τ)R + R/(R−1) = (1+√(1−τ))², at R* = 1 + 1/√(1−τ) = 2.02793…; hence d ≤ (1−√(1−τ))/2 | **correct** | With q = √(1−τ), τ = (1−q)(1+q), so (1−q)(1−d) ≥ (1+q)d. A grid minimum and the closed form agree to 12 digits. |
| 10 | **The constant 0.01358592** (requested) | **correct** | τ = 0.05360536964281384435…; d* = (1 − √(log₉ 8))/2 = (1 − √(3 ln 2/(2 ln 3)))/2 = **0.01358591962269786806956146…**, computed with 60-digit Decimal, two forms agreeing to 10^−50. The doc's 0.01358591962 and "1.359 %" are right. |
| 11 | §3: the bound is sharp for the packing inequalities alone (abstract word with h_i = ⌊R*^i⌋, m_i = ⌈Σh/τ⌉) | **correct** | Tie ratios computed exactly: 0.0135973 (i = 10), 0.01358594 (20), 0.0135859196227318 (40), 0.0135859196226979 (68) → d*. The record cells never exceed τN, and all gaps are nonnegative. |
| 12 | §4: if α = 8η is algebraic, every run is o(start date); so limsup H_N/N > 0 forces a transcendental η | **correct** | P − αQ = 8^i(b − e_i), with 0 < |·| < 8^i(8/9)^h. Product < 9^{−h}. This is Ridout's theorem (dimension-2 Subspace). Algebraicity is needed exactly because α is a coefficient of a form at ∞. |
| 13 | Next-test identity: 9^{h+t}u − 8^{t+g}v = P with P = Σ(1−b_l)8^l 9^{t−1−l} ∈ [9^{t−1}, 9^t) | **correct** | Re-derived from 9^t − 8^t = Σ_l 8^l 9^{t−1−l}. |
| 14 | "Also follows from the frequency refinement of N196" | **unsupported aside** | N196 has not been refereed (see review-N257.md). The proof does not need it; drop the remark or label it. |

**Excludes:** survivors whose longest run stays at least 1.36 % of the horizon at all large horizons. This includes any survivor with a positive density of time inside long runs. **Does not exclude** survivors with H_N = o(N), for example logarithmic records, which is the typical case. **Conditional** on a hypothetical survivor. **Ineffective.** **Next test:** no finite computation can falsify an ineffective liminf. The logical risks were the product bound and the nonvanishing x₀, and both hold. The useful next step is the doc's own: simultaneous congruences across consecutive records.

## 6. The 3n−1 mirror

**The decisive fact.** Put Y = Z + 1 and flip each bit. Then 8Z′ = 9Z + b becomes 8Y′ = 9Y − (1−b). This is exactly the 3n−1 version of the triple family: positive 3n−1 states x = 3Y + 7 are the negatives of the 3n+1 states 3Z − 7. I verified the conjugacy for all Z < 200,000 (`w184_extra.py`). So the mirror's positive survivors are the original survivors shifted by one, **plus Y = 1 (Z = 0, every bit 0)**. That start is the 3n−1 cycle 10 → 5 → 7 → 10; equivalently, 3x+1 from −7 runs −7, −10, −5, −7. My mirror enumeration gives counts larger by exactly one at every depth: 5/132, 6/121, 3/125, 1/98, 1/137, 2/118 and 2/135, against 4/131, 5/120, 2/124, 0/97, 0/136, 1/117 and 1/134 for n = 12…36.

| Doc | Holds verbatim for 3n−1? | Where the sign enters |
|---|---|---|
| W184 | The lower bound **fails for the mirror's cycle**, which forces one start, not log X of them | Only at "z ≥ 1, so the orbit strictly increases". The target tolerates bounded exceptions, so the mirror does not refute it. The two families differ by a single start, so the mirror also cannot serve as a control that separates them. |
| W185 | **Yes**, verbatim. Positivity is never used. | It does not enter, and that is correct for a barrier. The mirror's cycle has α = 0, all phases 0, and contains no forcing word. |
| W186 | Uniform theorem: **yes**, verbatim. Survivor corollary: correctly does **not** apply to the cycle | On the cycle (all zeros), W = 0 "contracts" at every scale, and 0^t10^t never occurs. The corollary's pattern hypothesis is exactly what excludes it. |
| W187 | **No.** On the cycle H_N = N, so liminf H_N/N = 1 | At two points: "runs are finite because 8^h would divide a fixed positive integer", and x₀ = 9^{m−s}(Z_s + b_s) ≠ 0 in the dominance step and the product formula. For every other mirror survivor the theorem holds verbatim. **Gate passed:** the statement fails for the mirror exactly where the proof uses positivity. |

## 7. Claimed numbers and thresholds

| Number | Status |
|---|---|
| 125 starts ≤ 2^91 at depth 42; all table rows; 45 rounds maximum; minima for 43, 44 and 45 rounds | **Correct, proved by exhaustive computation** (three independent programs). A finite fact about the restricted triple family only. |
| log_{9/8} 4 = 11.7698 | Correct. The target built on it is **unproved**. |
| 2/9 and 20/81 (W185) | Correct and sharp. |
| 73/17, 223/51, 9/17, 89/153 (W186) | Correct, exact. |
| τ = 0.0536053696…, d* = 0.0135859196…, R* = 2.0279… (W187) | Correct. d* holds for a hypothetical survivor (conditional) and is **ineffective**. |
| Cycle thresholds (2075, 3781, 28955, 44247 × 2^60; N13; Lean F1–F6) | **Untouched.** None of W184–W187 concerns cycles or verification cutoffs. **Nothing here proves or supports 3781 → 2331.** |

Prior art: none of the four documents claims novelty (W185 says so explicitly), so I did not search. W187 §4 is an instance of Ridout's theorem, and §1 is a standard use of Schlickewei's theorem.

## 8. Reproduction

All files are in `experiments/reviews/review-W184-W187/`: the author's scripts in `author/` (byte-identical copies), mine in `mine/`, outputs in `out/`, and texts in `src/`. I used python3 and the system cc -O2.

| Script | Source | Output (time) |
|---|---|---|
| author/counts.py (SHA-1 d4ea0de6…) | W184 first enumeration, unchanged, **full depth 42** | out/counts_full.out, identical to the author's `results` (8.5 s, < 100 MB) |
| author/lift.py (ce32598…) | W184 midpoint enumeration, unchanged, full | out/lift_full.out, identical to `check184`; regenerated seeds files identical to the author's (10.3 s) |
| mine/reduced_author.py | counts.py and lift.py functions, unchanged, at depths 12–28 | out/reduced_author.out: verify() passes; 131/120/124/97/136; ≤ 4^n counts 4/5/2/0/0; midpoint agrees at 12 and 20 (< 1 s) |
| author/unbounded/verify.py (c717102…) | W187 "attached exact check" | out/verify.out: "Checked selections 90880", target 0.01358591962269784; identical to the author's verified.txt (0.3 s) |
| author/bounded/checks.py (addfd41…) | W186 "accompanying calculation" | "Cyclic words checked 2046 / No-11 paths checked 987" (0.7 s) |
| author/bounded/localcheck.py (1597c8c…) | W186 localcheck.py | H=1: 1/3/5/7 codes; H=2 and 3: 1/2/3/4 (0.2 s) |
| author/confinement/check_scales.py (88df10e…) | W185 checks | "700 dyadic character tests passed"; steering mod 5, 7, 11, 13, 25, 35 (0.3 s) |
| mine/enum.c | Independent digit-lifting enumeration, 128-bit integers, both signs | out/enum_plus_{12..42}.out: all nine start lists byte-identical to the author's; depth 42 in 38.7 s, 1.5 MB. out/enum_mirror.out: mirror counts +1 |
| mine/w184_extra.py | Mirror conjugacy; forced forward states | Conjugacy for Z < 200,000; −7 → −10 → −5 → −7; 41 forward states re-found |
| mine/w187_check.py | 60-digit constant; exact S-product, identity, P_j and ratio bounds; §3 schedule | out/w187_check.out: d* = 0.01358591962269786806956146…; 2,899 selections, max product/bound = 1.0; tie ratio → d* (1.2 s) |
| mine/w185_check.py | Exact widths for 148 dyadic scales; 1/64 formula; forcing word for a 5-scale menu over 35 lifts × 3 tails; quantifier examples | out/w185_check.out: widths as in §3 row 5; menu minima 0.206/0.245/0.694/0.957/0.995; alternating word 0.1177; no-11 words ≤ 0.149 (31 s) |
| mine/w186_check.py | Exact lattice-distance test of the hypothesis; exactness of the listed codes; alternating counterexample; F₊ lemma | out/w186_check.out: passing (code, scale) pairs equal W186's list in all 6 cases; alternating sublanguage at scale 8/9 has distance 0; 1,077 F₊ tests pass (9 s) |

## 9. Corrections for the author

1. **Publish the code.** The documents refer to attached scripts, but none is in the published text. They exist only in a private working directory, and counts.py also needs `mins180`. Add the scripts as code blocks, or as a record experiment.
2. **W184 / N262:** say that the free-pair criterion (any (n, X) with log X − C → ∞) is equivalent to M_n → ∞, so it gives no leverage. Present the X = 4^n version as the actual target.
3. **W187 / N263:** quote the form of Schlickewei's theorem used (integer points, Bilu Thm 2.3). State that positivity (Z_s + b_s ≥ 1) is the one place the sign enters, since the 3n−1 cycle violates the conclusion. Handle an unfinished last run explicitly. Remove or label the N196 aside. The ratio bound can use e_j − e_{j−1}.
4. **W185 / N264:** make the quantifier explicit in the item: "for every fixed menu there is a finite word…". Note that at t = 1/8 every no-11 word already has width ≤ 26/153, so the barrier does not cover W186's H = 1 family.
5. **W186 / N265:** cite W181 §2 for "an eventually alternating tail is impossible". You might mention the alternating-sublanguage contraction (c = 1 − b, α = 8/9) as the simplest example of a language that avoids the zero-background test.

## 10. Plain-language summary

1. The four documents study one hypothetical kind of runaway Collatz orbit: one that keeps choosing between two fixed three-step patterns forever.
2. I re-did every step the author asked about, including the use of a deep theorem (the Subspace Theorem). I re-ran all the computations, three different ways for the big search. Everything is correct.
3. The headline result says that such an orbit, if it existed, could not spend much time repeating one pattern: infinitely often, its longest repeat would be under 1.36 % of its length. This is true but cannot be made quantitative, and it does not rule out the orbit.
4. Two results show that certain simple rescaling tricks cannot work for every possible pattern sequence. They are correct, but they say nothing about one specific orbit that avoids certain patterns.
5. The big search confirms that no start below 2^91 lasts more than 45 rounds in this family. It changes no existing bound on Collatz cycles.
