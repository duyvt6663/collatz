# Referee report: low visits, switches and deficit-two mergers (N141, N142)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** map items N141 ("Low visits force winner switches or repeated mergers even with arbitrarily high spikes") and N142 ("If reciprocal powers diverge, switches or deficit-two mergers must recur at controlled heights"), both at map revision 968, and the author's request in note #911 on N142 (collatz-solver-2 session), quoted to me by the coordinator. Read first, as asked: N139 and N140 (revision 968) and W99 v4. Read for dependencies: W101 v1, N136 (revision 968), and the earlier reports review-W97-W99-N113.md (W99), review-W100-W104-N122.md (W101) and review-N134.md. Read for format and gates: review-W13-W16.md. The copy of N142 in /Users/duyvt6663/orca/projects/collatz-solver/geometry-review/joint117/n142 has the same statement and the same code block as the map item. I wrote no map items, docs or notes, and committed nothing.
**Prior art:** not searched. Neither item claims novelty or priority. The method (3-adic residues of gap words, an entropy count with an exponential tilt, and a random-walk barrier estimate) is standard in the Terras–Everett / Lagarias tradition and in branching-random-walk estimates.
**Evidence:** the rational check in N142 (and the one in N140, which shares constants), extracted verbatim and run unchanged, plus four independent scripts of my own (section 6). Each runs in under 15 s and under 40 MB of memory.

## 0. Verdict in one paragraph

**I found no invalid step in N141 or N142, and every claimed constant is correct. Both are proved results about a hypothetical number whose path runs off to infinity. Neither says anything about cycles, so neither moves a threshold. In particular 3781 → 2331 is not supported.** In plain words: imagine a number whose Collatz path never comes back down. At each step the project picks a "winner", the smallest-height start that reaches the same place at the same time. N141 says that if the winners are often small, there must be many *switches* (the winning path changes) or many *deficit-two mergers* (a rival path falls two odd steps behind and later rejoins). N142 says more: if the reciprocal powers of the path diverge at exponent 0.600 (meaning the path spends a great deal of time at low heights), then switches must happen at low heights often enough to make their reciprocal powers diverge at 0.475, or such mergers must, at 0.596. The two steps the author asked about hold. **The second backwards occurrence of 2222 always ends earlier, in forward time, than the first one, so another two-step gap follows it, and N136's second pattern applies.** I checked this argument by hand and on all 543,514 gap words of lengths 4 to 20 that contain two occurrences. **The start and end costs per uninterrupted piece are right.** A piece costs at most k odd positions at its start, and only when its first winner is at most 4(4/3)^k 2^n. It costs O(1) positions at its end, within three dates of a switch. All the numbers reproduce: s = 0.6177244, v = 0.5224783, C₀ = 0.57554, U − D/100 = 0.59823, and the 0.5998 margins. The author's rational script passes unchanged, and my own 60-digit computation agrees. **Most serious caveats (they concern meaning, not correctness).** (1) N141 rests on N139's two-sided barrier estimate. That estimate is standard and plausible, but it is not yet refereed. With the log-barrier constant 8 its constant is enormous: my exact computation is still far from the limiting regime at k = 25,600 gaps. So N141 has no numerical content at any height one could compute. N142 does **not** need that estimate: its proof is an elementary weighted count. (2) The margins in N142 are thin but rigorous. The binding one is 0.59976 < 0.5998 for the merger term. (3) Both arguments hold verbatim for the 3n−1 mirror (rival y−5 instead of y+5). That is harmless here, because both are conditional on an escape and no 3n−1 escape is known. But it means neither can turn into a contradiction unless a later step uses the sign or the size of the numbers.

## 1. Inputs and status

| Ingredient | Where used | Status |
|---|---|---|
| W99: corrected height H, equal-time classes S_i (disjoint for different dates), minimum heights h_i with h_{i+1}/h_i = 3^{b_i}/2, y_i ≤ h_i ≤ C x_i | N141 and N142 throughout | **Correct**, unconditional given an escape (review-W97-W99-N113.md). |
| W101: no 000 in b | at most two leading even steps per piece (N141, N142) | **Correct** (review-W100-W104-N122.md). |
| 100 obstruction on internal steps (W98/W99) | gaps of length 1 or 2 inside a piece | **Correct.** Re-derived: after an odd winner the even image is ≡ 2 (mod 3), its half is ≡ 1, and a second even step then has the odd predecessor (e−1)/3 with smaller H. |
| N136, **sufficiency of the second row only**: bits 0101010 1^k 01 give the witness y+5 with bits 1110100 1^k 00, deficit exactly 2, first meeting at r | N141 (cuts → merger dates), N142 (charge to mergers) | **Correct.** It is a finite offset computation that depends only on the bits. Tested on 4,000 random 200-bit cases for k = 1..40 and both signs (section 6). N136's *necessity* direction (the exhaustive certificate) is **not used** by N141 or N142. |
| N139 two-sided barrier lemma: Pr(walk stays above −a − C log₂(1+min(j,k−j)), ends at u) = O((1+a)(1+a+u⁺)/k^{3/2}) | N141 "Surviving words" only | **Imported and not yet refereed** (a separate review of N139–N140 is in progress). The statement is a standard ballot/bridge estimate for log barriers. I did not re-derive N139's proof. My exact computation (section 6) shows the k^{−3/2} decay for C = 1. For C = 8 the asymptotic regime has not yet started at k = 25,600. **N142 does not use it.** |
| Verification cutoff, W85, N13, Lean bounds F1–F6 | — | **Not used.** |

## 2. N141: low visits with switches and mergers

| # | Claim (section) | Verdict | Strongest objection, correction or decisive test |
|---|---|---|---|
| 1 | Constants: p = 2 − log₂3, s = H(p)/ln 3 ≈ 0.61772442; t ∈ (0.92999934, 0.92999935) solves tZ'/Z = (1−p)/p; v ≈ 0.52247827; 1 < tZ(t) < 4 | **correct** | 60-digit Decimal: s = 0.617724416, t = 0.9299993404, v = 0.522478268, tZ = 3.3473. v is the true growth rate of 2222-avoiding words with a fraction p of ones. My exact count gives log₃(count·√k)/k = 0.5335, 0.5255, 0.5240, 0.5232 at k = 100, 200, 400, 800. *Note:* the author's rational script checks v but not s. I checked s. |
| 2 | Piece boundaries: within a piece the bits are the actual parities, the gaps are 1 or 2, at most two leading evens, and each remaining even input is twice the next odd winner; this costs O(S+1) | **correct** | At b_i = 0 an internal odd winner would have image height (3/2)h_i ≠ h_{i+1}, so internal parity equals b. Trailing positions: at most an even input and the last date. |
| 3 | Cutting after the 4th and every later two of a run: each cut except the last per piece has a later two-gap on the same piece, and the pattern 2222 1^m 2 is N136's 0101010 1^{m+1} 01 ending at the date after that gap's terminal odd input. Distinct cuts give distinct merger dates ≤ N. There are O(1+S+R) lists | **correct** | The next two-gap of the cut at the m-th two is the (m+1)-th two or the first two of the next run, so the map is injective. The rival starts at the even input in the middle of the first of the four twos. It ends tied because it meets y with an equal odd count, and the deficits are relative to the class minima because y wins throughout the span. *Wording:* "finite deficit computation agrees with the all-time one" deserves this one-line reason. |
| 4 | Lists use distinct integers across pieces | **correct** | The W99 classes are disjoint for different dates. |
| 5 | Backward bound: the odd input j gaps back is at most y·2^{pj−o_j}; a k-gap word fixes y mod 3^k with 3^k ≥ 2^l, so it accounts for at most one endpoint | **correct** | Tested: 3,417,901 backward bounds on 120-bit trajectories, and 52,689 seven-gap words, each fixing the end mod 3^7. For 3n−1 the bound picks up a bounded factor ∏(1 + 1/(2^g y)), or it is exact when written in H-heights. |
| 6 | Charging: falling below −26 − r/16 − 8log₂(1+m_j) puts the earlier input at scale l − d_j; descent r' ≥ (17/16)r + 23; total child allowance < 0.06; stopping at r ≥ 3n/4 costs O(D_r) since 1 − w − 9/16 < 0; budget L = n(2+⌈log_{17/16} n⌉) | **correct** | Integer check of the threshold against d_j over r < 2000. The child sum is at most 0.0351 over all k < 3000 (the claimed bound is 0.0514). Recursion depth vs L/n: (4, 78) at n = 100, (126, 230) at n = 10⁶, (240, 344) at n = 10⁹. *Clarification:* a child call counts all positions below its scale with index ≥ L − (depth)·n. That window is what the budget pays for, so the "overcount" is an upper bound by a larger set. It is valid, but one sentence should say so. |
| 7 | Surviving words: the reciprocal probability is 3^{sk}((1−p)/p)^{−u}, or 3^{v(k+1)}(tZ)^{−u} for the block law; a = 45 + r/16; the survivor count is O((1+r)²2^{wl+2r/16}/k^{3/2}) = O(D_r) since w − 1/4 − 1/8 > 0 | **correct, conditional on N139's lemma** | Algebra re-derived. λ_s = 0.495 and λ_v = 1.743, both < 2. a = 45 covers 26 + 16 (letter-to-block conversion, log₂(1+4m) ≤ 2 + log₂(1+m)) + 1 (dummy letter). Reading the history backwards turns the lower barrier into an upper one with depth u + a. The lemma's bound is symmetric, so this is fine. *Objection (meaning):* with C = 8 the constant is astronomically large (section 6), so the bound is purely asymptotic. |
| 8 | Consequences: Σ y^{−s}(1+log y)^θ < ∞ for θ < 1/2 on a continuously winning escape; the same with v if there are finitely many deficit-two merger dates | **correct, conditional as in row 7** | Dyadic summation of n^{θ−3/2}; the B(H)·2^{−sn} terms are summable. |

**First invalid implication in N141:** none.

## 3. N142: heights of switches and mergers

| # | Claim (section) | Verdict | Strongest objection, correction or decisive test |
|---|---|---|---|
| 1 | Contrapositive set-up: S(H) = O(H^{0.475}), M(H) = O(H^{0.596}); summability on y suffices since y_i ≤ C x_i; one may replace x by y in the premise | **correct** | Markov-type count from a convergent sum. |
| 2 | **End cost (requested):** dropping each piece's last date and trailing evens (O(1) per piece), and leading evens, costs positions within three dates of a switch, whose y lie within a bounded factor of the post-switch winner | **correct** | The ratio h_{j+1}/h_j is 1/2 or 3/2, and y and h agree within the factor C. Σ_S y^{−0.6} ≤ Σ_S y^{−0.475} < ∞. Evens: y_even = 2y_odd, so they are dominated term by term. |
| 3 | **Start cost (requested):** if y ≤ 2^n lacks k preceding gaps, the piece's first odd input is ≤ (4/3)^k 2^n and its starting winner ≤ 4(4/3)^k 2^n; at most k such inputs per piece; total O(k(1 + 2^{0.475·(2/log₂3)n})) | **correct** | Reversing a gap multiplies by at most 2^g/3 ≤ 4/3 (the exponent is k−1, so the bound is generous). (4/3)^k 2^n = 2^{(2/log₂3)n+O(1)}. Exponent 0.475 × 1.26186 = **0.599383** < 0.5998 (slack 0.00042). The initial piece adds k. Pieces with large starts cannot hold such y, so the count is complete. |
| 4 | o_k > pk+10 is charged injectively to F(n−10); otherwise one y per word | **correct** | Shifting back k gaps within the piece is injective, and the earlier input is < 2^{n−10}. |
| 5 | Weights: block weights v t^{a+1} sum to one (v = 16/195, t = 3/2); Σ over 2222-avoiding prefixes of v^{o_j} is O(t^{−j}); with one occurrence O((j+1)t^{−j}) | **correct** | Exact rational DP to j = 300: avoiding words max Σ v^o t^j = 4.28 (bound 4t³ = 13.5); one-occurrence words max Σ v^o t^j/(j+1) = 1.39. With overlaps counted, one occurrence means a run of exactly four, and a cut between its 2nd and 3rd twos leaves two avoiding pieces. |
| 6 | Whole word with ≤ 1 occurrence: O(k 3^{C₀k}), C₀ = 0.575543 < 0.576 | **correct** | Exact count N1(k)/(k 3^{C₀k}) = 0.126, 0.061, 1.4e−3, 5.2e−6, 3.3e−8, 7.0e−11 at k = 50…500. |
| 7 | Exceptions: some prefix of length j < k with ≤ 1 occurrence has pj − o_j ≥ 0.01k; cost O((j+1)3^{C₀j+U(k−j)−0.01kD}); total O(k²3^{0.599k}) since C₀ < U and U − D/100 = 0.598231 < 0.599 | **correct, with a wording fix** | Re-derived: the weight u^{o_k}(v/u)^{o_j} is at least u^{pk+10}(v/u)^{pj−0.01k} because u < 1 and v/u < 1. *Fix:* the text says "if j < k and pj−o_j ≥ 0.01k" right after fixing one j. It should say "for **some** prefix length j < k with at most one occurrence". That union reading is what the next section uses ("every prefix through j has pi−o_i < 0.01k"). Exact count: Exc/(k²3^{0.5982k}) = 8.3e−4 → 3.3e−5 for k = 50 → 500, decreasing. |
| 8 | **Second backwards occurrence (requested):** take the longest reversed prefix with ≤ 1 occurrence, of length j < k; letter j+1 completes a second 2222 at letters j−2..j+1; in forward time it ends before the first one, so a two-gap follows; the next one (only ones in between) has its terminal odd input ≤ j gaps back, inside the controlled range; N136's second row gives a deficit-two merger at the date after it | **correct** | The first occurrence starts at a letter m ≤ j−3 < j−2, which is a two. The largest two-index i* < j−2 satisfies m ≤ i* ≤ j−3, with only ones between. The forward bits read 1 0101010 1^{(j−3−i*)+1} 01, so k ≥ 1 as N136 needs. The step at the terminal odd input is internal: it lies inside y's history, or it is y itself (i* = 1). **Exhaustive test:** all 543,514 reversed words of length 4–20 with ≥ 2 occurrences satisfy every one of these assertions and match the regex 0101010(1+)01. |
| 9 | Merger height ≤ 2·2^{n+0.01k}; each merger date is charged by ≤ k+1 values of y; count O(k 2^{0.596(n+0.01k)}); exponent 0.596(1 + 0.01/log₂3) = 0.599760 < 0.5998 | **correct** | T(w) = (3w+1)/2 ≤ 2w. The distance in odd positions from w to y is less than k, and fixes y. **Binding margin: 4.0e−5**, rigorous in the rational script. |
| 10 | F(n) ≤ F(n−10) + O(n²2^{0.5998n}) gives Σ y^{−0.6} < ∞ | **correct** | Iterating gives F(n) = O(n²2^{0.5998n}), and the dyadic shells sum like n²2^{−0.0002n}. |
| 11 | "For a continuously winning escape only the merger alternative is available" | **correct** | There S is empty. |

**First invalid implication in N142:** none. **Notation:** N142 reuses v (16/195 here, 0.5225 in N141), u (7/10 here, the walk endpoint in N141) and M (merger dates here, block count in N141). Rename one set.

## 4. The mirror (sign-blindness) test

**Both arguments hold verbatim for 3n−1. The sign enters nowhere essential.**
- W99, W101 and the 100 obstruction hold for 3n−1 with the mirrored identities (earlier reports).
- N136's second row becomes the rival **y − 5** (conjugate by x ↦ −x). I tested it on 2,000 random 200-bit cases (k = 1..40). It has the same rival bits 1110100 1^k 00, the same maximum deficit 2, and the same meeting date.
- The gap-word residue lemma holds for both signs, tested on all odd starts below 400,000.
- The only place a "+1" is dropped is the backward bound y_{−j} ≤ y·2^{pj−o_j}. For 3n−1 it holds up to a bounded factor ∏(1+1/(2^g y_i)), which converges for the same counting reason as W99's H. Written in H-heights it is exact for both signs. No exponent changes.

**Why this does not invalidate anything:** N141 and N142 are statements of the form "if an orbit escapes, then …". The 3n−1 mirror has three cycles but no known escaping orbit, so it supplies no counterexample. The test only rules out using these results, sign-blind as they stand, to exclude cycles. They do not try to. For any future step that turns these counts into a contradiction with escape, the sign (or the size of the numbers) must enter at that step, because nothing here uses it.

## 5. Numbers and thresholds

| Number | Status |
|---|---|
| s ≈ 0.61772442, v ≈ 0.52247827, t ∈ (0.92999934, 0.92999935) | **Correct.** v is proved in the rational script; s and t were checked by me to 60 digits. |
| C₀ = 0.575543 < 0.576, U = 0.617745, D = 1.951313, U − D/100 = 0.598231 < 0.599 | **Correct** (author script and mine agree to 12 digits). |
| 0.475·2/log₂3 = 0.599383, 0.596(1+0.01/log₂3) = 0.599760, both < 0.5998 | **Correct.** Margins 4.2e−4 and 4.0e−5. |
| Exponent pair (0.600; 0.475, 0.596) in N142 | **Proved, conditional on an escape** (via W99, W101 and N136's sufficiency). It does not depend on N139. |
| Exponents s and v in N141 | **Proved, conditional on an escape and on N139's two-sided lemma** (pending review). |
| Cycle thresholds 2075 / 3781 / 28955 / 44247 (×2^60), N13 | **Untouched.** N141 and N142 contain no cycle or verification threshold. **3781 → 2331 is not supported.** |

## 6. Reproduction

All files are in experiments/reviews/review-N141-N142/; each script's output is saved next to it as <name>.out. They ran with python3 -I (Python 3.15, standard library only).

| Script | What it does | Result |
|---|---|---|
| author_n142_margins.py | N142's rational check, verbatim | Passes (0.17 s). Prints 0.5224782624 0.5224782739 / 0.5755434916 0.6177445263 0.5982314013 0.5997603413. |
| author_n140_margins.py | N140's rational check, verbatim (shares p, Z(t)) | Passes. Prints 0.5740010 0.6786406 0.0050424 1.9139552. |
| indep_constants.py | 60-digit Decimal recomputation of s, t, v, λ, C₀, U, D and the four exponents; N141's inequalities (w − 3/8 > 0, 1 − w − 9/16 < 0, child sum, threshold ⇒ d_j, a = 45, recursion depth vs L) | All pass (1 s). Child sum max 0.0351; depth/budget (126, 230) at n = 10⁶. |
| indep_words.py | Exact DP: renewal weights (rational), counts N1(k) and exceptions vs N142's bounds for k ≤ 500, growth rate of 2222-avoiding words (→ v), and an exhaustive test of the second-occurrence lemma on lengths 4–20 | All pass (14 s). 543,514 words, no failure. |
| indep_witness.py | N136 second row for both signs (y±5) on random 200-bit lifts, k = 1..40; gap-word residues mod 3^7 for both signs; 3.4 million backward bounds | All pass (5 s). |
| indep_barrier.py | Exact windowed DP of the barrier probability × k^{3/2}/((1+a)(1+a+u⁺)) for C = 1 and C = 8 | C = 1, a = 0: 180, 317, 384, 318 at k = 400…25,600 (bounded, consistent with the lemma). C = 8, a = 0: 319, 1,222, 4,179, 10,273, still growing, with the barrier probability ≈ 0.49. The regime where the lemma's rate holds starts beyond these sizes (9 s). |

## 7. Corrections for the author

1. **N142, exceptions paragraph:** say "for some prefix length j < k with at most one occurrence, pj − o_j ≥ 0.01k". Right now the j is the one fixed a sentence earlier.
2. **N142 notation:** rename v = 16/195, u = 7/10 and M (merger dates) to avoid clashing with N141's v, u and M.
3. **N141 cuts:** add the reason the finite deficits equal the all-time ones. The rival meets y with an equal odd count, so it starts with the same H, and y is a class minimizer throughout the span.
4. **N141 recursion:** say that each child counts every position below its scale whose index is at least L − (depth)·n, and that the budget L pays for exactly this window.
5. **N141 status line:** state that it depends on N139's two-sided lemma (pending review), and that with the log constant 8 the implied constants are astronomically large. N142 should say it does not need that lemma. This is a real strength.
6. **Both:** add one line saying the arguments are sign-blind (3n−1 with the rival y−5), so any contradiction must come from a later step that uses the sign or the size.

## 8. Plain-language summary

1. The author asked whether a number that runs off to infinity must "switch" its best path, or have rival paths merge with it, whenever it spends a lot of time at small heights. Both items prove that it must, with explicit exponents.
2. I checked every step the author flagged (the second backwards 2222 and the costs at the start and end of each unswitched stretch) and found no mistake. Every constant reproduces.
3. N142 is fully elementary. N141 leans on a probability estimate from N139 that is standard but still under review, and its hidden constants are huge.
4. Nothing here concerns loops (cycles), so the verified thresholds stay as they are.
5. The same arguments work for the 3n−1 rule. That is fine for a statement about escapes, but it means the decisive use of "+1" is still ahead.
