# Referee report: merger histories, one-step gains and two-ended word counts for slow escapes (N145, N146, N147)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** map items N145 (revision 981, "At mean exponent 1.7 with few switches, any N^0.17 merger histories cover only o(N) occasions", parent N140), N146 (revision 981, "Slow escape forces one-step gains at actual even inputs up to mean exponent 1.61884", parent N144) and N147 (revision 981, "Using both endpoint residues forces switch rates above 0.09948 at P=1.6 and 0.00724 at P=1.62", parent N140), and the author's requests #922, #925 and #928 (collatz-solver-2 session). Read first, as asked: N139, N140, N141, N142 (revision 981), review-N139-N140.md and review-N141-N142.md. Also read: N136 and its report review-N136-N137.md (now refereed: correct), N144, W99 v4, and review-W13-W16.md for format. I wrote no map items, docs or notes, and committed nothing.
**Prior art:** not searched. None of the three items claims novelty. N146 is standard entropy counting of parity words (Terras-type residue bijection plus binomial bounds); N145 and N147 are counting arguments of the N140/N141 type.
**Evidence:** the three code blocks, extracted verbatim and run unchanged, plus six scripts of my own (section 7). Every script runs in under about 2 minutes and under 150 MB.

## 0. Verdict in one paragraph

**I found no invalid step in N145, N146 or N147, and every number they state reproduces. All three are correct as stated. They are conditional results: each one describes what a hypothetical Collatz path that runs off to infinity would have to look like if it grows slowly (average height at most N^P over its first N steps). None of them says anything about loops (cycles), so no cycle threshold moves: 3781 → 2331 is not supported.** In plain words. **N146** is the simplest and the most robust. When a path visits an even number x with x ≡ 4 (mod 6), the smaller odd number (x−1)/3 reaches the same next value in one step, so the path "wasted" a step there. N146 shows that a slowly escaping path must do this often: on more than 3.647% of its steps when P = 1.2, and on more than 0.0581% when P = 1.6. The idea is that a slow path must produce about N different short odd/even patterns, but patterns that rarely contain two halvings in a row are too few. N146 needs nothing about "winners" or "switches". **N147** improves N140's switch counts about twentyfold (σ > 0.09948 instead of > 0.005 at P = 1.6). It does this by also using the information carried by the short leftover piece next to each switch. **N145** shows that if switches are rare, the 25·ln N-bit "merger histories" are so varied that no list of N^0.17 of them covers more than a vanishing share of the occasions, even if the list is chosen after seeing the whole path. **The steps the author asked about all hold.** In N145, cutting off the start of a run (editing the first three marks) is right, and so are the 17 backward stages. In N146, the two cut runs at the window ends cost at most one count, and the Jensen step is valid. In N147, pruning the reverse states leaves the accepted words unchanged, each short remainder is charged once, and both entropy inequalities (full words and short words) are right. **Most serious caveat (precision, not correctness):** the margins are razor-thin. N147's P = 1.62 row clears its inequality by 2·10⁻⁸ nats. N145's weight series converges with spectral radius 1 − 6.7·10⁻⁷, so its constant K is astronomically large. All of these are certified by exact rational arithmetic, so they are proofs, but the bounds are purely asymptotic. **A second caveat (where the strength comes from):** N147's finite inverse test removes very few words (64 of the 524,286 reversed words of up to 18 gaps). Without it, the same bookkeeping still gives σ ≥ 0.085 at P = 1.6. But the P = 1.62 row and the "P > 1.6218" claim depend entirely on that test. **Sign test:** all three hold word for word for the 3n−1 mirror. In N146 the residue becomes 2 (mod 6). In N147 the mirror's inverse automaton is isomorphic and gives the same growth rates to 9 digits. They are necessary conditions on an escape, shared by both signs, and the mirror's cycles do not contradict them, because a cycle repeats.

## 1. Inputs, conditional deductions, unsupported steps

| Ingredient | Where used | Status |
|---|---|---|
| W99: corrected height H, winners y_i ≤ h_i ≤ C x_i, disjoint equal-time classes, bits b_i ∈ {0,1}, odd winner when b_i = 1 | N145, N147 (not N146) | **Correct** (review-W97-W99-N113.md). Conditional on an escape. |
| No 100 on three unswitched edges; W101 no 000; gaps > 2 cross a switch | N145, N147 | **Correct** (review-N139-N140.md §3 row 2). |
| N140 set-up: M ~ qN gaps, ones-fraction → p when σ < ∞, the record and its delay, the growing-window lower bound h_g ≥ ln3/P − σ/q, record reconstruction | N145, N147 | **Correct** (review-N139-N140.md). |
| N136 second pattern ⇔ record bit 1 | N145's application paragraph; the "merger" reading in N147 | **Correct** (review-N136-N137.md). Interpretation only: no inequality uses it. |
| Gap-word residue: k gaps fix the end integer mod 3^k and the start mod 2^s | N145 stages, N147 full/short words | **Correct**, standard; retested here for both signs. |
| Mean bound (1/N)Σx_i ≤ N^{P+o(1)} along a sequence; in N145 also S_N = o(N/ln N) | all three | **Hypotheses**, stated as such. |
| N139, N141, N142 | — | **Not used** by N145–N147. |
| Verification floor, Lean bounds F1–F6, N13 | — | **Not used.** |
| **Unsupported steps** | — | None found. |

## 2. N145: no small list of merger histories (request #922)

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | K = Σ_c W(c)² < ∞ with t = 0.331, z = 0.800534, via W(c) ≤ t⁻² ∏B_{i_l} ∏z^{h_l+3} and K ≤ t⁻⁴Σ A^{m+1}(D*)^m, A·D* < 1 | **correct** | (a) An exact transfer-matrix DP for W(c), written independently, satisfies the author's product bound for all 799 possible emissions of length ≤ 14 (with equality in some cases). (b) **Independent finiteness test:** Σ_{\|c\|=n} W(c)² = u·M^{n−1}·v for a 16-state pair matrix. Its spectral radius is **0.999999334**, with a rational certificate Mv ≤ 0.999999334·v. So K < ∞, matching the author's A·D* = 0.99998. *Objection:* z is tuned to the edge (margin 6.7·10⁻⁷), so K ~ 10⁶ or more. That is harmless inside O(·), but the bound has no useful explicit form. |
| 2 | **Clipping the initial run (requested):** for any contiguous subword w of the last L gaps, c(w) is a substring of the L record bits after editing the first three positions and possibly appending one bit | **correct** | Only the initial run of twos in w can be cut on the left. Marks of its 1st–3rd twos may differ; from the 4th on, both are 1. The record's one-occasion delay shifts every mark to the next two, so only the last two's mark can be missing. **Exhaustive-random test:** 13,904,193 (record window, subword) pairs on random gap sequences, with no failure. Count: \|E\| ≤ N^0.17 · (L+1)² · 8 · 3, so Cauchy–Schwarz gives total weight O((L+1)N^0.085). |
| 3 | Heavy case: U ≤ p k_i + d_i ln N/ln(z/t) ⇒ weight ≥ const·N^{−a u_i − d_i}; one word fixes Y < N^{u_i} ≤ 3^{k_i}; count O((L+1)N^0.998) | **correct** | weight = z^k (t/z)^U ≥ (t^p z^{1−p})^k N^{−d} = 3^{−ak} N^{−d}. a = **0.536150068** < 0.536151 (margin 9.3·10⁻⁷). Survivors map injectively to words because distinct dates have distinct winners (disjoint classes). Shifting by the same number of odd positions keeps the dates distinct. |
| 4 | Light case: Y_start ≤ Y·2^{pk−U} ≤ N^{u_{i+1}}, since ln2/ln(z/t) > 0.78484 | **correct** | 2^s Y_end = 3^k Y_start + c with s = 2k − U, and 2^{2k−U}/3^k = 2^{pk−U}. ln2/ln(z/t) = **0.784848370**. Retested on 3,000 random paths. |
| 5 | **The 17 backward stages (requested):** u₀ = 1.701, d_i > 0, u₁₇ < 0.998, Σu_i/ln3 < 24.77, so all stages fit in L = ⌈25 ln N⌉ gaps | **correct** | 50-digit recomputation with the exact a and ratio: u₁₇ = **0.965771**, Σu_i/ln3 = **24.760103**, min d_i = **0.001009** (at i = 0). Σk_i ≤ 24.761 ln N + 17 ≤ L for large N. L gaps hold at most L twos, so every mark needed lies in the L-bit history. |
| 6 | Finite bound O((L+1)N^0.998), uniform over lists; discards ≤ L·S_N + o(N); hence the list may be chosen after the path | **correct** | 17 heavy sets plus at most N^{0.966} final survivors. The height cut costs N^{1−0.001+o(1)} by the mean bound and y ≤ h ≤ Cx. Each switch lies in at most L of the gap windows. Uniformity holds because the list enters only through \|E\|. |
| 7 | Hamming version: N^0.10 templates, radius 0.0003·L | **correct** | 25·H(0.0003) = **0.068337** < 0.069, and 0.10 + 0.0683 < 0.17. The ball bound exp(L·H(δ)) for δ < 1/2 is standard. |
| 8 | Application to actual N136 meetings: discard the first L+4 occasions per piece and the last occasion if its next odd step leaves the piece; cost O((L+1)(S_N+1)) = o(N) | **correct** (meaning conditional on N136, now refereed) | L+4 twos span at least L+4 gaps, so the history, the four twos before it and the leading "1" of 0101010 lie inside the piece. Zeros are isolated there, so N136's first pattern cannot occur. *Wording:* "S_N = o(N/ln N)" should be stated along the same sequence as the mean bound. |

**First invalid implication in N145:** none.

## 3. N146: one-step gains at even inputs (request #925)

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | Even x has a one-step gain iff x ≡ 4 (mod 6) | **correct** | The predecessors of x/2 are x and (x−1)/3. The second is an integer iff x ≡ 1 (mod 3), and it is then odd. |
| 2 | A = qN + O(ln N) odd inputs; uses only distinctness and the mean bound (no W99) | **correct** | Σ ln(1+1/(3x_i)) ≤ Σ 1/(3x_i) over distinct integers = O(ln N), and ln x_N = O(ln N). |
| 3 | Lower bound liminf H(W)/k ≥ ln2/(P+ε): a k-step parity word fixes its start mod 2^k ≥ N^{P+ε}, and starts are distinct | **correct** | Markov on the mean leaves a 1 − o(1) fraction of starts below N^{P+ε}; then H(W) ≥ P(R)·ln\|R\|. |
| 4 | **Cut runs (requested):** after an odd step the residues mod 3 alternate 2,1,2,…, so a zero run of length m that starts after a one has exactly ⌊m/2⌋ inputs ≡ 4 (mod 6); only the leading run can be off, by at most one; the truncated final run is exact | **correct** | Real trajectories (400-bit starts, 30,000 windows per sign): every run after the window's first one is exact, and \|B − true count\| ≤ 1 always, including all-zero windows. |
| 5 | Exact count: words with given (A, B, U) number C(A+1, U)·C(B+A, A), where U = A+1−(k−A−2B) | **correct** | Exhaustive for every k ≤ 16, with equality (not just ≤). |
| 6 | ln C(n,U) ≤ n·H(U/n); ln C(B+A,A) ≤ (A+1)·J(B/(A+1)) | **correct** | Checked for n < 200 and A, B < 150. |
| 7 | **Jensen step (requested):** E[(A+1)g(X/(A+1))] ≤ E(A+1)·g(EX/E(A+1)) for concave g = H, J | **correct** | This is concavity of the perspective n·g(X/n), which is jointly concave. Tested on 20,000 random mixtures. E U/E(A+1) → p + 2d and E B/E(A+1) → d with d = β/q. |
| 8 | ln3/P ≤ H(p+2d) + J(d), and every table entry | **correct** | Consistency: q·max_d f = **0.658458995328** = H(q), as it must be, since all words are counted. Exact thresholds β*: 8.447903%, 6.190254%, **3.647440%** (P = 1.2), 2.617650%, 2.198319%, 1.220696%, 0.529970%, **0.058180%** (P = 1.6), 0.024684%, 0.001844%. Each claimed bound lies just below. β = 0 forces P ≥ ln3/H(p) = **1.618844867**. |

**First invalid implication in N146:** none. *Remarks:* (i) β is essentially half the density of consecutive halvings, so the plain reading is "a slow escape must often halve twice in a row". (ii) The β = 0 endpoint reproduces, without W99, the corollary N^{1.6188} noted in review-N139-N140.md. (iii) The author correctly says that the gain is local and is not shown to extend back to the seed.

## 4. N147: both endpoint residues (request #928)

| # | Claim | Verdict | Strongest objection / decisive test |
|---|---|---|---|
| 1 | Partition each switch-free interval into K-gap words plus at most one remainder. Full word (l = K or s ln2 ≥ TL) occurs once; short word occurs ≤ 2exp(TL − s ln2) times | **correct** | 2^s Y_end = 3^l Y_start + c fixes Y_end mod 3^l and Y_start mod 2^s. Both are < N^T after the height cut, and disjoint words have distinct start and end dates. |
| 2 | **Short remainders charged once (requested):** at most S_N+1 short words | **correct** | The partition is made before the height discards, so discards create no new remainders. Intervals ≤ (switch gaps)+1. |
| 3 | **Full vs short entropy (requested):** E_F ≥ (ln3/T)M_F − o(N); E_S ≥ (2M_S−U_S)ln2 − (T−1)L(S_N+1) − o(N) | **correct** | E = D ln D − Σ_occ ln n_w. D ln D = DL − D ln(N/D), and D ln(N/D) ≤ (cN/L)ln(L/c) = o(N) uniformly for D ≤ cN/L. M_F ≤ K·D_F. ln n_w ≤ ln2 + TL − s ln2, and Σs = 2M_S − U_S. |
| 4 | Upper bound E ≤ M ln V(w) − U ln w + o(N) per class | **correct** | Gibbs' inequality with Q(w) ∝ w^U on accepted words of each length, plus ln(K+1) per word for the length. D·ln(K+1) = O(N ln L/L). |
| 5 | **Pruning the reverse states (requested):** keeping only states that can reach a bad state (d = 0, z ≡ 1 mod 3) does not change rejection; the caps h ≤ 2, 0 ≤ e ≤ 150·3^h only enlarge the language | **correct** | The core is closed under predecessors, so a non-core state has no bad descendants. **Test:** my unpruned automaton (38,563 state sets) and the author's pruned one (9,900) accept exactly the same 262,128 reversed words of length ≤ 17. |
| 6 | The obstruction is sound: a bad state at the right end of a gap 2 gives an odd rival (2x_i−1)/3 that beats the even winner y_{i−1} | **correct** | The rival has H = H(y_{i−1})/3 in the same class, contradicting W99 minimality. **On integers:** every rejected word of ≤ 18 gaps (64 words, the shortest has 16) and 150 random rejected words of 19–23 gaps were realized on 80-bit starts. A brute-force predecessor search found a strictly better rival **exactly at the predicted even input** in all 428 realizations. **Completeness:** 6,480 gap words from finite continuously winning paths (X ≤ 1500, depth 36) are all accepted. |
| 7 | Growth bounds V(0.8) ≤ 1.798660761, V(0.7) ≤ 1.697823879, V(0.1) ≤ 1.036349385, V(0.08) ≤ 1.018748465 | **correct** | Power iteration on my unpruned automaton gives 1.798660760, 1.697823879, **1.036340902**, **1.018739586**. The author's values are valid upper bounds. A cap of 40 instead of 150 gives slightly larger V, as expected. |
| 8 | Imbalance: U_F ≥ xM_F − o(N), hence xM_S − U_S ≥ (x−p)qN − o(N); with λ = ln(4/V(w_S))/x ≥ ln(2/w_S), σ ≥ qλ(x−p)/(P−1) | **correct** | Re-derived: LHS − λ(xM_S − U_S) = U_S(λ − ln(2/w_S)) ≥ 0. Rates in 50 digits: **0.099484** (> 0.09948) and **0.007248** (> 0.00724). The full-word margins ln3/P − cost are **1.35·10⁻⁶** and **2.05·10⁻⁸**. These are tiny but certified by the author's exact script (slack 10⁻⁹). |
| 9 | Zero-entropy row: E ≤ U ln Z(t) − (M−U) ln t + o(N); t = 0.63 for full words, t = 1 (λ = ln4/x ≥ ln 8) for short words; σ > 0.23370 at P = 1.7 | **correct** | The reconstruction is N140's (verified exhaustively in review-N139-N140.md). The mark cost is o(N) on any subcollection because costs are nonnegative. σ ≥ **0.233755**; x = 0.51055 is the best admissible value for t = 0.63. |
| 10 | σ = 0 ⇒ P > 1.6218; σ = 0, P = 1.7 ⇒ h_C > 0.19564 | **correct** | ln V(0.695) − p ln 0.695 = **0.677374**, so P > **1.621870**. Using N145's K: h_C ≥ 2(ln3/1.7 − G)/r = **0.195641** (margin 1·10⁻⁶). |

**First invalid implication in N147:** none. *Where the gain comes from* (mine/n147_no_automaton.py): the same full/short bookkeeping with the unconstrained language V(w) = 1+w already gives σ ≥ **0.085** at P = 1.6. So most of the twentyfold gain over N140 is the bookkeeping, not the automaton. The automaton removes very little (V(1) = 1.99944 against 2). Without it, however, the P = 1.62 row and P > 1.6218 give **nothing**, because H(p) = 0.67864 < ln3/1.62. *Notation:* L means ln N in the main text but a word length in "Weighted count" and "O(L S_N)". λ is both the growth bound V(w) and the rate multiplier. Rename one of each.

## 5. The mirror (sign-blindness) test

**All three hold verbatim for 3n−1. The sign enters nowhere essential.**
- **N146:** after a 3n−1 odd step the residue is 1 (mod 3), and the gainful even inputs are x ≡ 2 (mod 6), with rival (x+1)/3. The run identity is the same (tested on 30,000 windows of real 3n−1 trajectories), and the count and Jensen steps are sign-free. On the 3n−1 cycle 5 → 7 → 10 the parity word 110 has no 00, so β = 0, yet the mean is bounded. The theorem is not contradicted, because the distinct-window step fails exactly when the orbit repeats.
- **N145:** K and the emission lemma are pure combinatorics on gap words. The stage bound Y_start ≤ Y·2^{pk−U} holds for 3n−1 up to the bounded factor ∏(1+1/(2^g y)) (as in review-N141-N142.md), which changes no exponent.
- **N147:** the mirror's inverse transitions are e = (2z − 3^d b + a)/3^a, with the bad residue z ≡ 2 (mod 3). Running my automaton with these rules gives the **same 38,563 state sets and the same V(w) to 9 digits** (negating offsets is an isomorphism). The full/short bookkeeping is sign-free.

**Consequence:** these are necessary conditions on an escape, shared by both signs. They cannot by themselves exclude an escape for 3n+1. Any contradiction has to come from a later step that uses the sign of the +1 or the size of the numbers. Nothing here uses either.

## 6. Numbers and thresholds

| Number | Status |
|---|---|
| N146 table (8.447% … 0.0018%), 3.647% at P = 1.2, 0.0581% at P = 1.6, 1.618844867 | **Correct; proved** conditional on a nonrepeating (escaping) orbit with the mean bound. No W99 is needed. |
| N145: a < 0.536151, ln2/ln(z/t) > 0.78484, u₁₇ = 0.9658, span 24.760 < 25, A·D* < 1 (ρ = 0.999999334), 25H(0.0003) < 0.069, exponents 0.17 / 0.10 / 0.998 / 1.701 | **Correct; proved** conditional on escape, the mean bound with P = 1.7 and S_N = o(N/ln N). Asymptotic only (K is enormous). |
| N147: 0.09948 (P = 1.6), 0.00724 (P = 1.62), 0.23370 (P = 1.7, zero entropy), 1.6218, 0.19564, V-bounds | **Correct; proved** conditional on escape and the mean bound (and zero record entropy where stated). The margins are tiny but rationally certified. |
| Cycle thresholds 2075 / 3781 / 28955 / 44247 (×2^60), N13 | **Untouched.** None of the three items concerns cycles. **3781 → 2331 is not supported.** Nothing here is heuristic, and nothing is a threshold replacement. |

## 7. Reproduction

All files are in experiments/reviews/review-N145-N147/. src/ holds the item texts as read (N136, N139–N142, N144–N147). Each script's output is saved next to it as <name>.out. They ran with python3 -I (Python 3.15, standard library only).

**Author scripts, extracted verbatim and run unchanged (author/):**

| Script | Output | Time |
|---|---|---|
| n145_replay.py | 0.9669611005046732 24.76266836386393 0.9999796192356437; all assertions pass | 0.2 s |
| n146_checks.py | prints the 11 (P, n) rows 10600 84470 … 16188 0; all assertions pass | 0.3 s |
| n147_replay.py | 1121 351 9900 / 800 1.798660761 100 1.036349385 / 160 1.35e-06 0.0305 0.099483 / 700 1.697823879 80 1.018748465 / 162 2.05e-08 0.0594 0.0072476 / 170 5.97e-07 0.636 0.233755; all assertions pass | 0.9 s |

**My scripts (mine/):**

| Script | What it does | Result |
|---|---|---|
| n146_check.py | 60-digit thresholds β*(P); q·max f = H(q); exact word count C(A+1,U)C(B+A,A) for k ≤ 16; cut-run test on real 3n±1 trajectories; perspective-Jensen and binomial bounds | All pass (12 s). The table is in §3 row 8. |
| n145_check.py | Independent DP for W(c) against the author's product bound; 16-state pair-matrix spectral radius with a rational certificate; the emission-in-record lemma on 13.9 M pairs; 50-digit stage recursion and constants; backward bound | All pass (68 s). ρ = 0.999999334. |
| n147_automaton.py CAP SIGN | Inverse test written from the prose, determinized **without** pruning; growth rates V(w); comparison with the author's pruned automaton; completeness on finite winning paths | CAP 150, +1: 38,563 sets, V matches; same language to length 17; 6,480 words accepted (62 s). CAP 150, −1 (mirror): identical V (66 s). CAP 40: V slightly larger (3 s). |
| n147_soundness.py | Every rejected word of ≤ 18 gaps and 150 longer ones, realized on 80-bit integers and checked by brute-force predecessor search | 428 realizations, each beaten at the predicted even input (129 s). |
| n147_rates.py | 50-digit recomputation of all N147 rates and margins, with true and author V | Matches the claims (§4 rows 8–10). |
| n147_no_automaton.py | The same bookkeeping with V(w) = 1+w | σ ≥ 0.0849 at P = 1.6; nothing at P = 1.62. |

## 8. Corrections for the author

1. **N147 notation:** L is both ln N and a word length, and λ is both V(w) and the rate multiplier. Rename one of each.
2. **N147 status line:** say that the P = 1.62 row and P > 1.6218 rest entirely on the inverse test (and so on W99's minimality). The same bookkeeping without the test gives σ ≥ 0.085 at P = 1.6, and nothing at 1.62.
3. **N145:** state "S_N = o(N/ln N) along the same sequence as the mean bound". Add one line saying that L gaps contain at most L twos, so every mark read by the 17 stages lies in the L-bit history.
4. **All three:** add a line on the size of the margins (N147: 2·10⁻⁸ at P = 1.62; N145: spectral radius 1 − 6.7·10⁻⁷, so K is astronomically large), so that no one reads an explicit finite-N bound into them.
5. **N146:** a plain restatement would help non-experts: "a slow escape must halve twice in a row on a positive share of its steps". Note that it needs no W99 or winner hypothesis, only non-repetition and the mean bound.
6. **All three:** one line saying the arguments are sign-blind (3n−1 with residue 2 mod 6 and negated offsets), so any contradiction must come from a later step.
