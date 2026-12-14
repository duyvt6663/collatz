# Referee report: next-step survival after the known letters, and the Fourier proof of the limiting rates (W72, W73; N100; W69 section 5)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W72 v3 ("What predicts survival after the letters we already know?"), W73 v1 ("Why the next survival rates approach one eighth and one quarter"), W74 v1 ("Replay the nested survival counts through width 38"), the new section 5 of W69 v3, map items N99 and N100 (revision 895), and the author's request in note #765 on N100. Read for context: W57 v1, W71 v1, review-W65-W67-N95.md, review-W68-W69-N97.md, the growth audit (experiments/friends/growth-audit/REPORT.md, section 4), and review-W13-W16.md for the format. I wrote no map items, docs or notes.
**Prior art:** none of the documents claims novelty, so I ran no web search. Context only, from memory and not re-checked: W73's method (cancellation from disjoint blocks of a Markov measure, plus Fejér smoothing and an Erdős–Turán type step) is the standard route to Fourier decay of digit measures.
**Evidence:** the six W74 files, extracted verbatim and run unchanged in W74's order, plus five scripts of my own (section 7). All of this is light compute. The slowest script is my own independent enumeration: 74 s wall time and 42 MB.

## 0. Verdict in one paragraph

**W73's theorem is correct, and every number in W72 reproduces exactly.** Some background first. W72 asks what fraction of the starting numbers that have survived so far will survive one more letter. At width 38 it finds about 1/8 after an A and about 1/4 after a B. W73 proves that these are the exact limits as the width grows. I found no invalid step. The four steps the author asked about all hold, and I checked each one with exact arithmetic. (1) **The count after fixing a beginning and a last letter** is right. At least 2^⌊(m−1)/2⌋ completions remain, and the only start removed is the all-B word, because R = 1 is the illegal all-A word. (2) **Cancellation on disjoint triples** is right. Given the letters outside the chosen triples, the triples are independent and uniform. 000 and 010 are always legal, and the worst case, five legal triples, gives exactly κ = 1 − (2/5)(1 − cos π/17). My exact transfer-matrix computation never broke the bound |E e(hX)| ≤ κ^(b/4) in 3,600 cases. The largest ratio was 0.07. (3) **Uniformity over frequencies up to m** is right. The run bound L ≤ 1 + ρ(n − i) and the recursion give δ = 0.000583887, and the Fejér step is standard. (4) **Conditioning on earlier survival** is right. A survivor class is a set of residues of V_d modulo 8^(j+q), and the uniform relative errors allow pooling. **The limit is effective but useless at any computable width.** Digit k = 1 enters the stated range only once m ≥ 8^10000, and the error m^(−δ) drops below 1/2 only around m ≈ 10^516. So W73 explains the limits but does not certify any finite rate in W72, which W73 itself says. **W69 section 5 is correct.** I re-derived α(1 − h) ≤ g + s₊ + α(−s)₊/β from W69's own steps. It needs the fixed-start assumption x = 0, which the text uses but does not state (fix 3). **Sign test:** both documents hold word for word for the 3n − 1 mirror. Its positive cycle 5 → 7 → 10 is exactly the excluded word with residue 0 (and 1), which is also Collatz's negative cycle −7 → −10 → −5. So nothing here separates the two signs. Nothing is claimed that fails for the mirror either. **Thresholds:** nothing here concerns cycles. 3781 stays, and nothing licenses 3781 → 2331. **On the author's question** (section 5): I see no route from these averages to the persistence of one start. Even perfect cancellation reaches at most about 11.6% of the width, while the expected count only falls below one at 30.1%. And an argument that only counts cannot tell the excluded persistent word R = 0 apart from a hypothetical persistent R ≥ 2. A route from logarithmic to a fixed fraction of the width does look realistic for the *population* statement. That needs a uniform lower bound on the share of useful phases for frequencies up to 8^(cn), and the numbers support one: at least 61% of centres are useful for every h < 8^7 at n = 72.

## 1. Ingredients, conditional steps, unsupported steps

| Ingredient | Where used | Status |
|---|---|---|
| Closed form R_n ≡ Σ e_i 8^i 9^(−i−1) (mod 8^n) | W73 §3, W57 | **Correct.** Iterate 9v_i = 8v_(i+1) + e_i. own_w73 (a): 300 random words, exact agreement with digit lifting. |
| W71 translation identity (mean over translations) | W72 mean formula | **Correct** (refereed in review-W68-W69-N97 context). Each legal (prefix, suffix) pair aligns with exactly one translation. |
| Fejér kernel, Fourier coefficients of an interval indicator | W73 §5 | Standard. |
| W69 §§1–4 and the W66 divisibility lemma (Subspace Theorem) | W69 §5 | Refereed correct in review-W68-W69-N97. W69 §5 adds only bookkeeping on top of them. |
| **Unsupported or conditional steps** | none | All of W73 is unconditional and elementary. W69 §5 inherits the ineffectivity of the Subspace Theorem. |

## 2. W73 / N100: claims

Notation as in W73: letters A = 1 and B = 0 with no AA; m free letters; k appended zeros; n = d + k; θ_i is the phase of position i at frequency h. ρ = log 8 / log(9/8) = 17.6548, κ = 0.993189 and δ = 0.000583887.

| # | Claim (section) | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | §2: appending k zeros gives R_n = R_d + 8^d H with H ≡ −9^(−d) V_d (mod 8^k), so each endpoint residue is one interval [H/8^k, (H+1)/8^k) for X = R_n/8^n | **correct** | The endpoint moves by 9^d H, and k zeros need 8^k ∣ V_d + 9^d H. own_w73 (c): 300 random cases, exact, both the identity and the interval. |
| 2 | **§2 count with both ends fixed** (requested): at least 2^⌊(m−1)/2⌋ completions; at most two trivial words removed | **correct (slightly stronger)** | Choose the odd offsets 1, 3, … ≤ m − 2 freely and set all other positions to 0. No AA can appear, even next to a boundary A. The checked lower bound holds in every own_w73 (d) case. Only R = 0 (all B) is ever removed, because R = 1 forces the all-A word. |
| 3 | §3: θ_i = h(9^(−i−1) mod 8^(n−i))/8^(n−i), hX ≡ Σ e_i θ_i (mod 1); omitted positions are exactly those with 8^(n−i) ∣ h; \|θ_i\| ≥ 8^(−(n−i)); 9θ_(i+1) − 8θ_i ∈ ℤ | **correct** | 8^i c/8^n = c/8^(n−i), and both inverse powers agree modulo 8^(n−i−1). own_w73 (a), (b): 300 phase sums and 4,381 positions checked exactly, with no failure of any of the four statements. |
| 4 | **§3 disjoint triples** (requested): centres taken from one residue class mod 4 leave a fixed letter between triples, so the triples are independent and uniform given the exterior; 000 and 010 always legal; average ≤ κ | **correct** | Legality of a triple depends only on its two fixed neighbours, so the number of completions factorizes. There are N ∈ {2, 3, 5} legal triples, with averages ≤ cos(π/17), (2cos(π/17)+1)/3 and κ respectively. N = 5 is the worst case. own_w73 (d): exact E e(hX) by transfer matrix (checked against brute force, largest difference 6·10^(−16)) for m = 20, 40, 80, 160, three beginnings, both final letters, k = 1 and 3, and every h ≤ m. That is 3,600 cases, with no violation of \|E\| ≤ κ^(b/4) and a largest ratio of 0.07. |
| 5 | §4: two consecutive small phases force the integer to be 0, so phases shrink by 8/9 to the right; a run satisfies L ≤ 1 + ρ(n − i); the recursion r ↦ (1+ρ)r + 2 + ρD; hence b ≳ log(m/D)/log(1+ρ) | **correct** | 9\|θ_(i+1)\| + 8\|θ_i\| < 1. The next unread centre is at distance ≤ D + r, so r' ≤ r + 1 + (1 + ρ(D + r)), which is the stated recursion. own_w73 (e): no run in any case of row 4 broke the bound. The true number of useful centres is far above the logarithmic bound (at least 13, 28, 58 and 124 at m = 20, 40, 80, 160). |
| 6 | §4: \|E e(hX)\| ≤ C′(log m/m)^δ uniformly for 1 ≤ h ≤ m, with δ ≈ 0.000583887 | **correct** | Recomputed: 0.0005838868 (the verbatim groups72 and own_w73 agree). D = O(log m) because k ≤ 10^(−4) log₈ m. |
| 7 | §5: Fejér smoothing with ε = m^(−1/2) gives \|Pr(X ∈ I) − \|I\|\| = O(m^(−1/2) + (log m)^(1+δ) m^(−δ)); dividing by 8^(−k) ≥ m^(−0.0001) gives o(1) | **correct** | K_m ≤ 1/(4mt²) gives a tail ≤ 1/(2mε). \|1̂_J(h)\| ≤ 1/(π\|h\|), and Σ_(\|h\|<m) 1/\|h\| = O(log m). Sandwich with I enlarged or shrunk by ε. Any constant below δ would do in place of 10^(−4). |
| 8 | Endpoint claim, uniform in the beginning, the final letter, a and k ≤ 10^(−4) log₈ m | **correct; effective but astronomically weak** | Only the distance to the right edge enters, so a long fixed beginning costs nothing. The range contains k = 1 only once m ≥ 8^10000, and m^(−δ) < 1/2 needs m ≳ 10^516 (own_w73 (g)). "Includes every fixed k eventually" is right. |
| 9 | **Nested survivors** (requested): conditioning on j survivors and the state mod 8^q, the share surviving l more letters → N_b(l)/8^l with N_A = F(l+1), N_B = F(l+2); pooling allowed | **correct** | Surviving j letters with continuation c means V_d ≡ ρ(c) (mod 8^(j+q)). The l-letter extensions are N_b(l) disjoint sub-residues. Each has probability 8^(−(j+q+l))(1 + o(1)) uniformly, so ratios and pooled ratios converge. For l = 1 this gives 1/8 and 2/8. |
| 10 | §6: the averaging cannot decide persistence of one start; the range is far short of the d + 1 digits a zero interval [d, 2d] needs | **correct** | See section 5 for the quantitative version. |
| 11 | N100 summary | **correct** | Optional: add "for each fixed number of letters, as the width grows; no finite width is certified". |

## 3. W72, W74 / N99: claims

| # | Claim | Verdict | Decisive test |
|---|---|---|---|
| 1 | Width 38: 102,334,154 eligible starts (F₄₀ − 1); 4,185,403 survive 2 letters, 34,699 survive 5, 13 survive 10, 3 survive 11, none survive 12 | **correct** | groups72.txt row 38. own_enum, a different method, gives a byte-identical histogram (section 7). |
| 2 | The five classes (B/0/BB 987,839 → 246,844; B/8/BA 987,577 → 123,299; B/57/AB 988,369 → 247,006; A/0/BB 611,024 → 152,721; A/8/BA 610,594 → 76,405) | **correct** | Exact match. Residues 8 and 57 recomputed: 8·9^(−2) ≡ 8 and 9^(−1) ≡ 57 (mod 64). They add up to 4,185,403. |
| 3 | Mod 512: A 12.46–12.64%, B 24.84–25.14%; mod 4,096: A 11.95–12.77%, B 24.46–25.34% | **correct** | 12.4634–12.6426, 24.8404–25.1356, 11.9527–12.7731, 24.4578–25.3433. |
| 4 | Depth four with q = 4: 302 starts; A 8.33–21.43%, B 8.33–35.71% | **correct** | 112 + 190 = 302, with the stated ranges. |
| 5 | Pooled rates are the same when the modulus goes up and the number of prior extensions goes down by the same amount | **correct** | For example (j, q) = (1, 2) and (0, 3) both give A 323,243 → 40,631 at width 38. |
| 6 | Shifted start 922218076467441197952386754462208 gives 49 legal letters: the sole longest run at width 37 (12 left) and one of the three at width 38 (11 left) | **correct** | It lies between 8^36 and 8^37, so it is the least residue at both widths. own_enum replays it. |
| 7 | Mean C̄(d, j) = (F(d+j+2) − F(j+2))/8^j | **correct** | Legal words of length d + j, minus those with an all-B prefix. C̄(38, 2) = 4,186,160.8 against the actual 4,185,403. |
| 8 | The mean crosses one at j/d ≈ log φ / log(8/φ) ≈ 0.3011; means 0.296 (37, 12) and 0.480 (38, 12) | **correct** | 0.301091, 0.296350 and 0.479504. |
| 9 | W73 gives C/C̄ → 1 uniformly for j ≤ 10^(−4) log₈(d − 1) | **correct** | Sum row 9 of section 2 over suffixes, with m = d − 1 and conditioning on the last prefix letter (the case j = 0 is trivial). |
| 10 | N99: 12.485–12.5133% after a forced A, 24.988–24.995% after a forced B | **correct** | 12.485/12.51322 and 24.98828/24.99427. |
| 11 | Figure (logarithmic survivor curve and bars) | **not checked** | I could not view the figure. Its numbers come from the same groups72 output. |
| 12 | W74: the code enumerates each legal word once, checks for overflow, and its six tests pass | **correct** | Ran 6 tests, OK. nested72 runs in 3.4 s and 1.7 MB, and its assertions never fired. |

## 4. W69 section 5 (requested): the dependence on the value at 9/8

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | With integer coefficients and log‖P‖₁ = o(n), take l = r; s = lim log₉\|S(λ)\|/n satisfies −αh ≤ s ≤ βh | **correct** | \|S(λ)\| ≤ ‖S‖₁ λ^r, and 8^(deg S) S(9/8) is a nonzero integer. |
| 2 | t/n → (−s)₊/β; if the window is exhausted the inequality is immediate; otherwise limsup log₉\|z_t\|/n ≤ s₊; substituting into 8^(−m)\|z_t\|9^(G+o(n)) gives α(1 − h) ≤ g + s₊ + α(−s)₊/β | **correct, given a fixed start** | log₉A/n → s needs R_n − y₀ to stay between 1 and a constant, which is true only for a fixed start (x = 0). The text implies this but the display does not state it (fix 3). For general x, replace s by s + x throughout. own_w69s5: the case analysis and the display agree at all 206,763 grid points (including x = 0.1 and 0.3). |
| 3 | s ≥ 0 ⇒ h ≥ α − g (94.64% when g → 0); a smaller order needs \|S(9/8)\| exponentially small | **correct** | The weakest case is s = βh. With s = 0 exactly the bound is stronger, h ≥ 1 − g/α. Grid least h = 0.9465 against α = 0.946395. |
| 4 | Consistency with earlier results | **correct** | With s = −σ it is exactly my h ≥ 1 − g/α − σ/β (review-W68-W69-N97 §3), with 0 mismatches. With s = −αh it gives back W69's original h ≥ β(1 − g/α), also with 0 mismatches. |
| 5 | Bookkeeping notes (⌈√n⌉ + 1 copies, domain [0, n − l), at most K + 1 intervals) | **correct** | These are the fixes from the previous report, now included. |
| 6 | The caveat that for unbounded coefficient sizes the test concerns the replacement polynomial | **correct** | As the previous report noted. |

## 5. The author's question: from logarithmic extension to a fixed fraction of the width, using persistence

**Short answer: not along this line.** A fixed fraction of the width does look within reach for the *population* statement. But no averaging statement, however strong, reaches the persistence of one start. There are three obstacles, in increasing order of severity.

1. **What W73's mechanism needs.** To reach k = cd digits you need \|E e(hX)\| ≤ e^(−c′m) for every h up to 8^(cm), not a power of m for h ≤ m. In W73's own terms, a positive share of the centres must be useful for every such h. (My derivation: at distance j from the right edge, the phase is fixed by the base-8 digits of the 2-adic number h·9^(−n), through θ_(j+1) ≡ (9/8)θ_j + a_j/8 (mod 1). This is a rational-base problem, and I did not search the literature on it.) The numbers are encouraging. own_beyond checks every h < 8^7 exhaustively. At n = 72 at least 61% of centres are useful, and the worst \|E\| is e^(−0.154n). At n = 120 the figures are 70% and e^(−0.184n). Square-root cancellation would be e^(−0.24n). No exceptional frequency appeared. This is a realistic proof target, and it would make W72's tables provably asymptotic at linear depth.
2. **The square-root barrier.** Uniform words number about φ^d. Even optimal cancellation (\|E\| ≈ φ^(−d/2)) controls the counts only down to scale 8^(−k) with k ≤ (d/2) log₈ φ ≈ **0.116d**. The mean count C̄(d, j) falls below one only at j ≈ **0.301d**. In the whole range an equidistribution argument can reach, the expected number of survivors is exponentially large. So it cannot show that none survive, and a persistent start needs survival at every j.
3. **Persistence is a single point at the one place averaging cannot see.** A persistent start R gives X_d = R/8^d, inside the interval [0, R·8^(−d)) next to 0. That interval also holds the excluded word R = 0 (all B), which persists in *both* systems: it is the mirror's positive cycle 5 → 7 → 10 and Collatz's negative cycle −7 → −10 → −5 (own_mirror). Any argument that excludes persistent R ≥ 2 must use R ≥ 2 pointwise, at the resolution of single integers. Counting over a neighbourhood of 0 cannot tell the two apart. In the project's work so far, R ≥ 2 enters pointwise in only one place: W66/W69's R_n − y₀ ≥ 1, through the Subspace Theorem. Equivalently, persistence fixes the real number ξ = R − y₀. The condition becomes the Mahler-type statement that ξ(9/8)^i/8 stays close to 0 modulo 1 for every i. The Flatto–Lagarias–Pollington-type spread bound (about 1/9 for the ratio 9/8) is too weak for that window (from memory, as in the previous report).

**Recommendation.** Present W72–W73 as a population result. If the author wants a fixed fraction, the target is obstacle 1, a uniform positive density of useful phases for h ≤ 8^(cn). Do not expect it to bear on persistence. For a single start, the W65–W69 line, which uses R ≥ 2 pointwise, is the only one in the project that applies.

## 6. Sign-blindness test (3n − 1 mirror: cycles through 1, 5 → 7 → 10, and 17)

- **Both documents hold word for word for the mirror.** With the shortcut map, the mirror's block coordinate v = (x − 5)/2 obeys the same 8v′ = 9v − e with e = v mod 8 ∈ {0, 1} (110 → e = 0, 101 → e = 1). Collatz's v = (x + 7)/2 obeys it too (101 → e = 0, 110 → e = 1). own_mirror checks this on 2,750 triples with an odd endpoint for each sign, with no exceptions. W73 is a statement about the uniform measure on words with no two consecutive 1s and this recurrence, so it is literally the same theorem for both signs.
- **No conflict with the mirror.** The mirror's cycle 5 → 7 → 10 is the constant word e = 0 at v = 0 (x = 5) and e = 1 at v = 1 (x = 7). These are exactly the residues R = 0 and 1 that W72/W73 exclude. Collatz's negative cycle sits at the same two residues (x = −7 and −5). The mirror's 17-cycle has 7 odd steps in 11 shortcut steps, below the 2/3 that the triple family needs, so it is not in the family. W73's limits (1/8 and 1/4) hold in both systems, and it says nothing about persistence. So nothing is claimed that fails for the mirror.
- **Where the sign would have to enter:** only through which residues stand for positive integers. In Collatz, R ≥ 2 means u ≥ 1. In the mirror, R = 0 and 1 are themselves positive (x = 5 and 7). W72 and W73 never use this, since the removed words carry weight about 2^(−m/2). This is the precise sense in which they are sign-blind.
- **Cycle thresholds:** W72, W73 and W69 §5 do not concern cycles and claim no threshold. F1–F6 and 2075 / 3781 / 28955 / 44247 are untouched. **3781 stays; there is no basis for 3781 → 2331.**

## 7. Corrections and suggestions for the author

1. W73 §1 or N100: say that the theorem is effective but certifies nothing at reachable widths. k = 1 enters the range only for m ≥ 8^10000, and m^(−δ) < 1/2 only for m ≳ 10^516. W72's finite agreement is evidence, not a consequence of the theorem.
2. W73 §2: "at most two words must be removed" can read "at most one (all B)", because R = 1 is the all-A word. This is cosmetic.
3. W69 §5: state the fixed-start hypothesis (x = 0) in the display. Or give the general form α(1 − h) ≤ g + (s + x)₊ + α(−(s + x))₊/β, which gives back W69's original dichotomy at s = βh.
4. W69 §5 (optional): note that s = 0 exactly gives h ≥ 1 − g/α. The 94.64% is the worst case over s ∈ [0, βh].
5. If a fixed fraction is pursued, the lemma needed is a uniform lower bound on the share of useful phases (|θ| ≥ 1/17) for all h ≤ 8^(cn) (section 5, item 1). own_beyond.c gives the finite profile to test any conjectured constant against.

## 8. Reproduction

All files are in experiments/reviews/review-W72-W73-N100/. docs/ holds the documents as fetched: W57 v1, W69 v3, W71 v1, W72 v3, W73 v1, W74 v1, N99 and N100. The .err files hold the /usr/bin/time -l statistics. Python 3.15.2 and Apple clang were used.

**Verbatim (verbatim/, the six W74 blocks, run unchanged in W74's order):**
- clang++ -O3 -std=c++17 -Wall -Wextra nested72.cpp -o nested72: no warnings. ./nested72 > nested72.txt took 3.4 s and 1.7 MB and wrote 2,478 lines.
- python3 groups72.py > groups72.txt (0.03 s). Every W72 and N99 number in sections 2 and 3 appears there, including "exponent 0.0005838868379118349".
- python3 -m unittest test_nested72 test_groups72 → unittest.out: **Ran 6 tests … OK** (0.4 s).

**Own (own/):**
- own_enum.c → own_enum.txt (74 s wall, 34 s CPU, 42 MB). This is an independent enumeration of every legal word of width 2–38. It computes each start from the closed form R_d = Σ e_i 8^i 9^(−i−1) (mod 8^d), with 9^(−1) taken modulo 2^128 by Newton's method, rather than by digit lifting. It then replays all d letters from that start, checking each one, and extends the same start until it fails. **Its histogram, including every least start, is identical to nested72.txt on all 2,478 lines** (diff empty).
- own_w73.py → own_w73.out (5.6 s): (a) the closed form and phase sum, 600 exact checks; (b) the integer relation, the lower bound and the omitted positions, 4,381 positions; (c) the §2 conversion, 600 checks; (d) exact E e(hX) by transfer matrix, checked against brute force, and the κ^(b/4) bound in 3,600 cases with no violation and a largest ratio of 0.07; the completion count with no violation; (e) the run-length bound with no violation; (g) the constants ρ = 17.65485, κ = 0.9931892, δ = 0.0005838868, 0.3010905, 0.2963499, 0.4795042, C̄(38, 2) = 4,186,160.83 and the square-root barrier 0.11571. All failure counts are 0.
- own_beyond_gen.py and own_beyond.c → own_beyond_72.out and own_beyond_120.out (8.6 s and 5.5 s): an exhaustive scan over 1 ≤ h < 8^K for K ≤ 7. Per K it gives the fewest useful interior centres and the largest \|E e(hX)\| (section 5, item 1). n = 72: at least 0.611·n useful, and the worst \|E\| = 1.49·10^(−5) = e^(−0.154n). n = 120: at least 0.700·n, and the worst \|E\| = 2.46·10^(−10) = e^(−0.184n).
- own_mirror.py → own_mirror.out: the block recurrence for both signs, the placement of the 3-cycles at v = 0 and 1, and the parity count for the 17-cycle (section 6).
- own_w69s5.py → own_w69s5.out: the W69 §5 case analysis against the display (206,763 grid points with no mismatch) and the consequences and consistency checks of section 4.

## 9. Plain-language summary

1. W72 counts, among all starting numbers of a given size, how many keep working for a few more steps. Every count is right. My own program, which works in a different way, gets identical tables.
2. The next-step success rate is close to 1/8 after an A and 1/4 after a B. W73 proves these are the exact limiting values as the numbers get longer. The proof is correct, including the four steps the author asked about.
3. The proof needs widths far beyond anything computable before it says anything, so the finite tables are evidence, not consequences of the proof.
4. W69's new section 5 is correct. It needs the assumption "one fixed starting number", which should be written into the formula.
5. All of this works the same for the 3n − 1 variant, which has loops. Its loop sits exactly at the trivial starting value that both systems exclude. So none of this can prove Collatz by itself, and none of it claims to.
6. Averages over all starts cannot reach a single persistent start: even perfect averaging stops at about 12% of the width, while the question needs all of it. Nothing here concerns loops, so the project's loop thresholds stay as they are (3781 stays).
