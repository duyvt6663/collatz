# Referee report: the crossings-of-powers-of-two proof map (W25, W26; N67, N69)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W25 v4 ("A proof map for Collatz through crossings of powers of two"), W26 v1 ("Reproduce the crossing graph and the direct trajectory checks"), map items N67 and N69 (map revision 852), and the author's request in note #683 on N67 (check W25's rotation and wrap gap, the branch-cut count and the quadratic first-hit bound; W26 supplies tests; N69's arrival bound is exploratory). I read the format and gates in `review-N13-cycle-lemma.md`, `review-W11-N48.md` and `review-W13-W16.md`. I wrote nothing to the map, documents or notes.
**Evidence:** W26's two files extracted verbatim and run unchanged, plus independent scripts of my own (section 6). All of it is light compute (the slowest run is 72 s, under 100 MB of RAM).

## 0. Verdict in one paragraph

**The proved part of W25 is correct, and every number in W25, W26 and N69 reproduces exactly. No threshold is claimed, so nothing changes in the project's thresholds.** In plain words: W25 marks the moments when a Collatz path jumps past a power of two and stays up for a while ("retained crossings"). It proves, without assuming anything, that every path keeps meeting such marks until it reaches 1. It also proves that the next mark is at most one level higher and can be found in about k² odd steps. The key step, that no loop can sit between two neighbouring powers of two, is a clean argument. It uses the "+1" in 3n+1 at exactly one place and correctly admits the 3n−1 loop 5 → 7 → 5. I checked the rotation, the wrap gap (3G+1)/4, the pre-wrap gap 2G/3, the exponent count L−3, the identity (2^L − 3^K)G = 3^(K−1), the single-cut / k+1 itinerary count, the 2k+1 run bound, the 3k+1 stage bound, the quadratic budget, the sparseness bound and the 2^k − 1 family. Each step holds. **But what remains is the whole Collatz problem.** W25 says this itself: its two open claims ("no loop of marks", "no endless climb") are exactly "no nontrivial cycle" and "no divergent orbit" restated on the graph. N69's bound R(k,h) ≤ 2^(k−h) is a data-chosen conjecture. It holds in every test I ran: k = 2..28 exhaustively, the 3n−1 mirror for k ≤ 26, and 43 record-climbing paths up to 61 bits. But it is unproved, it is sign-blind, and proving it would already prove that no path escapes to infinity. The most useful extra finding is a mirror warning: under 3n−1 the 17-cycle carries exactly **one** mark (25). So the mirror graph has a one-vertex self-loop 25 → 25 at a single level. Section 1 rules out loops of the *path* inside one band, not loops of *marks* at one level. Any "no loops" argument must handle that case and must use the sign.

## 1. What is proved, what is conditional, what is open

| Ingredient | Where | Status |
|---|---|---|
| Section 1: no cycle of the odd map with max < 2·min, except {1} | W25 §1 | **Proved, elementary, unconditional.** Re-derived line by line (section 2 below) and tested on 81 small cycles of the maps (3x+q)/2^v. |
| Section 2: next retained crossing (or 1) always exists, at level ≤ k + [x retained], within 1 + Σ_{j=2}^{k+1}(3j+1) odd moves, excursion < 3^(level) | W25 §2 | **Proved, unconditional**, given §1. Verified for every odd input at levels 2..22. |
| Section 3: |P_k| ≤ (1+t)^k t^(−β(k−2)) = O(2^(0.949956k)) | W25 §3 | **Proved.** It beats the trivial count of candidates only from k = 92 (k = 42 for the exact binomial sum). |
| Section 4: 2^k − 1 gives ≥ ⌊k/12⌋ successive one-level rises | W25 §4 | **Proved**; checked for k = 12..300. |
| Reduction: Collatz ⇔ (no loop of labels) ∧ (every start level eventually has no higher first arrivals) | W25 "What a complete proof would have to do" | **Proved, and correctly labelled an equivalence.** Each open half is equivalent to a standard open half of Collatz (section 3 row 7). |
| R(k,h) ≤ 2^(k−h) | W25, N69 | **Conjecture**, data-chosen, labelled exploratory. Not used by any proof. |
| Any new verification threshold, cycle-length bound or Lean statement | — | **None claimed.** Nothing here touches F1..F6 in Collatz/Cycles.lean or the units 2075, 3781, 28955, 44247. |
| Prior art | — | W25 makes no novelty claim ("This note makes no priority claim"; it cites Monks–Monks–Monks–Monks for sufficient sets), so I did no literature search. |

## 2. W25 §1: why a loop cannot hide inside a single band (the author's first request)

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | In a cycle with min M, max A < 2M, every odd step divides 3x+1 by 2 or 4; K = 1 forces M = 1 | **correct** | (3A+1)/8 < (6M+1)/8 < M excludes divisor 8. Divisor 2 needs 3x+1 < 4M, divisor 4 needs 3x+1 ≥ 4M, so the branch is set by one threshold. K = 1 gives (2^L − 3)M = 1. |
| 2 | Both branches occur; within a branch order is kept; upper images lie below lower images, because (3A+1)/4 < (3M+1)/2 | **correct** | The inequality is A < 2M + 1/3, implied by A < 2M. *Note for any generalisation:* for 3x+q it becomes 3A < 6M + q. This is automatic for q = ±1 (A odd), but fails for q ≤ −5. My test found the 3x−17 cycle 73 → 101 → 143 → 103 → 73 (A = 143 < 146), which is not a rotation and violates the identity. |
| 3 | The permutation of the sorted list is a rotation; a single cycle, hence also on cyclic adjacent pairs | **correct** | Lower block → top positions in order, upper block → bottom positions in order. That is i ↦ i + (K − p) mod K, one cycle because the dynamics is one cycle. |
| 4 | Wrap pair (A, M) ↦ adjacent pair with gap (3G+1)/4, G = 2M − A | **correct** (requested) | U(A) = (3A+1)/4 is the top of the lower image block and U(M) = (3M+1)/2 the bottom of the upper one. Difference (6M − 3A + 1)/4 = (3G+1)/4. |
| 5 | Pre-wrap pair is ((2A−1)/3, (4M−1)/3), gap 2G/3 | **correct** (requested) | These are U⁻¹(A) on the divisor-2 branch and U⁻¹(M) on the divisor-4 branch: the largest lower input and the smallest upper input, hence adjacent. |
| 6 | The K − 2 intermediate steps use one divisor per pair, with exponents summing to L − 3 | **correct** (requested) | The first entries of the K cyclic pairs are all K inputs, with exponent sum L. The two omitted pairs have first entries A (exponent 2) and (2A−1)/3 (exponent 1). For K = 2 the formula still holds (L = 3, G = −3, impossible). |
| 7 | (2^L − 3^K)G = 3^(K−1) ⇒ 2^L = 3^K + 1 ⇒ contradiction mod 8 for L ≥ 3 | **correct** | G > 0 and 2^L − 3^K is prime to 3, so it equals 1. L ≥ 3 because both branches occur. *Decisive test:* across 81 cycles of (3x+q)/2^v (odd q, |q| ≤ 61, 3 ∤ q, starts < 20,000) with A < 2M, exponents in {1,2} and 3A < 6M + q, the general identity (2^L − 3^K)G = q·3^(K−1) held in every case and the permutation was always a rotation. For q = +1 the only such cycle is {1}. |
| 8 | Mirror control: 3x−1 has 5 → 7 → 5 inside the 3-bit band, and the identity with −3^(K−1) is satisfied | **correct** | (8 − 9)·3 = −3. The minus identity gives 3^K = 2^L + 1, so (K, L) = (2, 3), G = 3: **{5, 7} is the only nontrivial in-band 3x−1 cycle.** That matches the brute force. |

## 3. W25 §§2–4 and the reduction (the author's second and third requests)

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | The band map F is injective, maps [B/2, B) into itself, and has one cut. A true odd step with the other divisor leaves the band | **correct** | Branch images [(3B+2)/4, B) and [B/2, (3B+1)/4) are disjoint. Divisor 2 where F uses 4 gives ≥ B; divisor ≥ 4 where F uses 2 gives < B/2; divisor ≥ 8 always leaves downward. |
| 2 | At most k+1 itineraries of length k (branch-cut count) | **correct** (requested) | The itinerary changes only where some F^i(y) hits the cut, i < k. F is injective, so each depth adds at most one point: ≤ k cuts, ≤ k+1 intervals. |
| 3 | One word of total exponent s ≥ k fixes the start mod 2^(s+1); at most one start in the band | **correct** | The exact-valuation class is one residue class mod 2^(s+1), and the band has length 2^(k−1) < 2^(s+1). Brute force: no word was ever shared. |
| 4 | A run of m odd inputs inside the band has m ≤ 2k+1 | **correct** | The m − k starts with k moves left are distinct by §1, so they have distinct words, and there are at most k+1 words. *Observation:* the bound is very loose. The longest run for levels 2..22 is 14 (at k = 21). No 3n+1 run ever reached k+1, so the word count is never actually needed in that range. Under 3n−1 the run is unbounded only at k = 3 (the {5, 7} cycle); every other band respects 2k+1. |
| 5 | An upward exit from an unretained input drops to ≤ B/2 within k shortcut steps, with no retained crossing at a higher level in between | **correct** | A higher crossing y at level l > k at time i < j would need T^(j−i)(y) > 2^(l−1) ≥ B with j − i ≤ k < l, contradicting T^j(x) ≤ B/2. A retained input re-entering at level k simply ends the edge (allowed). |
| 6 | Stage ≤ 3k+1 odd moves; excursion < 3^k; edge budget 1 + Σ_{j=2}^{k+1}(3j+1) = O(k²); next level ≤ k+1 (quadratic first-hit) | **correct** (requested) | T^j(x) + 1 ≤ (3/2)^j(x+1) holds step by step. A retained x gives U(x) = (3x+1)/2 < 2B. *Exhaustive check, every odd input at levels 2..22:* no budget, level or excursion failure. The largest edge used 70 odd moves at k = 22, at most 9.7% of the budget. The largest stage was 21 against 3k+1 = 64. The bound is for **one edge**, as W25 says. |
| 7 | "These two claims together are equivalent to Collatz" | **correct** | Each half is equivalent to a classical half. **No loops ⇔ no nontrivial cycle**: every cycle carries a label by §§1–2, and a label loop is an orbit cycle. **Eventual extinction for every start level ⇔ no divergent orbit**: an unbounded orbit meets every higher level, and P_k is finite. The graph is a faithful, computable bookkeeping device. It transfers no difficulty away. |
| 8 | Section 3: 3^u > 2^(k−2), at most one start per parity word, |P_k| = O(2^(H₂(β)k)), H₂(β) ≈ 0.949956 | **correct with caveat** | Every member of P_k for k ≤ 28 satisfies 3^u > 2^(k−2). β, t and H₂ reproduce to 6 digits. *Caveat:* the Chernoff form is below the trivial candidate count 2^k/12 only for k ≥ 92 (exact binomial sum: k ≥ 42). Observed growth is |P_k| ≈ 2^(0.893k) (k = 20..28). "Sparse" is true only asymptotically. W25 correctly says it bounds fresh labels, not inherited ones. |
| 9 | Section 4: T^i(2^k−1) = 3^i 2^(k−i) − 1; ≥ ⌊k/12⌋ successive +1 edges; no uniform climb constant | **correct** | (9/8)^j 2^(k+j) − 1 > 2^(k+j), 3^k − 1 > 2^(3k/2), i + 2l ≤ 5k/2 all check. On a strictly increasing stretch the only crossing at each level is the last input below the next power of two. For k = 12..300 the chain length is ≥ ⌊k/12⌋, and in fact ≥ 0.188k. |
| 10 | Example: 27 retained, 31 two odd moves later, graph 27 → 31 → … → 719 → 23 → 1 | **correct** | Reproduced. 41 is not retained, because U(41) = 31 < 64. |
| 11 | Wording: "Why a loop cannot hide inside a single band" next to "A loop can have several different levels" | **correct with fix** | §1 excludes **orbit** cycles inside one band. It does **not** exclude a **label** loop whose labels all sit at one level while the path wanders across several bands. The mirror shows this happens: under 3n−1 the 17-cycle (levels 5–7) carries exactly one label, 25, so its graph has the self-loop 25 → 25 at level 5. Say explicitly that single-level label loops remain open. |

## 4. W26 (reproduction) and N69 (exploratory arrival bound)

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | Census rows k = 5..20 (all upward exits, retained, up/same/down edges, longest edge) and the compact paths of 7, 27, 31, 703, 837799 | **correct** | Script run unchanged: identical output, 3.9 s. |
| 2 | Nine unit tests pass | **correct** | All 9 pass (21–72 s depending on machine load, 56 MB). The tests check what they say. `flat` only returns the two factors and does not itself test the identity; my section 2 test does. |
| 3 | 87,382 ports and 13,682 retained at 20 bits; first arrivals 13682, 5117, 1982, 811, 364, 165, 77, 37, 13, 5, 2, 2, 1, 0 | **correct** | Reproduced by my own C program, which shares no code with W26. It replays each full shortcut orbit to 1 and records the first label above the running record. The program also confirms that no label level is ever skipped. |
| 4 | R(k,h) ≤ 2^(k−h) for k = 2..23 | **correct (finite)**; **extended to k = 28** | It holds for every k ≤ 28. It is tight only at k = 5, h = 5 (the chain 31 → … → 719). For k ≥ 8 the slack is ≥ 4.4 bits, and ≥ 7 bits from k = 23, so the test is weak exactly where it matters (h near k). Largest climbs h_max(k): 12 at k = 20, 20 at k = 27, 19 at k = 28. |
| 5 | Implicit: the bound would exclude escape | **correct, but it is no easier than no-divergence** | R(k, k+1) = 0 for all k already implies that no orbit diverges. So proving the bound is at least as hard as one half of Collatz. *Decisive tests that could have refuted it:* (a) 43 path-record starts up to 61 bits. Their largest later-label level minus twice an earlier label level is at most 0. The 61-bit record 1980976057694848447 climbs from label level 61 to 113 (h = 52 < 62), while its odd peak is at level 125: labels lag the peak by about 12 levels. (b) The 3n−1 mirror, k = 2..26 (orbits stopped at its cycles), also satisfies the bound with almost identical counts. The bound is **sign-blind**, as W25 says ("It would not exclude a loop"). |
| 6 | 2^k − 1 forces arbitrarily many upward edges; no scale-independent climb limit | **correct** | See section 3, row 9. |

**First invalid implication in W25, W26, N67 or N69:** none.

## 5. The sign-blindness test

- **§1 is sign-sensitive, in the right place.** The sign enters only in the wrap gap: (3G+1)/4 versus (3G−1)/4. That turns the right side into +3^(K−1) or −3^(K−1). The plus case has no solution with K > 1. The minus case has exactly one, {5, 7}, and it is the real mirror loop.
- **§2 holds verbatim for 3n−1 except where it calls §1.** It fails only in the band k = 3: the run there is unbounded, and 5 and 7 carry no label (W26 test, and my run). So "a next crossing always exists" correctly fails for the mirror at {5, 7} and nowhere else up to k = 22.
- **§§3–4 and N69 are sign-blind.** Counting and climbing statements behave the same for both signs (mirror R-table in section 6). They cannot tell the two rules apart, and they do not try to.
- **The open "no loops" claim fails for the mirror.** The 17-cycle gives the label loop 25 → 25. So any proof of it must use the +1, and in a part of the argument W25 does not yet have. Since the label loop can sit at one level while the path spans several bands, §1's single-band argument cannot be reused directly.
- **The open "escape" claim** cannot be tested by the mirror (3n−1 has no known divergent orbit either). Reviewer D's warning from earlier reports still applies: a real 3n+1 counterexample would be huge, so small mirror loops do not exercise any size-dependent step.

## 6. Reproduction

All files are in `experiments/reviews/review-W25-W26-N67-N69/`.

| Script | What it does | Output (file) | Result |
|---|---|---|---|
| `verbatim/crossings.py`, `verbatim/test_crossings.py` | W26's code, extracted byte for byte from W26 v1, run unchanged (Python 3.15.2) | `out_verbatim_crossings.txt`, `out_verbatim_unittest.txt` | 9/9 tests OK; census and frontier rows exactly as W26/N69 state |
| `frontier.c` (mine) | Builds P_k by brute force from the definition, replays every orbit to 1, records first labels above the record, computes R(k,h) and checks the bound and §3's 3^u > 2^(k−2). Optional 3n−1 mode | `out_frontier_plus.txt` (k = 2..28, 11 s), `out_frontier_minus.txt` (k = 2..26) | k = 20 row identical to N69; bound holds for k ≤ 28 (plus) and k ≤ 26 (minus); no level skipped; no §3 violation |
| `sec2.c` (mine) | Every odd input at levels 2..22, both signs: in-band run lengths, word uniqueness, edge cost against the budget, next level, excursion against 3^level, stage length against 3k+1 | `out_sec2_plus.txt`, `out_sec2_minus.txt` | Plus: zero failures; max run 14, max edge 70 moves (≤ 9.7% of budget), max stage 21. Minus: unbounded run only at k = 3 |
| `sec1_cycles.py` (mine) | All odd cycles of (3x+q)/2^v for odd q, |q| ≤ 61, 3 ∤ q, starts < 20,000; for those with A < 2M checks rotation and (2^L − 3^K)G = q·3^(K−1) | `out_sec1_cycles.txt` | 81 cycles; 0 failures under the stated hypotheses; q = +1: only {1}; q = −1: only {1}, {5, 7}; the single exception (q = −17, {73, 101, 143, 103}) violates 3A < 6M + q, as the derivation predicts |
| `sec3_sec4.py` (mine) | β, t, H₂(β); Chernoff and exact word counts against |P_k| and 2^k/12; 2^k − 1 chains for k = 12..300 | `out_sec3_sec4.txt` | H₂ = 0.949956; the bound beats the trivial count from k = 92 (exact: 42); |P_k| ≈ 2^(0.893k); chains ≥ ⌊k/12⌋ (min ratio 0.188) |
| `path_records.py`, `record61_levels.py` (mine) | Label levels along 43 path-record orbits (the standard-map maximum is recomputed, so a misremembered record shows up as a mismatch; one of my remembered maxima, for 77566362559, was wrong, which does not affect the test) | `out_path_records.txt`, `out_record_levels.txt` | No orbit climbs from label level k to 2k+1; the largest excess is 0 (the 31 → 719 chain) |
| `minus_labels.py` (mine) | Labels on the 3n−1 cycles | `out_minus_labels.txt` | {5, 7}: none; 17-cycle: only 25 (a self-loop in the mirror graph) |

## 7. Corrections for the author

1. **W25 §1 title / "Exclude loops":** add one sentence: §1 rules out orbit cycles inside one band, not label loops at one level. Under 3n−1 the 17-cycle gives the single-label loop 25 → 25.
2. **W25 §3:** say that the O(2^(0.95k)) bound is below the trivial candidate count only for k ≥ 92 (k ≥ 42 with the exact binomial sum). Observed growth is about 2^(0.89k).
3. **W25 / N67 framing:** keep the explicit statement that the two open claims are exactly "no nontrivial cycle" and "no divergent orbit" on the graph. The reduction is a correct reformulation with computable edges, not a reduction in difficulty.
4. **N69:** record that the bound now holds for k ≤ 28 and for the mirror. Note that its slack is ≥ 4 bits for every k ≥ 7 (it is 0 only at k = 5, and 2–3 bits at k = 3, 4, 6), and that it implies no-divergence, so a proof of it would be a major result in itself.
5. **Thresholds:** none of these documents proposes or changes a verification threshold. W09/W17 need no update from this review.
