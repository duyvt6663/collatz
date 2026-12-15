# Referee report: a linear drop in first-arrival time on an odd step (W220, W221), answering note #1334

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W220 v1 ("An odd step can erase a linear number of steps"), W221 v1 ("Replay the odd-step certificate"), map items N308 and N309 (revision 1190), and the request in note #1334 on N309. I read W218 v2 and my earlier report review-W217-W218.md for context, and review-regroup-N174-N243.md for the gating tests. I wrote no map items, docs or notes.
**Evidence:** both W221 scripts and N308's replay, extracted verbatim and run unchanged, plus four independent scripts of my own (section 5). Each run is light: all of them finish in under a minute except one control script, which took about 9 minutes and under 200 MB.

## 0. Verdict in one paragraph

**The odd-edge proof is correct, and every number the author asked about reproduces exactly.** I recomputed the small comparison values at the cut. The only cuts with value at most 8 are (s, r, M) = (36, 1, 1), (37, 3, 2) and (38, 5, 4). I found them first with the author's pruning and then with no pruning at all (16.4 million nodes through 52 inverse steps). They are the states X, 2X + 1 and 4X + 1. The proof's one unstated step is that the cut values follow a forward 3x+1 orbit, and it holds.

In plain words, W220 shows the following. At every large cutoff Y there are exponentially many odd numbers H that the starts 1..Y reach late: no earlier than about 1.58·c·log₂Y steps. Yet the next number, Z = (3H + 1)/2, is reached in exactly 35 steps by a different route. So a single odd step can "lose" a number of steps that grows like log Y. The path the authors exhibit has no two halvings in a row, so the W218 shortcut test cannot explain these losses. Checking exact arrival times gave 45 → 35 at Y = 2^62, 53 → 35 at Y = 2^71 (as claimed) and, in my own extra case, 59 → 35 at Y = 2^80. In all three the exhibited path, which has no double halving, is in fact a shortest path.

**What this does not do.** It is a statement about bookkeeping of first arrivals, not about cycles or escape. The 3n−1 mirror shows the same large drops, and W220 claims nothing that would fail there. **No threshold changes:** W220 proposes none. The Lean bounds (2075, 3781, 28955 and 44247 × 2^60) are untouched, and nothing here supports a replacement such as 3781 → 2331.

## 1. W220 v1: claims and verdicts

Notation: T is the shortcut map. d_Y(v) is the least number of steps by which some start 1 ≤ s ≤ Y reaches v. α = log₂3 and μ = log_{3/2}(4/3).

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | §2 base merger. X0 = 128,776,921,083 follows word P (37 steps, 24 odd, no "00") through H0 = 176,419,688,953 at step 36 to Z0 = 264,629,533,430. U0 = (3X0 + 11)/4 = 96,582,690,815 follows Q (35 steps, 23 odd) to Z0. Every prefix of P has pure multiplier ≥ 9/8, and H0 is odd. | **correct** | Recomputed directly. The minimum prefix multiplier is exactly 9/8. Q does contain "00", but Q is the rival route, and the doc's claim concerns the original route P only. |
| 2 | §2 lifts. With X = X0 + 2^37 t: H = H0 + 2·3^23 t and Z = Z0 + 3^24 t, and U's 35 decisions are kept. | **correct** | Standard parity-vector affinity. Checked for every t < 400. |
| 3 | §3 branch independence. While the power of 3 in M is not used up (h < 24 for Z, h < 23 for H), whether a node has an odd predecessor does not depend on t. | **correct** | The state changes by M·2^37·t = 3^{24−h}2^s t for Z, and by 3^{23−h}2^{s+1} t for H. Both are multiples of 3 while h is below the limit. The largest h at a branching node is 21 (Z) and 22 (H). |
| 4 | §3 finite table. Z: 1,764 nodes with M ≥ 1 and 0 < r ≤ 7M. H: 2,022 nodes with M ≥ 1 and 0 < r ≤ 6M. | **correct** | Reproduced exactly with my own iterative code. The largest r/M is 6.243 on the Z tree and 5.99988 on the H tree. The H bound is tight (margin 1.2·10⁻⁴), but it is checked in exact rationals, so this is fine. |
| 5 | §3 pruning. Stop when (r + 1)(2/3)^j > 8 (Z) or > 9 (H). An odd inverse multiplies r + 1 by 2/3, an even inverse does not lower it while r > 0, and the bound on r/M persists. | **correct** | Re-derived: (2r − 1)/3 + 1 = (2/3)(r + 1), and 2r + 1 ≥ r + 1. Then (2r − 1)/3 ≤ 7·(2M/3) whenever r ≤ 7M. A pruned Z branch keeps r > 7, so M > 1. A pruned H branch reaches the cut with r ≥ 9 and M > 4/3. |
| 6 | §3 the small cuts at h = 23 with r ≤ 8 are exactly (36,1,1), (37,3,2) and (38,5,4). | **correct** | Reproduced with pruning, and again **without any pruning** through s ≤ 52 inverse steps (16,449,394 nodes): the same three cuts, minimum M = 1, minimum r = 1. All cut values of r are integers. The three cuts are the states X, 2X + 1 and 4X + 1. The first is the original route's own start. |
| 7 | §3 "Why the finite check suffices": past the cut, M(X − 1) is an integer, r is an integer ≥ 1, r ≤ 6M, and M < 1 would force r ≤ 5. The orbits of 1–5 stay in {1, 2, 3, 4, 5, 8}, so only the three listed cuts can occur, and none of them lets M < 1. | **correct with fix (exposition)** | The step the doc leaves implicit is this: applying the inverse branches to r is applying the inverse branches of T (an even inverse gives 2r, which is even; an integral odd inverse gives (2r − 1)/3, which is odd). So r_cut = T^k(r_node), and M_node/M_cut is the inverse of that forward segment's pure multiplier. Given this, the three cases check: from cut 1, 2^k/3^o ≥ r_node ≥ 1 because the additions are nonnegative; cut 3 is reached only from 3 itself; cut 5 is reached only from 5 (×1) or 3 (×2/3, giving M = 8/3). Two sentences should be added: one stating the orbit identity, and one noting that a cut with r > 8 has r ≥ 9, which is not in {1, 2, 3, 4, 5, 8}. |
| 8 | (1): if U ≤ Y < X and X ≡ 1 mod 3^p, then d_Y(Z) = 35 and d_Y(H) ≥ 37 + ⌈αp⌉. | **correct** | At the (23 + p)-th odd inversion, M = 2^{s−36}/3^p ≥ 1, so s ≥ 36 + ⌈αp⌉, and that state is still ≥ X > Y. *Control (residue_control.py):* over 1,499 values of t with Y = X − 1, there are **0 violations**. The bound is **attained** at p = 0 (37) and p = 1 (39). The observed minimum then rises with p (42, 45 and 47 at p = 2, 3, 4), and for p ≥ 5 no start exists within the bound plus 40 steps. So the delay really comes from the residue X ≡ 1 mod 3^p. |
| 9 | §4 construction with word 1^m(10)^pP: X − 1 = (3/4)^p((3/2)^m(x + 1) − 2), so 3^p divides X − 1; 1.32 ≤ R ≤ 1.76; x ∈ (2Y/3, Y); all positive-time states exceed Y; no "00". | **correct** | Each "10" pair maps y − 1 to (3/4)(y − 1). If the least m gives R > 1.76, then R < 1.98, and multiplying by 3/4 lands in [1.32, 1.485]. At the junctions, 1^m is followed by "10", each "10" by "1" (the start of the next pair or of P), and P ends in "1" at H. So the path x → … → H has no consecutive halvings. lift.py asserts all of this at six sizes, and my exact_times.py re-checks the parity strings at three sizes. |
| 10 | Count ≫ 2^{(1−(2+μ)c)b} distinct H; 36 + αcb − O(1) ≤ d_Y(H) ≤ (2+μ)cb + O(1); the drop coefficient can approach α/(2+μ) = α − 1. | **correct** | 2 + μ = log 3/log(3/2), so α/(2+μ) = log₂(3/2) = α − 1 = 0.58496. The interval of admissible x has length ≫ Y, and the word fixes one residue mod 2^n with n = m + 2p + 37. |
| 11 | §1 example at Y = 2^71: d_Y(4043436124054259293537) = 53 and d_Y(6065154186081388940306) = 35. | **correct** | Reproduced by W221's search and by my own breadth-first inverse search (different code). Also 45 → 35 at Y = 2^62. My extra case, the p0 = 8 instance at Y = 2^80, gives d_Y(H) = 59 against a claimed lower bound of 50, and d_Y(Z) = 35. |
| 12 | Scope: W218 cannot flag a shortest route to H extended by this odd edge. This is "a second way to lose arrivals", with no bound on paths that avoid both mechanisms. | **correct** | The new edge is odd, so it cannot complete W218's "two halvings after a run". Any W218 turn on an earlier prefix would shorten the route to H, which contradicts minimality. The statement is close to definitional, but it is the right point: a detector of lost arrivals built only from "00" turns is incomplete. |
| 13 | N309 summary | **correct** | It matches W220, including "No upper bound on all survivors". The title's "the exhibited path" is accurate. In the three computed cases the exhibited path is also a shortest path. That is not proved in general, and the doc says so. |

**N308 (dependency).** W220's proof is self-contained: it borrows only N308's construction pattern, not its lemmas. I ran N308's replay verbatim. All assertions pass, and it prints the four W211 rows and the cutoff samples (65536: 2 1; 100000: 3 3; 262144: 13 6). I did not re-referee N308's proof.

## 2. W221 v1 (the replay)

| # | Claim | Verdict | Note |
|---|---|---|---|
| 1 | proof.py output: "base and lifts OK / Z nodes 1764 / H nodes 2022 small cuts [(36,1,1),(37,3,2),(38,5,4)]" | **correct** | Identical output, verbatim run, 0.3 s. |
| 2 | lift.py: the exact arrival at H is 45 and 53 in the first two instances, dropping to 35; bounds only after that | **correct** | Identical output, 0.8 s. The pre() pruning (z + 1)·2^n > (Y + 1)·3^n is the valid maximum-growth bound, and skipping the doubling at multiples of 3 above Y is safe. LB = 37 + bit_length(3^p) equals 37 + ⌈αp⌉. |

## 3. The 3n−1 mirror (sign-blindness test)

**The proof does not transfer verbatim, and the sign enters at one identifiable place: the small-orbit step of §3 (claim 7).**

- For 3x+1, the orbits of r = 1..5 contain only the cycle {1, 2}. Its inverse multiplier is 4/3 ≥ 1, and the additions are nonnegative, so M cannot fall below 1 past the cut.
- For 3x−1, the odd step fixes 1 (inverse multiplier 2/3), and the cycle 5 → 7 → 10 → 5 has inverse multiplier 8/9. Going around either repeatedly drives M below 1. The lemma "M ≥ 1 through 23 + p odd inversions" therefore fails as written.
- The arithmetic setup also changes. A "10" pair contracts toward −1 instead of 1, so the residue condition becomes X ≡ −1 mod 3^p.

**The conclusion, however, does not separate the two maps, and it does not need to.** First-arrival drops on odd edges are equally common for the mirror (mirror_drops.py, exact forward layers):

| b (Y = 2^b) | largest odd-edge drop, 3x+1 | largest odd-edge drop, 3x−1 |
|---|---|---|
| 14 | 15 | 34 |
| 16 | 8 | 29 |
| 18 | 45 | 32 |

W220 says nothing about cycles or divergence, so passing the mirror test is not a defect. It does mean the result **cannot** contribute to excluding either.

## 4. Gating tests (review-regroup-N174-N243) and scope

1. **Normalisation control:** not applicable. W220 fits no constants and makes no complexity claim.
2. **Shuffled / mechanism control: passed.** The delay is caused by the true arithmetic residue X ≡ 1 mod 3^p (claim 8). When the residue is absent (p = 0), the bound 37 is reached exactly. When it is present, the minimum rises at least as fast as the proof says.
3. **Two-sided reality control:** both maps show large drops (section 3). So the result limits a *method*, namely detecting lost first arrivals by "00" turns alone. It cannot be what forces descent.

**What W220 shows.** The W218 mechanism is not the only way first arrivals are lost. Exponentially many states lose about (α − 1)·b steps (in the limit) on a single odd step, along a route with no double halving.

**What it does not show.** It gives no bound on the survivors, no empty layer, and nothing about cycles or escape. Its guaranteed coefficient α − 1 ≈ 0.585 per bit is also far below what finite data show: a drop of 45 at b = 18 is about 2.5 per bit. It is an existence result, not an extremal one.

**Thresholds.** None is claimed and none changes. The Lean F1–F6 thresholds (2075, 3781, 28955, 44247 × 2^60) are unaffected, and nothing here bears on 3781 → 2331.

**Prior art.** W220 makes no novelty claim, so I did no search.

**The next test that could invalidate it.** The proof is a finite certificate plus an elementary argument, so the falsifiable core is inequality (1) at larger p.

- Compute exact d_Y(H) for lift.py's p0 = 12 and p0 = 20 instances (lower bounds 58 and 69). A start found below the bound would refute (1). This needs a compiled backward search: roughly (4/3)^60 to (4/3)^70 nodes before pruning.
- Separately, a second reader should confirm the orbit identity in claim 7, the one unstated step. I re-derived it and found no gap.

## 5. Reproduction

All files are in experiments/reviews/review-W220-W221/: the author's material in author/ (verbatim copies of W220 v1, W221 v1, N308 and N309, and the three scripts), mine in mine/, and outputs in out/. Python 3, no packages.

| Script | Source | Output |
|---|---|---|
| author/proof.py | W221 §1, verbatim | base and lifts OK; Z nodes 1764; H nodes 2022, small cuts [(36,1,1),(37,3,2),(38,5,4)] (0.3 s) |
| author/lift.py | W221 §2, verbatim | six instances (p = 3, 6, 8, 13, 20, 51); first H 45 at Y = 2^62 and 53 at Y = 2^71; all assertions pass (0.8 s) |
| author/n308_replay.py | N308 replay, verbatim | four W211 rows; 65536: 2 1; 100000: 3 3; 262144: 13 6; selected thresholds (12, 6), (19, 5), (16, 5); all assertions pass |
| mine/cut_check.py | independent | out/cut_check.txt: the base and lifts for t < 400; node counts 1764 and 2022 with 0 violations; largest r/M 6.243 (Z) and 5.99988 (H); **unpruned** Z tree (124,134 nodes, min M 9/8) and H tree through s ≤ 52 (16,449,394 nodes, the same three cuts); orbits of 1–5 in {1,2,3,4,5,8}; α/(2+μ) = α − 1 (57 s) |
| mine/exact_times.py | independent breadth-first inverse search | out/exact_times.txt: Y = 2^62: d(Z) = 35, d(H) = 45; Y = 2^71: 35 and 53; Y = 2^80: 35 and 59 (bound 50); no "00" from x to H in all three |
| mine/residue_control.py | independent control | out/residue_control.txt: 1,499 values of t with Y = X − 1; d(Z) = 35 always; 0 violations of (1); minimum d(H) 37, 39, 42, 45, 47 for p = 0..4 (bounds 37, 39, 41, 42, 44). (About 9 minutes, over the 2-minute guide. One display bug: for p ≥ 5 every value was unresolved within the bound plus 40, though the "unresolved" counts printed for p = 5, 6, 7 read 3, 0, 0.) |
| mine/mirror_drops.py | independent | out/mirror_drops.txt: the largest odd-edge drop for 3x+1 versus 3x−1 at b = 14, 16, 18 (table in section 3) |
