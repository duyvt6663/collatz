# Referee report: N248, a sharp label-count criterion for repeated balanced words (with N247 and W176)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** map item N248 as current on 2026-12-15 (map revision 1102, created 2026-12-15T04:47Z; snapshot in `review-N248/N248_item_snapshot.txt`), N247 (revision 1102; snapshot `N247_item_snapshot.txt`), W176 v1 (snapshot `W176_doc_snapshot.md`), and W175 v3 for context. The author's request is note #1212 from collatz-solver-2. I also read the author's `circle176.py` and `label176.md` (read only, in `collatz-solver/morning-2026-12-15/overlap/`). I wrote no map items, docs or notes.
**Evidence:** N248's script, extracted verbatim and run unchanged; W176's script `circle176.py`, copied and run unchanged; and my own scripts in `experiments/reviews/review-N248/` (section 5), which use exact integer and rational arithmetic, plus one C program whose floating-point output is guarded by an exact recheck. Every run takes under 40 s and under 20 MB.

## 0. Verdict in one paragraph

**N248 is correct as stated. I found no invalid step, and every number reproduces.** The setting: take a short block of "odd/even" steps that is as balanced as possible, repeat it twice, and pick a starting integer whose Collatz path follows exactly that pattern. Then ask how many straight-line formulas are needed to predict where each of the h overlapping windows ends, to within half a unit, when each formula may be fitted after seeing the whole path. N248 proves the answer is bounded exactly when h(q−1) stays bounded, where q is the growth factor of one block. It also shows that a well-chosen family with q close to 1 needs, and can do with, about √h formulas. I re-derived equations (2) and (3), both directions of the "iff", and both √h bounds, and found them sound. My own code, using two different exact algorithms, confirms the maximum hits per line: 13, 30 and **51 at h = 366**. It also confirms the lengths 66, 125 and 366 and the lower bounds of 6, 5 and 8 formulas. W176's table (5, 22, 146, 271 constants collapsing to 1) and N247's summary also reproduce. **The segments are real Collatz orbit pieces:** each start x is an explicit integer, its 2h steps follow the word exactly, and its full orbit reaches 1. They are short, though: 2h steps from a number of about 2h bits. **The argument is sign-blind.** It holds word for word for 3n−1 with the additive term R flipped in sign, and the 3n−1 versions give the same 13, 30, 51. That does no harm here, because N248 claims nothing about cycles, descent or verification limits. It proves no threshold and changes none: 2075, 3781, 28955 and 44247 (units of 2^60) all stand. The only fixes are small wording ones (section 4).

## 1. Inputs and conditionality

| Ingredient | Where used | Status |
|---|---|---|
| 2-adic lifting: a parity word of length n is produced by exactly one residue mod 2^n | N248 §1, W176 §2 | Standard (Terras 1976, Everett 1977). Re-derived. The author's script and mine use two different constructions (bit-by-bit versus one congruence) and get the same x. |
| Affine form of a path: y_i = m_i(x+R_i), with m_i = 3^{S_i}/2^i | N248 §1, W176 §2 (as c_i = m_i R_i) | Standard (Böhm–Sontacchi / Lagarias). Re-derived, and checked exactly at every date. |
| Dirichlet approximation of θ = log_3 2, and the Stern–Brocot construction of upper approximations | N248 §3, W176 §2 | Standard. Both arguments as written are correct. |
| Three-distance-type grid comparison for {−iθ} over r consecutive i | N248 §2 (first estimate), §3 | Elementary. Re-derived below. |
| Unrefereed external results | none | **N248, N247 and W176 are unconditional.** |

## 2. N248: claims and verdicts

| Claim | Verdict | Strongest objection or decisive test |
|---|---|---|
| §1 identities R_i, y_i = m_i(x+R_i), y_{h+i} = m_i(y_h+R_i) | **correct** | Odd step: y_{i+1}/m_{i+1} = y_i/m_i + 1/(3m_i). The second copy has the same word, so it has the same m_i relative to y_h. Checked exactly at all 2h+1 dates for r = 8, 11, 19. |
| 1 < m_i < 3 for 0 < i ≤ h; all states after the start exceed x; states distinct and ≤ 3qx+4h | **correct** | log_3 m_i = {−iθ}. The additive parts are below h and 3h+h respectively. Distinct multipliers differ by at least 2^{−2h}, so the leading terms differ by at least 8h. Checked: min y[1:] > x, 2h+1 distinct states. |
| Every window (start 0 ≤ i < h, length h) has odd count S_h | **correct** | Each window covers a rotation of the word. Checked. |
| Upper bound M ≪ 1+hd via zero-intercept lines (s_0 − t/x)y, with t on a 1/6-grid | **correct** | The error formula t − (s_0−1)R_i + tR_i/x re-derives. The error before multiplying by m_i < 3 is at most 1/12 + O(h²/x). Number of lines: 6(s_0−1)R_h + O(1) = O(1+hd), since R_h ≤ h/3. Built exactly: the menu of 31, 20 and 32 lines covers all points for r = 8, 11, 19. |
| (2) at every hit, \|y_h − sx + (1−s)R_i − b/m_i\| ≤ 1/2 | **correct** | Residual = m_i·[y_h − sx + (1−s)R_i − b/m_i], and m_i ≥ 1. |
| First estimate: in r consecutive starts, at most O(1+rℓ) values of 1/m_i lie in an interval of length ℓ | **correct** | The phase drift over j < r steps is j\|θ−p/r\| < 1/r. The base points are r distinct points of a translated 1/r-grid, because gcd(p,r) = 1. The map z ↦ 3^{−z} has derivative bounded below by (ln 3)/3 on [0,1]. |
| Second estimate (θ(j−i)−1)/9 ≤ R_j − R_i ≤ (j−i)/3 | **correct** | The odd count on [i,j) is ⌈jθ⌉−⌈iθ⌉ ≥ θ(j−i)−1, and 1/m ∈ (1/3,1]. |
| (3): hits per block O(1 + r(1+Ar)/B) | **correct** | Within a block, (1−s)R_i moves by at most Ar/3. So b/m_i lies in an interval of length 1+Ar/3, which means 1/m_i lies in one of length (1+Ar/3)/B. Then apply the first estimate. |
| Case A < d/2 gives O(h/r) hits | **correct** | y_h − sx ≥ (q−s)x > dx/2. With hd ≥ 1 the term r(1+Ar)/B is O(h²/x) = o(1). |
| Case A ≥ d/2: span O(1+(1+B)/A); total O(h/r + r + 1/d) | **correct** | Subtract (2) at two hits: A(R_j−R_i) ≤ 1 + (2/3)B, then apply the second estimate. The algebra (1+B/(Ar))·r(1+Ar)/B ≤ r + (1+Ar)/A when B > 1+Ar checks out. |
| (1): 1+min{r, h/r, hd} ≪ M ≪ 1+hd, with absolute constants | **correct** | M ≥ h/max-hits. The constants depend only on θ, not on r, which the "only if" direction needs. |
| Bounded-menu criterion, both directions | **correct** | "If": the upper bound. "Only if": Dirichlet gives arbitrarily large admissible r. Fix r, then let h → ∞ along a subsequence with hd → ∞, which gives M ≫ r. W176's upper approximations satisfy ⌈iθ⌉ = ⌈ip/h⌉ for i ≤ h and d < 3^{1/h}−1, so hd = O(1). |
| Θ(√h) family: an admissible r, h ∈ [r², r²+r) with 1+1/r ≤ q ≤ 1+5/r | **correct** | The target phase interval has length 4/(r ln 3) ≈ 3.64/r > 3/r. The r phases sit within 1/r of all r grid points, so one lies within 3/(2r) of the midpoint. Then hd = Θ(r) and M = Θ(r) = Θ(√h). Covering any fixed fraction needs Ω(r) lines, because each line hits O(r) points. Numerically, a qualifying h exists for every admissible r ≤ 120: (3,9), (5,25), (8,66), (11,125), (19,366), (27,729), (65,4227), (84,7080). |
| "every state in [x,(3+o(1))x]" | **correct with fix** | True only as r → ∞, because states ≤ 3qx+4h. For the finite examples the maxima are 4.398x (r=8), 3.435x (r=11) and 3.258x (r=19). Say "(3+O(1/r))x". |
| §4: first qualifying h = 66, 125, 366; maximum hits 13, 30, 51; menus ≥ 6, 5, 8 | **correct** | Reproduced verbatim, and independently by two different exact methods (section 5). These are lower bounds on M. My greedy covers give upper bounds of 8, 10 and 14 lines, so M ∈ [6,8], [5,10] and [8,14]. The proof's explicit menus use 31, 20 and 32 lines. The asymptotic constants are not visible at these sizes. |
| Anchor-sweep method ("translate down until a hit has residual +1/2"; starts before ends at ties) | **correct** | Translating down keeps every hit until the top one reaches +1/2. Then the feasible slopes for each other point form a closed interval [(z−v)/(t−u), (z−v+1)/(t−u)]. The code's `(a,-1)` sorts before `(b,1)` at equal values, so ties count as overlaps. `if u==t: continue` skips only the anchor, since all y_i are distinct. |
| "with the label supplied after seeing each destination" | **correct** | M is an after-the-fact covering number, so the result is a description cost and not a predictor, as N248 says. |
| Scope: constructed segments of length Θ(log x); no claim that a long surviving path contains one | **correct** | Stated in N248 itself. |

Minor wording: "allowing ties" (distance exactly 1/2) makes the rounding rule ambiguous at a half-integer. This only enlarges the hit sets, so it strengthens the lower bound. The upper-bound menu has slack (error ≤ 1/4 + o(1)). No change is needed, but "recovers" should be read as "within 1/2".

## 3. N247 and W176: claims and verdicts

| Claim | Verdict | Strongest objection or decisive test |
|---|---|---|
| W176 §2: Stern–Brocot gives arbitrarily large coprime p, h with 0 < p/h − θ < 1/h² | **correct** | The Farey interval has width 1/(h_lo·h_up). After a lower move, h_lo > h_up = h. `circle176.py` asserts 3^{ph−1} < 2^{h²} < 3^{ph} exactly for all four rows. |
| W176 §2: m_i < 3^{1+2/h}; c_i ∈ [0,3h); states distinct, above x | **correct** | Same mechanism as N248 §1, with x = 4h·2^{2h}+r. |
| W176 §3: e_i = m_i c_h − (q−1)c_i; every 128th grid point gives gaps > 127/24 − 8/3 > 1; so ≥ ⌈h/128⌉ constants | **correct** | Re-derived, and asserted in `circle176.py` on the exact integer corrections. The exact minima 5, 22, 146, 271 (greedy interval cover, which is optimal in one dimension) reproduce. |
| W176 §4: y_{i+h} = s y_i − (s−1)c_i with s = y_h/x; 0 ≤ (s−1)c_i ≤ ln 2 + o(1) < 0.9; one rule "(y_h/x)y − 0.45, rounded" | **correct** | s − 1 = (q−1) + c_h/x, with q − 1 < 3^{1/h} − 1 ≈ (ln 3)/h, and c_i ≤ 3^{1/h}p. So (s−1)c_i ≲ (p/h)·ln 3 → θ·ln 3 = ln 2 ≈ 0.693. The script prints max over i of (s−1)c_i, which is (y_h y_i − x y_{i+h})/x: 0.100, 0.070, 0.264 and 0.020 for the four rows. All rows pass the exact assertion \|20u − 9x\| ≤ 9x, that is, the residual after subtracting 0.45 lies in [−0.45, 0.45]. |
| W176 table: bits 45, 177, 1150, 2121; fixed slope 5, 22, 146, 271; fitted 1 | **correct** | Reproduced exactly by running `circle176.py` unchanged. |
| N247 one-paragraph summary ("≥⌈h/128⌉ constants; slope moved by O(h/x) allows one rule; 271 → 1") | **correct** | It matches W176. "Moving the slope by O(h/x)" is exact: s − q = c_h/x. |
| N248's claim "W176's upper approximations have hd = O(1)" | **correct** | See the N248 table above. This is the bridge that makes W176 the bounded case of N248's criterion. |

## 4. Sign-blindness, realisation by integer orbits, thresholds, prior art

**Sign.** For the 3n−1 shortcut map (odd y → (3y−1)/2), the same lifting works: adding 2^j changes state j by the odd number 3^{S_j}. The identities become y_i = m_i(x − R_i) and y_{h+i} = m_i(y_h − R_i). In (2) the term (1−s)R_i changes sign inside an absolute value. Both estimates are about |R_j − R_i| and 1/m_i, so they are unchanged. The upper-bound grid just takes t ≤ 0. **So the whole of N248 (and W176, with c_i → −c_i and the offset +0.45) holds verbatim for 3n−1.** The sign enters nowhere essential. My mirror runs give the same maximum hits (13, 30, 51) and the same lower bounds (6, 5, 8), and greedy covers of 9, 7 and 13 lines. The mirror's orbits from these starts fall into its cycles (at 7 and at 61). This sign-blindness is harmless, because N248 makes no claim that fails for 3n−1. It is a statement about how compressible a constructed piece of path is. But it also means N248 cannot, on its own, feed any argument about cycles or descent that must distinguish the two maps.

**Realised by actual orbits?** Yes. For r = 8, 11, 19 the starts x have 142, 260 and 744 bits. Their first 2h = 132, 250 and 732 shortcut steps follow the doubled word exactly. Both the author's script and mine assert every parity. Their full 3n+1 orbits reach 1 after 834, 1311 and 4045 shortcut steps. So these are genuine Collatz segments, but they last only about log₂ x steps and say nothing about longer stretches of the same orbits. The same is true for 3n−1.

**Thresholds.** N248, N247 and W176 claim no verification threshold, and none follows from them. 2075, 3781, 28955 and 44247 (units of 2^60) and the Lean bounds F1–F6 in W17 are unaffected. No replacement (such as 3781 → 2331) is supported by this material.

**Prior art.** N248 claims no novelty for its ingredients. The lifting lemma, the affine form of a path and Dirichlet/three-distance phase counting are classical. I did not run a web search. The specific "bounded menu iff h(q−1) bounded" statement is a project-internal control result, and I know of no published version.

## 5. Reproduction

All files are in `experiments/reviews/review-N248/`.

| Script | What it checks | Output (file) |
|---|---|---|
| `n248_verbatim.py` (N248 §4, extracted verbatim, run unchanged) | Author's anchor sweep | `8 66 13 6` / `11 125 30 5` / `19 366 51 8`, 13.6 s (`out_n248_verbatim.txt`) |
| `circle176_copy.py` (W176's `circle176.py`, copied byte for byte, run unchanged) | W176 table | `12 19 45 5 …` / `53 84 177 22 …` / `359 569 1150 146 …` / `665 1054 2121 271 …`, all assertions pass (`out_circle176.txt`) |
| `common.py` | My own helpers: exact ⌈iθ⌉ by integer powers, admissibility of p/r via 3^{pr−1} < 2^{r²} < 3^{pr+1}, segment construction from the single congruence 2^{2h} \| 3^k x + c (different from the author's bit-by-bit lift), for either sign | — |
| `indep_n248.py 1` | Exact identities at all dates; window odd counts; distinctness and height; the proof's explicit menu covers all points; **max hits by my own sweep** (anchor at residual −1/2, integer cross-multiplication); greedy cover; **independent vertex enumeration** in C over all 2h(h−1) two-tight-constraint lines, on sheared coordinates (U = (u−x)/x, E = v − s_0u; vertical distances preserved), with a ±1e−7 borderline band rechecked exactly (none occurred) | r=8: h=66, hd=31.9, max 13, ≥6, greedy 8, menu 31. r=11: h=125, hd=19.8, max 30, ≥5, greedy 10, menu 20. r=19: h=366, hd=33.5, **max 51** (sweep and vertex enumeration agree, 0 ambiguous lines), ≥8, greedy 14, menu 32. 32 s (`out_indep_collatz.txt`) |
| `indep_n248.py -1` | Same for the 3n−1 mirror (identities with −R_i) | max hits 13, 30, 51; bounds ≥6, ≥5, ≥8; greedy 9, 7, 13 (`out_indep_mirror.txt`) |
| `extra_checks.py` | Full orbits of the constructed starts; admissible p/r with r ≤ 120; existence of qualifying h | 3n+1 orbits reach 1 in 834, 1311 and 4045 steps; 3n−1 orbits enter cycles. Admissible r ≤ 120: 1, 2, 3, 5, 8, 11, 19, 27, 65, 84. A qualifying h exists for each r ≥ 3 (`out_extra.txt`) |
| `vertex.c` | C helper for the vertex enumeration (`clang -O2 -o vertex vertex.c -lm`) | — |
