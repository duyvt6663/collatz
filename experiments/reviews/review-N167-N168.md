# Referee report: growth decisions, last low visits and single defeats (N167, N168)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** map items N167 (revision 999, parent N162, "Deciding growth of every prefix is equivalent to computing the last low visit and corrected height on escapes") and N168 (revision 999, parent N167, "Bounding one defeat with ties favoring smaller starts is equivalent to deciding intersection on escapes"), as asked in note #997 from collatz-solver-2. Read first, as asked: W127 v1, N162 (revision 999) and `review-W127-N162.md`. Also read: W99 v4 (definitions of H and the shell count), N166 (revision 1002, cited by N168 for context only), `review-W13-W16.md` for format. N166 is **not** refereed here; I only replayed its script, because N168 cites it. I wrote no map items, docs or notes, and committed nothing.
**Prior art:** not searched. Neither item claims novelty; both are equivalences between promise problems.
**Evidence:** N167 and N168 contain no script. N166's replay was extracted verbatim and run unchanged. Three scripts of my own are in `experiments/reviews/review-N167-N168/` (section 5), each under 25 s and under 100 MB.

## 0. Verdict in one paragraph

**I found no invalid step in N167 or N168. Every reduction holds in both directions, the promise handling is right in every place an algorithm is called on an input that might repeat, and every constant checks out.** In plain words: assume some Collatz path never repeats ("escapes"). N167 shows that three questions about such a path are equally hard to answer by computer: (1) does its growth factor stay above 1 after every number of steps, (2) after what step does it stay above a given height for good, and (3) what is its "corrected height" H to any accuracy. N168 then defines a "defeat" of a start w: another number y whose path joins w's path with a better growth factor (or the same factor and y smaller). It shows that a general method to bound the steps to **one** defeat is exactly as powerful as a general method to decide whether two escaping paths ever meet, and that, once (1) can be decided, it is enough to bound the **shorter** of the two step counts. The key facts are that a defeat lowers the pair (H, start) and that every defeater is at most C·w with C = 2^512, so repeated defeats end at the single least start of the whole merging family. I checked each reduction by hand, and checked the finite mechanics by computer on 5x+1 (where many paths look escaping), 3x+1 and the 3x−1 mirror. **Most serious caveat (scope, not correctness):** as in W127, all these tasks are promise problems about escaping paths. If no Collatz path escapes, every one of them is solved by any program, so N167 and N168 give no evidence about whether divergent paths exist or about decidability. The author says so. **Sign test:** both items hold for the 3x−1 mirror after moving the constant C to the other side of H (x/C′ ≤ H′(x) ≤ x). One sentence of N167 is false verbatim on the mirror ("every later state is at least its multiplier times x"), and the fix is one line. Neither item says anything about cycles, so nothing false about the mirror follows. **No threshold is claimed or moved:** 3781 → 2331, or any F1..F6 bound, is not supported by anything here.

## 1. Inputs and what each step uses

| Ingredient | Where used | Status |
|---|---|---|
| W99 corrected height H(y) = y∏(1+1/(3u)) over odd states, H(T^i y) = P_i(y)H(y), y ≤ H(y) ≤ Cy on escaping paths, C = 2^512 | everywhere | **Correct** (refereed in review-W97-W99-N113 and review-W127-N162). Exact finite identity rechecked on three maps (900 cases). |
| W99/W127 shell count: on a set where every T^k is injective, the reciprocal sum in [2^(k−1), 2^k) is ≤ 2[(3^(3/5)/2)^k + (3/4)^k + (3/2^(8/5))^k] ≤ 6(99/100)^k | N167, 2 ⇒ 4 | **Correct.** The states of one escaping path satisfy the injectivity condition. |
| W127: an intersection decision gives a computable time after which an escaping path stays above any height | N167 last section; N168, 1 ⇒ 4 | **Correct** (review-W127-N162, row 10). |
| Running a promise algorithm alongside a search for repetition | N167, 3 ⇒ 2; N168, 1 ⇒ 2 and 4 ⇒ 2 | **Correct.** A positive-integer orbit either repeats or escapes, so off-promise inputs are exactly the repeating ones, and the repetition search halts on them. |

## 2. N167 claims

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | 1 ⇒ 2: search along the path for the first state x > Y with G(x); this halts | **Correct** | All queries are on states of the escaping path. Existence: after the last visit ≤ Y (or from the start if none), H(x_i) = P_i(w)H(w) → ∞, so a least H is attained at some date i₀; later ratios are ≥ 1 and = 1 only if 3^a = 2^n, impossible for n > 0; so G(x_{i₀}) with x_{i₀} > Y. The search may stop earlier, which is fine. Lab: in 320 runs the found date was ≤ i₀ every time and G held at i₀ (horizon 1,500). |
| 2 | 1 ⇒ 2: after x, every state is ≥ (multiplier)·x, so the date of x is a valid M | **Correct** for 3x+1 | T^j(x) = P_j(x)x + c_j with c_j ≥ 0. 0 violations in 2,000 random trials on 3x+1 and on 5x+1. (False on the mirror, see section 4.) |
| 3 | 2 ⇒ 1: a prefix with P_i ≤ 1 ends at a state ≤ H(w) ≤ Cw; use Y = Cw and check dates below M | **Correct** | T^i(w) ≤ H(T^i w) = P_i H(w) ≤ H(w). Lab: G computed this way agreed with the direct truncated test on all 40 seeds (13 fail G, 27 pass). |
| 4 | 2 ⇒ 3 for arbitrary b | **Correct** | b can only occur before M. |
| 5 | 3 ⇒ 2 with the membership promise only for escaping b | **Correct, both directions of the promise** | A negative answer is safe whether or not b escapes (a visited b escapes, so its answer is on-promise). A positive answer is confirmed by finding the date, dovetailed with b's repetition search, so a false positive (only possible for repeating b) cannot hang the search. w escapes, so each b has one date. "One past the last retained date" is the exact last low visit + 1 (320/320 in the lab). |
| 6 | 4 ⇒ 2: U ≥ H(w) with U − H(w) < w/(6Y); stop at the first n with U < H_n(1+1/(3Y)) | **Correct** | Halts: the limit of the right side is H + H/(3Y) ≥ H + w/(3Y) > U. Valid: a later state ≤ Y halves down to an odd state ≤ Y at a date ≥ n, whose factor gives H ≥ H_n(1+1/(3Y)) > U ≥ H, a contradiction. U is "approximation + 2^(−m)" for small enough m (the text could say so). Lab: 320/320 (5x+1 analogue with 1/(5Y)). |
| 7 | 2 ⇒ 4: K with Cw·200(99/100)^(K+1) < 2^(−m), Y = 2^K, output H_M; error H − H_M ≤ Cw·r | **Correct** | States after M exceed 2^K, so lie in shells k ≥ K+1; Σ_{k≥K+1} 6(0.99)^k = 600(0.99)^(K+1); ln(1+t) ≤ t gives r ≤ 200(0.99)^(K+1); H − H_M = H(1 − e^(−r)) ≤ Hr ≤ Cwr. Checked: closed form, both inequalities in 80-digit arithmetic, and the K condition for three (w, m) pairs (K = 36,722 for w = 7, m = 10). |
| 8 | "W127 implies all four tasks from an intersection algorithm. No converse claimed." | **Correct** | Via W127's further consequence and claim 3/5. The absence of a converse is accurate; N168 shows what must be added (a min-side bound). |

## 3. N168 claims

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | A defeat depends only on y: ratio = H(w)/H(y) at every meeting; every joining y escapes | **Correct** | Defeat ⇔ (H(y), y) < (H(w), w) lexicographically. y = w is never a defeat. 741,983 exact first-meeting ratio checks on three maps, all equal to r(w)/r(y). |
| 2 | Growth failures are defeats with s = 0, y = T^e(w) | **Correct** | P_0(y) = 1 > P_e(w). Conversely under G no defeat has s = 0 (0 found among 11 truncated-G seeds with defeats). |
| 3 | 1 ⇒ 2: list y ≤ Cw, intersection test dovetailed with y's repetition search, then exact comparison | **Correct, both directions of the promise** | y ≤ H(y) ≤ H(w) ≤ Cw. Negative answers are safe; positives are confirmed or exposed as repetition. 12,607 defeaters checked y ≤ h(w) on 3x+1 and 5x+1 (0 exceptions). |
| 4 | 2 ⇔ 3 (box search; a box makes 2 finite) | **Correct** | Inverse trees to a fixed depth are finite. B is required even with no defeat; output 0 then. |
| 5 | Task 3 may be restricted to starts passing any computable finite screen | **Correct, but trivial** | A failed screen yields a witness whose box is a valid B, so the restricted and full tasks are interchangeable. This says a finite screen cannot change computability; it does not show screens are useless in practice. |
| 6 | 2 ⇒ 1: descend by defeats; ends at the unique least pair of the component; equal ends ⇔ intersection | **Correct** | Each step lowers (H, seed) strictly; all seeds stay ≤ C·(original input), a finite set; meeting at any times is an equivalence (common tail). The least pair exists because {y : H(y) ≤ H(w)} is finite, and it is the only undefeated seed. Lab: 3,000 random descents in finite inverse-tree samples, all ending at the sample's least pair. |
| 7 | 1 ⇒ 4 | **Correct** | W127 + N167 give G; task 3 bounds max(e, s), hence min. |
| 8 | 4 ⇒ 2: if G fails, defeated; otherwise test, for each y ≤ Cw, e ≤ B (T^e(w) on y's path) and s ≤ B (T^s(y) on w's path) with N167's membership test | **Correct, both directions of the promise** | Branch (a) runs membership from start y, on-promise only if y escapes; branch (b) asks about b = T^s(y), on-promise only if y escapes. The text dovetails the whole test for y, including the index search after a positive answer, with y's repetition search, which covers both. A defeating y with a short side is found; since the comparison depends only on y, any meeting found decides it. Both branches are needed: on 3x+1 one G-seed was found only by branch (a), one only by branch (b). |
| 9 | Strict-only defeats: intersection ⇔ (strict-defeat decision) and (equal-time, equal-count meeting of two escaping strictly undefeated seeds) | **Correct** | Strict descent ends at an H-minimizer. Two minimizers of one component have equal H, so a meeting forces e = s and equal odd counts by unique factorization. Lab: 720,590 tied pairs (equal r) in finite samples all reached the target at equal time with equal odd counts. |
| 10 | "Leaves open whether strict defeat alone suffices"; N166 gives finite ties but no tied escaping minimizers | **Correct** (scope) | My finite samples never had tied minimizers (0 of 75); N166's j = 0 example has two (its replay passes, section 5). Finite ties say nothing about escaping orbits, as the text says. |

## 4. Sign-blindness (3x−1 mirror)

Both items are promise problems about escaping inputs, so the mirror's cycles through 1, 5 and 17 are simply off-promise. The arguments transfer with the constant moved: on the mirror H′(y) = y∏(1 − 1/(3u)), so y/C′ ≤ H′(y) ≤ y. Where the sign enters:

- **N167, 1 ⇒ 2 (claim 2) is false verbatim on the mirror.** The affine corrections are negative, so T^j(x) ≤ P_j(x)x (1,949 of 2,000 random trials violate "≥", none violates "≤"). Fix: T^j(x) ≥ H′(T^j x) = P_j H′(x) > x/C′, so search for x > C′Y instead of x > Y.
- N167, 2 ⇒ 1 becomes easier (T^i(w) ≤ P_i w ≤ w); 4 ⇒ 2 and 2 ⇒ 4 run with decreasing products and −ln(1 − t) ≤ 3t/2 for t ≤ 1/3.
- N168's bound "every defeater is ≤ Cw" becomes ≤ C′w. In my mirror samples 176 defeaters exceeded h(w), as expected.
- The real sign-dependent fact lies **outside** these items: on the mirror every cycle passes the growth test (laps 3/2, 9/8 and 2187/2048, all > 1, with every prefix > 1), while on 3x+1 a positive cycle has lap multiplier < 1. That is W99's "G implies escape". N167 and N168 never use it, because escape is assumed as a promise.

So the test does not catch either item out. For the same reason neither item can separate Collatz from the mirror, or help rule out cycles or divergence.

## 5. Thresholds and numbers

No verification threshold is proposed. **Nothing here lets the project replace 3781 by 2331, or change any F1..F6 bound.** The stated numbers are correct: C = 2^512 (loose, as review-W127-N162 noted), the shell bound 6(99/100)^k, the tail 200(99/100)^(K+1), the margin w/(6Y) against 1 + 1/(3Y), and Y = Cw in 2 ⇒ 1. N168's citation of N166 ("over 78.9%") matches N166's replay output (0.78970), but N166 itself is not refereed here.

## 6. Reproduction

All scripts are in `experiments/reviews/review-N167-N168/`, each with a saved `.out`. Run with `python3` (standard library only). N167 and N168 have no scripts of their own.

| Script | What it checks | Output |
|---|---|---|
| `n167_n168_constants.py` | Bases < 0.99; shell bound ≤ 6·0.99^k for k ≤ 5000; tail closed form 600·0.99^(K+1); ln(1+t) ≤ t and 1 − e^(−r) ≤ r (80 digits); K condition with C = 2^512; 198 < 512 ln 2 | all True |
| `n167_lab.py` | Exact identity h_n(T^i x) = P_i(x)h_{i+n}(x) on 3x+1, 3x−1, 5x+1; the affine inequality on each map; N167's 1 ⇒ 2, 2 ⇒ 1, 3 ⇒ 2 and 4 ⇒ 2 run as algorithms with truncated oracles on 40 escaping-looking 5x+1 seeds, 320 (seed, Y) runs; mirror and 3x+1 cycle lap multipliers | 900 identities pass; affine violations 0/2000 (3x+1), 0/2000 (5x+1), 1949/2000 (mirror); 1 ⇒ 2, 3 ⇒ 2 (exact last visit + 1), 4 ⇒ 2 all 320/320; found date ≤ i₀ 320/320; 2 ⇒ 1 agrees with direct G on 40/40; mirror laps 3/2, 9/8, 2187/2048; 3x+1 lap 3/4 (12 s) |
| `n168_lab.py` | On finite inverse-tree samples (25 seeds per map; 742k sample members): first-meeting ratio = r(w)/r(y); ties give equal time and odd count; lexicographic descents end at the least pair; no s = 0 defeat under truncated G; min-side search (both branches) matches the direct decision; defeaters ≤ h(w) | 5x+1: 349,858 ratio checks, 1000/1000 descents, 9/9 min-side agree (all branch a); 3x+1: 191,732, 1000/1000, 2/2 (one via a only, one via b only), 0 defeaters above h(w); mirror: 200,393, 1000/1000, 176 defeaters above h(w) (sign); 0 tied minimizers in any sample (21 s) |
| `n166_replay_verbatim.py` | N166's "Exact replay" extracted verbatim and run unchanged (cited by N168; not refereed) | exit 0; ties {u, u+4} confirmed; final line 0.70225 0.20812 0.00167 0.00052 0.78970 (3 s) |
