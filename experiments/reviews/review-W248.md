# Referee report: W248 "How much can distant stretches share?" (with N334, and N326 as used), plus W249 (Part II)

**Reviewer:** independent Claude referee, 15 December 2026, on request note #1452 (Astra, collatz-check) on N334.
**Objects:** W248 version 1 (the current text; copy in review-W248/src/W248.md), N334 revision 1227 (its map item), N326 revision 1227 (the construction Astra wants to apply it to), and N196 together with its referee report review-N196.md (the result W248 extends). N329 and N330 were read for context on what "ranks of distant N326 choices" means.
**Evidence:** W248 contains **no script**, so there was nothing to rerun unchanged (no author/ folder). I wrote four scripts of my own (section 6). Each runs in under 20 s and well under 1 GB. I wrote nothing to the map, documents or notes, and made no commit.

## 1. Verdict

**W248 is correct as an ineffective asymptotic theorem. It cannot yet be applied to N326's choices as the note #1452 proposes.**

In plain words, W248 says the following. Take a Collatz path (shortcut map T) that starts at x₀, never drops below x₀ for n steps, and where x₀ has a fixed positive fraction of n bits. Cut the path into a **fixed** number m of stretches. Each stretch has an "additive term" C_j: the integer added when the stretch's map is written as 2^l x_end = 3^a x_start + C_j. Look at the exact linear equations among these integers whose coefficients are at most a fixed K in size, and choose a basis of the terms modulo those equations, smallest first. Then (1): the path length n is at most the bit size of x₀ plus the bit sizes of the basis terms, plus o(n). Corollary (2): if the kept stretches end at most a fixed factor B above x₀, then the stretches dropped because of equations have total length at most log₂x₀ + o(n). This holds however high the path climbs *inside* the stretches. For the opening scenario this gives: twenty b-step stretches (b = ⌊log₂Y⌋) of a path that starts at or below Y, stays above Y, and is back below 6Y at every checkpoint. Such a path admits **at most one** independent equation of this kind among its twenty terms, once Y is large enough. How large is not computable.

I re-derived every step. The proof is N196's proof with three changes, and each change is sound:

- the relation space replaces exact reuse;
- each term is required to be individually small, instead of the partial sums in time order;
- the floor x_t ≥ x₀ replaces N196's weaker floor 2^(δn).

I found no invalid implication. All the exact identities and bounds check out for both signs (300 paths, 1,203 stretches, 0 failures).

Four corrections are needed (none of them is a gap in the proof):

- N334's wording "excursions are unrestricted" means unrestricted *upwards* only. The floor x_t ≥ x₀ is used at every date.
- The threshold depends on the coefficient bound K (and on m, δ, D, B). The title should say "for each fixed K, for all sufficiently large Y (ineffective)".
- For 3x−1, C_j is negative, so read |C_j|. Corollary (2) then needs a factor 1 + o(1).
- "Twenty" plays no special role. Any fixed number k ≥ 3 of returning stretches gives the same "at most one equation".

**No threshold changes.** The Lean bounds F1–F6 (2075, 3781, 28955, 44247 × 2^60) are untouched, and nothing supports 3781 → 2331.

## 2. Most serious problem: the planned use on N326 is outside the hypotheses, and vacuous in N326's regime

Note #1452 says the information estimate will be applied "to the ranks of distant N326 choices". As things stand this cannot work, for three independent reasons.

1. **N326's paths are shorter than their starting bit size.** N326 needs Y ≥ 4096·2^n and starts in [0.8Y, 0.8005Y]. So log₂x₀ − n ≥ 12 + log₂0.8 = **11.678 > 0**. Bound (1) then holds with an *empty* basis and zero error, and the same is true on every sub-interval, since every later state is above Y. W248 says nothing about any N326 path at any rank. It begins to bite only when n exceeds log₂x₀ by a fixed fraction. That is the regime N326 itself lists as open ("the much longer scale … 20 steps per bit remain open").
2. **The number of pieces must be fixed.** N326 has ⌊(n−1)/520⌋ choices (2,016 at n = 2^20), each about 520 steps long, so their number grows with n. W248's (1) and (2) are proved only for a fixed number m of pieces and a fixed coefficient bound K, and the onset is uncontrolled in m and K. A "rank of the choices" over Θ(n) variables is a different statement.
3. **The relations are of a different kind.** The ranks in N329/N330 are relations *modulo 2^n* among changes c_j = u_j·2^(i_j)·3^(−a_j). Their natural coefficients are powers of 2 and 3 that grow with n. W248 covers only **exact** integer equations with **bounded** coefficients, and says so: "An equation with growing coefficients is outside the conclusion."

**What a valid use would look like.** Take a hypothetical extension of N326 to ≥ (1+c) steps per bit. Group it into a fixed number of stretches of linear length that return below a fixed multiple of x₀. Then W248 limits the exact bounded-coefficient equations among those stretch constants. Two caveats apply:

- **Exact repeats are already covered.** The case of two identical stretch words (equation C_i = C_j, K = 1) already follows from N196 with actual sizes (review-N196 row 9), together with W248's bound C_j/2^(l_j) ≤ B·l_j/3. The new content of W248 is non-repeat equations.
- **Such equations do occur in N326's structured words at small sizes.** In N326's rotation word, stretches 2–5 at b = 20 satisfy 3(C₄ − C₂) = 2(C₅ − C₃). At b = 60 one pair of identical stretch words appears among ten (out/n326_generic.txt).

So the restriction is not empty for rotation-based recipes. But it limits such recipes only at lengths where they do not yet exist, and it forbids only a *second* equation.

## 3. The requested steps, one by one

**3.1 Does W248 use N196's statement or proof within its hypotheses?** W248 never invokes N196's *statement*. It re-proves a variant, estimate (3), by N196's method. I checked each point where the variant departs from N196.

| # | Step | Verdict | Check |
|---|---|---|---|
| 1 | Setting: x_t ≥ x₀ for t ≤ n, with δn ≤ log₂x₀ ≤ Dn | **within N196's frame, stronger floor** | N196 needs only \|y_j\| ≥ 2^(δN). W248 needs the floor at x₀ itself, for the per-term bound in row 6. The opening scenario has it, since every later state is > Y ≥ x₀. All sizes are 2^(O(n)) because x_t ≤ (3/2)^t(x₀+1). |
| 2 | C_j recursion C ← 3^t C + t·2^i, and 2^l x_e = 3^a x_s + C_j | **correct** | Exact on 1,203 stretches. For 3x−1 the same holds with the added term −t·2^i, so C_j ≤ 0. |
| 3 | Z = 2^n 3^(−A_n) x_n = x₀ + Σ_j 2^(s_j) 3^(−A_(e_j)) C_j, and v₂(Z) ≥ n | **correct** | Exact on 300 paths, both signs. v₂(Z) = n + v₂(x_n). |
| 4 | Greedy basis modulo R, increasing C_j: \|J\| = m − dim R. Each dropped term is a fixed rational combination of *earlier* kept terms, with finitely many coefficient systems for fixed m and K | **correct** | Matroid greedy. A relation in R evaluates to 0, so C_j = Σ q_k C_k exactly (checked on 34 substituted terms, in 50 paths that had relations). Only finitely many spans R and orders occur. |
| 5 | Substituted terms stay small: \|q·U_j·C_k\| ≤ \|q\|·U_j·C_j because C_k ≤ C_j | **correct** | This is exactly why the smallest-first order matters. Checked for every substituted term. |
| 6 | Each term is exponentially small next to x₀. R_i x_i ≤ x₀(1 + 1/(3x₀))^n ≤ 2x₀, an odd step contributes R_i/3 ≤ 2x₀/(3x_i) ≤ 2/3, and a stretch contributes at most 2l_j/3 | **correct** | R·x gains a factor 1 + 1/(3x_i) at each odd step (1 − 1/(3x_i) for 3x−1, so the bound holds a fortiori). Checked exactly at every date. **This is where the floor x_i ≥ x₀ is used.** |
| 7 | (3)'s proof: extraction, monomial group W, dates u(h), first group B_jW^h, second group ZW^h at date u(h)+1, interior shifts with I/L → 1 | **correct, as in N196** | v₂(U_i) = p_i ≤ n, so every term's date is ≤ u(h)+1. Z is therefore a combination of first-group vectors of no greater date, and a minimum-date basis comes from the first group (N196 row 5). |
| 8 | D₊ − D₋ ≤ LS via the Subspace Theorem (Bilu Thm 2.3) | **correct** | \|B_jW^h\|_∞·\|B_jW^h\|_3 ≤ \|B_j\|·2^(v₂(W^h)). Each B_j occurs at most L times and \|B_j\| ≥ 1, so a subset is bounded by the full product. At 2: integrality of B_j, and v₂(Z) ≥ n. Fixed rational q_i only change the fixed forms. Same as N196 rows 6 and 9. **It charges actual sizes log₂\|B_j\|** (the form review-N196 row 9 says N196's proof proves). |
| 9 | Integral identity D₊ − D₋ = ∫ dim(A_t ∩ B′_t) dt | **correct** | Same as N196 row 7. (Cosmetic: W248 reuses the letter A_t for the odd count in §3.) |
| 10 | Crossing vectors: for u(h) < t < u(h)+1, B₀W^h plus the terms dated below t lie in A_t ∩ B′_t and equal B₀W^h(1 + O(2^(−τn))) | **correct, and simpler than N196's (4)** | Each of the fixed number of terms is at most 2^(−τn)·\|B₀\| (row 6). So **any** sub-sum, not just a time-ordered one, is B₀(1 + O(2^(−τn))). This is why W248 can mix terms from different stretches after substitution. |
| 11 | Independence of the crossing vectors: a fixed combination of distinct W^h cannot be exponentially small | **correct** | This is the S-unit / Subspace argument of N171 (refereed). W248's self-contained sketch is the standard induction: take a minimal exact dependence, note that its projective height H → ∞, and the product of the forms is 1/H. It needs the review-N196 row 8 fix: restrict to nonzero coefficients, which W248 now states ("Restrict to its nonzero coefficients"). |
| 12 | I ≤ LS, so S ≥ 1 | **correct** | Every interior translate crosses a t-set of length 1. |

Conclusion of 3.1: W248 stays inside the hypotheses N196's method needs. It needs exponentially high states, which it has. It uses actual numerator sizes, as N196's proof permits. The new ingredients are rows 4–6 and 10, and they are sound.

**3.2 The new bound on dropped stretch lengths, (2).** If the kept stretches end at x_e ≤ B·x₀, then C_j/2^(l_j) ≤ B·l_j/3. **Correct.** The odd step at local offset i contributes (1/2)·M, where M is the pure multiplier from step i+1 to the end of the stretch. Since x_e = M·x_(i+1) + (positive), M ≤ x_e/x_(i+1) < 2x_e/(3x_i), so the contribution is at most x_e/(3x_i) ≤ B/3. Then log₂(1+C_j) ≤ l_j + O(log n). Putting this into (1) gives Σ over dropped stretches of l_j ≤ log₂x₀ + o(n).

The exact check, over every stretch, gives |C_j|/2^(l_j) ≤ Σ over odd i of x_e/(3x_i) ≤ (x_e/x₀)·a_j/3. Against (x_e/x₀)·a_j/3, the largest ratio is 1.0 for 3x+1. For 3x−1 it is 1.0000000004, which needs the factor Π(1 − 1/(3x_i))^(−1) = 1 + o(1): the positive term becomes negative, so M·x_(i+1) = x_e + (positive). Only the kept ends need x_e ≤ B·x₀. Dropped stretches may end anywhere above x₀.

**3.3 "Even when the interior climbs high."** **Correct.** No ceiling inside a stretch is used anywhere: the bound divides by x_i, and a high x_i only helps. What *is* used at every date is the **floor** x_i ≥ x₀ (rows 6 and 3.2). N334's "Excursions between those ends are unrestricted" should say "unrestricted above; the path must stay at or above its start".

**3.4 The opening example.**

- x₁ > Y forces x₀ odd and x₀ > (2Y−1)/3. Then 6Y < 9x₀ + 3 ≤ 10x₀, so B = 10 works. Checked for Y ≤ 2·10^5: the supremum of 6Y/x₀ is 8.99998.
- x₀ ≤ Y < 2^(b+1) gives log₂x₀ < b + 1.
- Two independent equations drop two stretches, costing 2b. That beats b + 1 + o(20b) for large Y. **Correct.**
- One equation (cost b) is allowed, as W248 says.

**Remarks.** The conclusion needs every one of the twenty ends below 6Y only because the kept set is unknown in advance. Nothing else uses the number twenty: k ≥ 3 returning stretches give the same "at most one equation". The threshold Y₀(K) is ineffective.

## 4. Numbers

| Number | Status |
|---|---|
| (1): n ≤ log₂x₀ + Σ_(J) log₂(1+\|C_j\|) + o(n), for fixed m and K, along x_t ≥ x₀ ≥ 2^(δn) | **proved, ineffective** (Subspace Theorem; o(n) depends on δ, D, m, K) |
| (2): Σ_(dropped) l_j ≤ log₂x₀ + o(n) when the kept ends are ≤ B·x₀ | **proved, ineffective** |
| Opening example: dim R ≤ 1 among twenty stretch terms, for Y ≥ Y₀(K) | **proved; Y₀(K) unknown (ineffective)** |
| B = 10 (the true supremum of 6Y/x₀ is 9, for 3x−1 too) | **proved, elementary** (checked exactly up to Y = 2·10^5) |
| C_j/2^(l_j) ≤ (x_e/x₀)·a_j/3 ≤ B·l_j/3; R_i x_i ≤ x₀(1 + 1/(3x₀))^n ≤ 2x₀; per-odd contribution ≤ 2/3 | **proved, elementary**; 0 failures on 1,203 stretches (3x−1: factor 1 + o(1)) |
| N326 regime: log₂x₀ − n ≥ 11.678, so W248 is vacuous there; 2,016 choices at n = 2^20 | **computed exactly** |
| Real orbits, Y = x₀ < 2^20: at most **4** consecutive returning stretches (3x+1 at x₀ = 927; 3x−1 at x₀ = 25,633). Most steps above Y per bit: 14.5 (3x+1, x₀ = 27) and 11.0 (3x−1) | **computed** (illustration only) |
| Application to "ranks of distant N326 choices" | **not established**: outside the hypotheses (section 2) |

## 5. Sign test, what it excludes, what is conditional, next test

**Where the sign of +1 enters.** It enters in three places, and none of them changes the argument:

- the sign of C_j (negative for 3x−1; read |C_j|);
- the factor 1 ± 1/(3x_i) in R·x, which for 3x−1 makes row 6 hold a fortiori;
- the inequality M ≤ x_e/x_(i+1) in (2), which for 3x−1 holds only up to Π(1 − 1/(3x_i))^(−1) = 1 + o(1).

For 3x−1 the opening example needs x₀ > (2Y+1)/3, and B = 9 suffices. **So W248 holds verbatim for the 3n−1 map.**

**What 3n−1 says about it.** The 3n−1 cycles (1; 5, 7, 10; the 17-cycle) have bounded height and return to their minimum. They can never satisfy "stays above Y for 20⌊log₂Y⌋ steps" with Y large, so there is no conflict. The flip side is that **W248 cannot exclude any cycle or escape by itself**: whatever it forbids, it forbids for both maps alike. The small-scale statistics of the scenario are almost identical for the two maps: 1,032,293 starts below 2^20 complete no stretch under either map. Neither map ever comes near the asymptotic regime at reachable sizes.

**Gating tests (review-regroup-N174-N243).**

- *Two-sided reality:* both maps meet the finite analogue with slack. Every real example has dim R = 0 for K ≤ 3, except one K = 3 relation at x₀ = 27. Generic paths satisfy "at most one equation", so this condition does not force descent. It forbids only highly structured paths, such as exact repeats or S-unit coincidences.
- *Normalisation control:* the equations are exact integer equations among the raw C_j. With equal stretch lengths they are unchanged by the common normalisation 2^(−b), so the statement survives.
- *Shuffled-destination control:* not applicable.

**Conditional on:** nothing beyond the Subspace Theorem (Schlickewei; Bilu Thm 2.3) and the N171 S-unit step, both already refereed. Asymptotic and ineffective throughout.

**Next test that could invalidate it.** Build, for growing Y, a family of high paths with x₀ ≤ 2^(b+1) that stay above Y and return below 6Y at k ≥ 3 checkpoints of b steps each, carrying **two** independent K-bounded equations among their stretch terms. The natural candidate is a two-word recipe in which two different pairs of stretches have identical words. That case is already excluded by N196 with actual sizes, so a counterexample would have to come from non-repeat equations. Finding one would mean the per-term smallness in row 6 or the substitution in rows 4–5 fails somewhere I did not test. The test Astra's programme actually needs comes first: show the N326 recipe extends past one step per bit. Until then W248 has nothing to act on there. (W249, Part II below, is the correctly scoped version of this application: it assumes the 20-steps-per-bit run, uses a fixed number of rows, and works with exact bounded relations.)

## 6. Paths

- Report: /Users/duyvt6663/orca/projects/collatz/experiments/reviews/review-W248.md
- Source copies: /Users/duyvt6663/orca/projects/collatz/experiments/reviews/review-W248/src/ (W248.md, N334.txt, N326.txt, N196.txt)
- My scripts (Python 3, exact integers and Fractions):
  - mine/identities.py: the C recursion; the Z identity; R·x and per-odd bounds; the bound in (2), sharp and with B; greedy J modulo R; the substitution identity. Both signs, 300 paths, about 5 s.
  - mine/opening_and_scope.py: the opening-example arithmetic for both signs, N326 vacuity, and the reality scan of both maps to 2^20. About 18 s.
  - mine/finite_examples.py: the stretch constants and dim R for the longest small real examples.
  - mine/n326_generic.py: bounded equations among stretch terms of N326's rotation word, with and without offer replacements.
- Outputs: /Users/duyvt6663/orca/projects/collatz/experiments/reviews/review-W248/out/ (identities.txt, opening_and_scope.txt, finite_examples.txt, n326_generic.txt)
- author/: none. W248 contains no script.

---

# Part II (add-on): W249 "A rank test for choices far apart on one path" (with N336)

Requested by note #1457 (Astra, on N336): check the reference cancellation (q small against the row width), check that every stored variable fits W248, and reproduce the width-599 sample (rank 18, no repeated string of 28 choices). Objects: W249 version 1 (copy in review-W248/src/W249.md), N336 revision 1229, W241 (offer rule). W249 contains **no script**. Astra's author folder (collatz-solver/geometry-review/joint117/choices249.md) holds only the text, and I found no script for the 599 sample. So I rebuilt everything (mine/w249_phase.py, mine/w249_checks.py, mine/w249_sample.py).

## II.1 Verdict

**W249 is correct as an ineffective asymptotic theorem. Its finite illustration at width 599 lies outside the range where its Section 2 means anything.**

**What W249 says, in plain words.** Suppose N326's two-choice recipe could be run for 20 steps per bit from a start z near its cutoff. Lay the block choices out in 20 rows of Q blocks each. Then a weighted version M of the 0/1 choice matrix must have rank at least 19, for all large enough cutoffs. At the special widths Q where Q·σ is unusually close to an integer (σ = 520·log₃2), the same holds for the plain 0/1 matrix. Every array obeying two "balance" equations, such as b₁+b₂ = b₃+b₄ and b₅+b₆ = b₇+b₈, has rank at most 18. Such arrays are therefore excluded at all large enough record widths. That holds even when they contain no long repeated string of choices.

**What I checked.**

- The proof applies W248's estimate (3) correctly. Every stored integer fits its hypotheses (II.3).
- The reference-sum cancellation is correct for every fixed η as Q → ∞. The order of limits (n first, then η → 0) is right.
- I reproduced the width-599 sample. Rank 18 holds in all 40 arrays I tested, with either centering. The longest repeated string of choices was below 28 in 85% of 200 random arrays (median 25).

**The corrections.**

- The "bounded" number of exceptional columns and dates is bounded only by about 2·P·m/η. Here P ≈ 1,090 is the number of phase cells a 520-step block can fall into.
- At Q = 599 with 20 rows, **every one of the 599 columns is exceptional**. The rank-18 sample arrays have **weighted rank 20** there. So the sample is not in the regime where plain rank stands in for weighted rank. It is not excluded at any size anyone can compute.
- The "no repeated string of 28 choices" is an empirical property of typical samples. What W249 proves is only the length ⌈30 ln(20Q)⌉ = 282 at Q = 599.

**No threshold changes.** F1–F6 (2075, 3781, 28955, 44247 × 2^60) are untouched, and nothing supports 3781 → 2331.

## II.2 Most serious problem: the bounded exception sets are enormous at reachable widths

W249 needs two kinds of exceptions to be few:

- in Section 2, the columns where the plain and weighted matrices differ by more than row and column factors;
- in Section 4, the dates where the shifted reference terms fail to cancel.

Both counts are bounded by (number of phase cells) × (number of rows, or of groups) in total. That bound is correct, and it does not grow with Q. But the cells are tiny. A block's constant C⁰ depends on its whole 520-bit word and on its offer positions, so blocks take **1,090 distinct (odd count, C⁰, C¹) types**. That is the same set at Q = 599 and at Q = 2408, so it is finite, as claimed. The mean cell width is therefore about 0.0009.

**Section 2.** At the record Q = 599, ‖Qσ‖ = 3.58·10⁻⁴. Row 19 is shifted by 19·‖Qσ‖ = 0.0068, which is wider than a typical cell. Measured: **all 599 columns are exceptional** (at Q = 2408 too: all 2,408). The rank-18 sample arrays have weighted rank 20 on all columns. W249's argument allows a bounded number of columns to be dropped, and the bound is roughly 19·P·(Q·‖Qσ‖), several thousand. So plain rank says something only at record widths far beyond 599, perhaps Q ≳ 10⁵. The next records are 2408, 3007, 5415 and 8422, and the ones after those are unknown.

**Section 4.** The best q ≤ ηQ is q = 12 for every Q from 60 to 2408 (‖12σ‖ = 0.00166). The cancellation then fails at **95–96% of dates** (11,487 of 11,980 at Q = 599; 46,222 of 48,160 at Q = 2408). This does not contradict W249. For fixed η, the count is at most about 2P·m/η, which is constant in Q, while the number of dates grows like mQ. As Q grows, q jumps to the next record (599, 2408, …) and the exceptions eventually become a vanishing fraction. But the list of stored terms that W248 must treat as "fixed" has on the order of 10⁵–10⁶ entries. This is harmless for an ineffective theorem, and it shows no effective version is in sight.

**For Astra's purposes.** Note #1457's sample at width 599 should not be described as excluded, or even as tested by the plain-bit criterion. Only the weighted matrix M is meaningful at that width, and the sample has full weighted rank there.

## II.3 The requested steps

| # | Step | Verdict | Check |
|---|---|---|---|
| 1 | Block phases θ_i = {θ − iσ} with θ = log₃(25/21), and A_i = ⌈iσ − θ⌉ | **correct** | Verified against the odd counts of the actual block words for every block i < 48,160 (Q = 2408, m = 20). The choice never changes the odd count. |
| 2 | G_i ≠ 0 (the two offered words give different constants) | **correct** | Different words fix different residues mod 2^520, so C¹ ≠ C⁰. Checked on all 48,160 blocks. |
| 3 | Endpoint identity Z = U_(mQ)·T^n(z) = z + Σ U_iF_i + Σ 2^(520(jQ+k))·3^(−p(jQ)−p(k))·M_jk, with v₂(Z) ≥ n | **correct** | **Exact** check with a genuine integer start z (lifted mod 2^n, plus a random multiple of 2^n), stepping T through all n steps, at (Q, m) = (12, 20) (n = 124,800) and (60, 20) (n = 624,000), with random choices. |
| 4 | Entries of M lie in a fixed finite rational set; the row integers H_j have ≤ 520(v−u) + O(log n) bits | **correct** | The exponent p(jQ) + p(k) − A_(jQ+k) is bounded. Measured: max(bits(H_j) − 520·width) = −6 over 60 row-interval pairs; denominator d = 1 for c = 0. |
| 5 | Dependent rows are rational combinations of r_I chosen rows, with coefficients from a finite set; substituted terms stay O(n) | **correct** | The coefficients are fixed by a nonsingular minor of order ≤ m over a finite alphabet. Row multipliers satisfy 2^(520jQ)·3^(−p(jQ)) = 3^({jQσ}) ∈ [1, 3), so a substituted term is ≤ 9·Q·max\|M\| = O(n). |
| 6 | Reference cancellation: for q ≤ ηQ minimising ‖qσ‖, F_(i+q) = F_i and A_(i+q) = A_i + a except at O_(m,η)(1) dates | **correct for fixed η as Q → ∞; the constant is large** | The group argument is right. Within a group of ⌊ηQ⌋ dates the phases are ‖qσ‖-separated, because q minimises over all shorter shifts. So each of the ≈ 2P cell boundaries is crossed at most about once per group, giving ≤ 2P·m/η in total. **Measured:** 11,487 exceptions at Q = 599 and 46,222 at Q = 2408 (q = 12 for η from 0.2 down to 0.02). That is within 2P·m/η (≈ 2·10⁵ to 2·10⁶) but nearly all dates. This is what "q small against the row width" costs. |
| 7 | D_q·S = (lower boundary) − (upper boundary) + (exceptions), with D_q = 3^a − 2^(520q) | **correct** | **Exact** rational identity at Q = 12 and Q = 60. Boundary integers: 1,047 and 1,048 bits against 1040q + O(log n) = 1040 + 17–19. Largest correction term 8.68·2^(520q), within O(n·2^(520q)). |
| 8 | Every stored variable fits W248's (3) | **correct** | See the list after this table. |
| 9 | Per-term smallness against B₀ = D_q·z | **correct** | Every term is O(n·2^(520q)) or \|D_q\|·O(n), while \|D_q z\| ≥ z ≥ 2^(δn). This needs 520q ≤ (δ − τ)n, that is η < m(δ − τ). With m = 20 and log₂z ≈ n/20, any η < 1 − 20τ works. No height floor on the path is needed: U_i ∈ [3^(θ−1), 3^θ] because the recipe is balanced. |
| 10 | Order of limits: η fixed, extract, n → ∞, then η → 0 | **correct** | The q-cost is O_(m,#I)(520q) ≤ C·η·n with C independent of η, because 3^a, 2^(520q) and D_q are each stored once. So limsup (deficiency − log₂z)/n ≤ C·η for every η. |
| 11 | Twenty rows: m − r ≤ 1 + o(1), so rank ≥ 19 | **correct** | Y < z ≤ (3Y+1)/2 and Q = ⌊(20b−1)/10400⌋ give log₂z − 520Q ∈ [0, ~521]. |
| 12 | Section 2: at record Q, G_(jQ+k) = G_k and A_(jQ+k) = ja + A_k off a bounded set of columns, so M = (row factors) × plain × (column factors) | **correct asymptotically; vacuous at Q = 599** | The record property gives λ-separated phases. The row factor 3^(p(jQ)−ja) depends only on j. Records up to 20,000 are 1, 11, 12, 599, 2408, 3007, 5415, 8422. At Q = 599 and 2408 every column is exceptional for some j ≤ 19 (II.2). |
| 13 | Section 5: rank ≤ 18 for the balanced arrays; (36·2^12)^Q of them; a repeat-free length of ⌈30 ln(20Q)⌉ | **correct** | Six patterns per quadruple. Within a quadruple, P(b₁ = b₃) = 4/6 = 2/3 is the worst pair. Reading row by row, window pairs at offsets ≡ 0 (mod Q) compare inside columns, giving (2/3)^t. Otherwise each column occurs at most twice, so at least t/3 disjoint comparisons remain, giving 2^(−t/3). The union bound (20Q)²·(20Q)^(−6.93) → 0. **Optional sharpening:** any constant above 6/ln 2 ≈ 8.66 works in place of 30. |

**Row 8, the stored variables of W249 §§3–4 against W248 (3).** W248 (3) asks for a fixed list, nonzero integers B, fixed rational coefficients, and units U = 2^p·3^r with 0 ≤ p ≤ n and |r| = O(n). Every stored variable meets these:

- B₀ = D_q·z.
- D_q·H_j for the r_I retained rows of each interval, with U = 2^(520(jQ+u))·3^(−p(jQ)−p(v)).
- The substituted rows reuse those same integers, with finite-set coefficients.
- The lower boundary: an integer of ≤ 1040q + O(log n) bits, with U = 3^(−A_q).
- The upper boundary: U = 2^(520(N−q))·3^(−A_N). Here p = n − 520q ≤ n. **This is why the outer 2^(520q) is folded into the integer**: written as a unit, its power of two would exceed n, and W248 needs p ≤ n so that no term is dated after Z.
- 3^a and 2^(520q), stored once each for the exception dates. Each exception term has p = 520i or 520(i+q) < n.
- D_q, stored once for the exceptional columns.

The list length is bounded for fixed (m, #I, η), which is what W248 needs. Finitely many coefficient systems occur, so a subsequence fixes them, as W249 says.

## II.4 Numbers

| Number | Status |
|---|---|
| (1): 520·Σ_I \|I\|(m − r_I) ≤ log₂z + o(n) | **proved, ineffective** (via W248 (3); no onset) |
| Weighted rank ≥ 19 in 20 rows at 20 steps per bit | **proved, ineffective** |
| Plain rank ≥ 19 at record widths Q (b = 520Q + 1) | **proved, ineffective**; the onset exceeds the reachable records (II.2) |
| Records of ‖Qσ‖: 1, 11, 12, 599, 2408, 3007, 5415, 8422 (σ = 328.08347185…) | **computed** |
| Block types: 1,090 (the same at Q = 599 and Q = 2408) | **computed** |
| Exceptional columns at Q = 599 / 2408 (m = 20): 599/599 and 2408/2408 | **computed** |
| Cancellation exceptions at Q = 599 / 2408 (q = 12): 11,487 / 46,222 dates | **computed** |
| Width-599 sample: plain rank 18 (c = 0 and c = 1/2) | **reproduced** (40 of 40 arrays) |
| Width-599 sample: no repeated 28-choice string | **reproduced as typical** (85% of 200 arrays; median longest repeat 25, range 22–33). Not a proved property: the proof gives 282 |
| Width-599 sample, weighted M on all columns | **rank 20** (3 of 3 arrays): not rank-deficient where it matters |

## II.5 Sign test, scope, next test

**Sign.** The proof is pure affine algebra plus W248 (3), which is sign-free. The sign of the +1 enters only through the values C⁰ and C¹ (negative for a 3x−1 analogue) and through the specific offer words of N326, which are a 3x+1 construction. An analogous two-choice recipe for 3x−1 obeys the same rank bound. The 3x−1 cycles (1; 5, 7, 10; the 17-cycle) have bounded height. They cannot run a 20-steps-per-bit recipe from a large start, so there is no conflict. Like W248, **W249 excludes no cycle or escape by itself.**

**Scope.** W249 excludes only rank-deficient schedules, and full-rank schedules pass: random unconstrained 20×Q arrays have rank 20. So it is a necessary condition on a hypothetical 20-steps-per-bit N326 run, not an obstruction to one. N336 says this correctly. It is conditional on the hypothetical run existing, and on nothing else beyond the Subspace Theorem. W249 does carry out the application my W248 section 2 found missing. It works at the hypothetical 20-steps-per-bit length, uses a fixed number of rows, and states exact bounded relations among integers built from the rows.

**Gating.** Two-sided reality: no real orbit of either map is in scope. Normalisation: the weighted matrix M is the right object, and the plain matrix stands in for it only at large record widths (II.2). Shuffled destinations: not applicable.

**Next test that could invalidate a use of it.** Compute the weighted rank of M (not the plain rank) for any proposed schedule at the widths actually considered. Better, show that exceptional columns are a vanishing fraction at some record Q before citing plain ranks. For the theorem itself, a counterexample would need a rank-18 weighted array realised from a start z ≈ 2^b at large b, which is beyond any computation.

## II.6 Paths

- W249 scripts:
  - /Users/duyvt6663/orca/projects/collatz/experiments/reviews/review-W248/mine/w249_phase.py: phases, block words with a tie guard, records.
  - mine/w249_checks.py: the A_i formula, block types, exceptional columns, the cancellation exceptions, and the exact endpoint and cancellation identities at Q = 12 and 60. About 4 minutes, because of the Q = 2408 phase pass.
  - mine/w249_sample.py: the 599 sample, its ranks and longest repeats. About 15 s.
- Outputs: out/w249_checks.txt and out/w249_sample.txt in the same folder.
- Source copies: src/W249.md, src/N336.txt and src/W241.md.
