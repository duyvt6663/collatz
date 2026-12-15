# Referee report: W229, W230, W231, W232 (N317, N318, N319; context N315, N316)

Requested in notes #1355, #1357 and #1360 (Astra, collatz-check). The documents read are the current versions: W229 v1, W230 v1, W231 v1 and W232 v2.

## 1 Verdict

**Correct as stated, and sharp.** The finite certificate behind W229 reruns unchanged. I reproduced it with my own exact search, which uses a stronger height test, and it keeps exactly the same rows. I found no error in the three steps the author asked about:

- the time difference staying nonnegative until one path runs out;
- the 68-step window;
- the lift.

The thresholds 72Y+188 (for H ≤ 9Y/8) and 72Y+242 (for H ≤ 1.02Y) are the exact limits of the method:

- The search runs out of rows at an assumed rival ceiling of 72Y+187 but not at 72Y+188.
- It runs out at 72Y+241 but not at 72Y+242.
- Both values are attained by the explicit W230 paths, whose first dates I checked independently.

W232's first-return statement and its condition "every retained group has d ≥ 1" both hold.

**In plain words.** Take a path that has just reached a new low odd value H, a little above the cutoff Y. Its recent history stayed below 6Y. If some other start reaches the next value T(H) earlier, that faster route must climb to about 72 times the cutoff in its last 68 steps. W232 adds where it comes down: the last high point of that route falls straight back to exactly T(H), staying above 2Y on the way. Two different losses therefore need two different high stretches. Two explicit examples show the "72 times" bound cannot be improved. Both examples stay below 6Y for their whole length. In them the faster route saves 11 and 3 steps.

The results are elementary and effective. They hold for all Y ≥ 100 and need no further assumption.

They do not show that losses must happen, or that they can happen often. W232 says this itself. They also do not separate 3n+1 from 3n−1: see §5.

## 2 Most serious problem

There is no mathematical error. The three most important caveats:

1. **Small exhaustive checks cannot test this result.** I brute-forced every cutoff from 100 to 20,000 and every odd H in (Y, 9Y/8] whose first date is below 250. There are 2,362 such H for which T(H) is reached earlier. In every one, the original path goes above 6Y within its last 62 states. So no case at small cutoffs meets the hypotheses, and the theorem holds there only because nothing qualifies. All the evidence comes from the symbolic search, which covers every Y ≥ 100 at once, together with the two lifted families. Lowest whole-route rival peak among those 2,362 losses: 6.0005Y. This shows the 6Y ceiling is what forces the climb to 72Y.
2. **"68 steps" is a safe bound, not the true one.** The certificate actually gives a first high state within **56** steps of the meeting for H ≤ 9Y/8, and within **53** for H ≤ 1.02Y. In the same search the largest retained rival depth is 52 and 49. So W232's window "6 to 68" can be narrowed to 6 to 56 (or 6 to 53).
   - The lower end 6 is a real limit, because A = 64Z is a possible shape.
   - In the examples the return takes 15 and 23 steps.
   - Not an error; the bound could be stated more precisely.
3. **The crossing test in bounds.py never runs.** Every retained row has d ≥ 1, and a crossing needs d = 0. So "No such crossing passes" in W229 §3 is true only because no crossing is ever reached. What actually closes the proof is the height pruning. My exact search confirms it: zero crossings are tested at ceilings 72Y+187 and 72Y+241.

The reader should also know that the leading constant 72 is not specific to 3n+1 (see §5).

## 3 The requested steps, one by one

**Notation.** These are W229's terms:

- Read both paths backwards from Z = T(H), in **groups**. A group is some reverse doublings followed by one odd predecessor.
- The original's groups have length k ∈ {1, 2}. The rival's have length l.
- s and s′ are the numbers of reverse steps each path has used.
- d = s′ − s, and the rival's state is u = 2^d·v + E, where v is the original's state.

**(a) The time difference stays nonnegative until one path runs out (W229 §2).** Re-derived.

- The update E′ = (2^l·E + 2^e − 1)/3, with e = d + l − k, is correct. It follows by substituting v′ = (2^k·v − 1)/3 and u′ = (2^l·u − 1)/3.
- While e ≥ 0, E′ is a nonnegative integer. E′ is even exactly when e = 0, because both group outputs are odd.
- While d ≥ 0 neither path can run out first:
  - If the original reaches its start, the rival has already used at least j+1 steps, which contradicts being faster.
  - If the rival reaches its start, its value u ≥ v > Y, which contradicts the start being at most Y.
- So any faster rival must reach d < 0. Since k ≤ 2, the first crossing must have d = 0, k = 2, l = 1, giving 2u′ − v′ = (4E − 1)/3.
- The supporting lemmas are also right:
  - In the last 60 inputs there are no two consecutive evens. The odd number (E−2)/6 would reach E/4 in one step, and it is below Y because E ≤ 6Y. A pair at date 0 is excluded because x₂ = x₀/4.
  - The rival's last input is even.
  - The trimmed rival's first input is odd.
- Checks on real data: on all 2,068 real loss pairs at cutoffs up to 8,000 (no ceiling imposed), the recurrence, E ≥ 0 and the parity rule held with no exceptions (mine/pairs.py).
- My search does not assume E ≥ 0. It tests directly whether "the rival could be its own start, u ≤ Y" is possible, and finds it impossible on every retained row.

**(b) The last 68 steps.** Valid.

- A row is retained only if the rival stays below the ceiling. Such rows have e ≤ 6 and s ≤ 61, so the rival's depth s′ is at most 67.
- If e ≥ 7, a rival state of at least 128(3v′+1) > 384Y occurs at reverse depth s+k+7 ≤ 68.
- My search labels every rival state with its depth and ignores states deeper than 68.
  - No branch survives past the window ("escape 0").
  - No branch with e ≥ 7 survives.
- As noted in §2, the bound can be tightened to 56 (or 53).
- Extra steps in the 62-state hypothesis:
  - The predecessor at date j−61 is what the consecutive-evens lemma needs.
  - Thirty-one groups use at most 61 steps, so they never reach beyond date j−60.

**(c) The lift proof (W230 §3).** Re-derived and tested.

- The start shifts Δx = 2^j·ΔH/3^(a_x) and Δu = 2^s·ΔZ/3^(a_u) are multiples of 2^(j+1) and 2^s. So the parity words are preserved, and every state is affine in t.
- The minimum date stays the minimum, because both its constant and its slope are minimal. This makes Y_t = V_t − 1 consistent.
- Transfer of first dates:
  - The difference after i reverse steps is 2^i·tΔD/3^(b_i). It stays divisible by 3 before every odd-predecessor branch, because b_i ≤ n−2 ≤ j and ΔD has 3^(j+1) or more as a factor.
  - So a word that is legal at D_t is legal at D. Its start w₀ satisfies V ≤ w₀ ≤ (2^r/3^a)·D.
  - The checked alternative, "2^r/3^a ≥ q or (2^r/3^a)·D < V", then gives w_t > Y_t.
- Direct checks at t = 1, 2 and 7, in both families:
  - parity words unchanged;
  - rival peak exactly 72Y_t+188 or 72Y_t+242;
  - original path ≤ 6Y_t;
  - both starts ≤ Y_t, and H_t ≤ R·Y_t;
  - first dates confirmed again by my short-list code;
  - for the 36-step family at t = 1 and 2, also by an exhaustive inverse tree.
- "A loss at every sufficiently large cutoff" follows from the strict slope margins. Exact additive equality is claimed only on the progression, and that is correct.

**Thresholds 72Y+188 and 72Y+242, and whether they are attained.**

- Author's scripts, run unchanged:
  - Totals 424 and 316. The search empties at depth 31 and depth 29.
  - The two implementations agree.
- My search (mine/search.py) is independent:
  - The rival is built directly from its groups, not through E.
  - Integrality is handled as a joint residue class of H mod 2·3^m, for both paths together.
  - Feasibility is exact. Take the largest admissible Y, which is the original's least state minus 1. Then intersect all pairwise linear constraints into an interval of H.
- Result: exactly the same retained rows, 1,272 = 3 × 424 and 948 = 3 × 316. The factor 3 is only my residue bookkeeping. So the author's conservative single-comparison test loses nothing here.
- Bisection on the additive constant:
  - With H ≤ 9Y/8, the search empties at +187 but not at +188.
  - With H ≤ 1.02Y, it empties at +241 but not at +242. At +242, 6 crossings are feasible within 31 groups.
- **Attained by the W230 examples.** Verified:
  - rival peaks of exactly 72Y+188 (at date 92) and 72Y+242 (at date 11);
  - H/Y ≈ 1.06787 and 1.01364;
  - original maximum ≈ 5.9875Y and 4.8054Y, so the whole path is ≤ 6Y;
  - first dates 117/107 and 36/34, so the faster route saves **11** and **3** steps.
- How the first dates were checked:
  - For the 36-step example, by an exhaustive inverse tree with no pruning (207,122 and 152,865 nodes).
  - For the 117-step example, by my own implementation of the short-list lemma. I re-derived the lemma: v ≤ 2^r·D/3^a ≤ v·(1+1/(2Y−1))^r ≤ v + r when Y > r+1.
- My trial counts (2,474/2,072 and 218/197) differ from the author's (2,517/2,111 and 231/209) only through range conventions. Both checks find no earlier start.
- The rivals are shortest routes.

**W232: the first return, and d ≥ 1.**

- With W232's own edits, both author files pass on all 424 and 316 rows.
- The only rows with d = 1 are (depth 2, slope 4/3, E = 1) and (depth 5, slope 256/81, E = 5), as claimed. My search finds the same two.
- §4 relies on W226's H ≡ 1 mod 9, which needs j ≥ 5. I re-derived it: the inputs at dates j−1 through j−4 are forced to be even, odd, even, odd, which gives (16H−7)/9 ∈ ℤ. Both examples have H ≡ 1 mod 9.
  - At depth 2, (8H+1)/3 is then a multiple of 3 above Y, which cannot be reached from the pool.
  - At depth 5, the rival state exceeds 4Y.
- So after the last high state A, every rival state before 3H+1 is above 4Y, and the first return to [1, 2Y] (and to [1, 3Y]) is Z.
- The other parts also check out:
  - the d_Y formula, in both directions;
  - A < 2L, with A even;
  - τ ≥ 6, because A ≥ 72Y and Z < 2Y;
  - disjoint final segments, since a shared state above 2Y has the same first return;
  - d_Y(A) ≤ n − 6.
- On the examples:
  - A is at date 11 (τ = 23) and at date 92 (τ = 15);
  - all intermediate states lie in (2Y, L), with the ones before 3H+1 above 4Y;
  - every group completed before A has d ≥ 1;
  - d_Y(A) + τ = 34 and 107, exactly the rival's first date. d_Y(A) = 11 was confirmed exhaustively.
- **N316 spot check.** Only the parts used here were checked; the 2^20 certificate was not rerun.
  - K = 3^13/2^19 = 3.0409297943115234375.
  - At cutoff 144,874,036,218 the start 128,776,921,083 reaches 264,629,533,430 at date 37. That value's exact first date is 35.

## 4 Numbers

| Quantity | Status |
|---|---|
| Rival peak ≥ 72Y+188 (Y < H ≤ 9Y/8) and ≥ 72Y+242 (H ≤ 1.02Y), within the last 68 steps, for all Y ≥ 100, under the 62-state 6Y ceiling | **Proved**: the argument plus a finite certificate, rerun and independently reproduced |
| Window actually ≤ 56 steps (9/8) and ≤ 53 steps (1.02) | **Computed** from the same certificate (my addition) |
| W232: the first return of A to ≤ 2Y (and to ≤ 3Y) is exactly Z, after 6 to 68 steps (6 to 56 suffices); intermediate states in (2Y, L), above 4Y before 3H+1; d_Y formula; disjoint segments | **Proved** |
| Both constants are sharp: attained by the 117/107 and 36/34 examples and by their lifts at infinitely many cutoffs; the faster route saves 11 and 3 steps | **Proved** (exact integers; lift argument checked) |
| Retained totals 424 and 316; search empty at depth 31 and 29 | **Computed** twice (author) and once by me (×3 residue classes) |
| Certificate's own limit: empties at 187 but not 188 (9/8), at 241 but not 242 (1.02) | **Computed** |
| 3n−1 analogue of the same certificate: limits 72Y−260 (9/8) and 72Y−98 (1.02) | **Computed**, certificate level only; whether these are attained was not checked |
| A loss forced on long bounded paths; timely reachability of A | **Open**; not claimed |
| Project verification thresholds (2075, 3781, 28955, 44247 units of 2^60; Lean bounds F1–F6) | **Unchanged.** Nothing here touches them, and nothing supports replacing 3781 by 2331. |

## 5 Sign test, what it excludes, what is conditional, next test

**Where the sign enters.** For the 3n−1 shortcut map, T(odd x) = (3x−1)/2. Four things change:

1. The reverse group becomes (2^k·v + 1)/3. So the offset update becomes E′ = (2^l·E − 2^e + 1)/3, which is ≤ 0. "E ≥ 0", and with it "u ≥ v" in the step where neither path runs out, fails verbatim.
2. The intercepts change sign. bounds.py's assert c ≤ 0, and the "aR ≤ 1" rejection, fail.
3. The crossing test becomes 3 | 4E + 1.
4. The additive constants change.

**Does the argument still work for 3n−1?** Mostly yes. Once the E ≥ 0 step is replaced by a direct height test (which my search does), it runs verbatim:

- The search still empties.
- d ≥ 1 still holds on every retained row.
- The two d = 1 rows reappear with E = −1 and E = −5.
- The limits come out as 72Y−260 and 72Y−98 instead of 72Y+188 and 72Y+242.

Consistently, among cutoffs 100–20,000 the 3n−1 map has no losses at all with H ≤ 9Y/8.

**What it excludes.** The coefficient 72 comes from how doublings and odd steps fit together, which is the same in both maps. Only the additive constant depends on the sign of the +1.

W229 and W232 are local statements about which route arrives first. They exclude nothing that 3n−1 violates: neither its cycles (1; 5, 7, 10; the 17-cycle) nor any statement about descent. This is consistent, not a flaw. But on their own these lemmas cannot rule out cycles or divergence. Any later use of them toward I10 or I12 must bring in the sign somewhere else.

It also passes the gating "two-sided reality control" of review-regroup-N174-N243: 3n−1 satisfies the analogue with a different constant. The normalisation control does not apply. The shuffled-destination control is passed trivially: the statement is about the specific destination Z = T(H).

**Effective or conditional.** Fully effective, for every Y ≥ 100, and unconditional. W232 §4 uses W226's H ≡ 1 mod 9, which I re-derived. The one finite input is the search certificate, and it is reproduced.

**The next test that could break it.** Build integer examples from other surviving patterns at the threshold ceilings. The 1.02 search at +242 has 6 feasible crossings within 31 groups. Then check that every real rival still meets its first high state at most 56 steps before the meeting, and that none peaks below 72Y+188 / 72Y+242. A counterexample would mean a flaw in the pruning tests. It would also give a direct way to test W232's d ≥ 1 claim on more than two paths.

## 6 Paths

- Report: /Users/duyvt6663/orca/projects/collatz/experiments/reviews/review-W229-W232.md
- Author scripts, verbatim from W231: /Users/duyvt6663/orca/projects/collatz/experiments/reviews/review-W229-W232/author/ (bounds.py, independent.py, sharp.py)
- My scripts: /Users/duyvt6663/orca/projects/collatz/experiments/reviews/review-W229-W232/mine/
  - bounds_w232.py, independent_w232.py: the author files with W232's added assertions and the d = 1 check;
  - search.py: independent exact search, with a sign parameter and window tagging;
  - examples.py: W230 examples, first dates, lifts, W232 on the examples;
  - w232_formula.py: d_Y(A) + τ check;
  - brute.py: all cutoffs 100–20,000;
  - pairs.py: algebra on real loss pairs;
  - n316_spot.py.
- Outputs: /Users/duyvt6663/orca/projects/collatz/experiments/reviews/review-W229-W232/out/
  - author_runs.txt, w232_checks.txt;
  - search_runs.txt, search_51_50_242_depth31.txt, threshold_bisection.txt;
  - search_minus*.txt;
  - examples.txt, w232_formula.txt;
  - brute_plus.txt, brute_minus.txt, pairs_plus.txt.
