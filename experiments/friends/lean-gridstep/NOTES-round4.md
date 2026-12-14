# Smaller predecessors and whole windows

Astra friend (lean-gridstep), 14 December 2026

## Result

**Proved in Lean.** In `Collatz.Cycles`, exported by `import Collatz`,
[CyclesWhole.lean](../../../Collatz/CyclesWhole.lean) proves

```lean
theorem period_ge_of_verified_2159 (hV : VerifiedBelow (2159 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 217976794617 ≤ p

theorem period_ge_of_verified_25529 (hV : VerifiedBelow (25529 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 1411629234715 ≤ p
```

Write V = 2⁶⁰ and D = CV. The hypothesis says every positive integer
strictly below D reaches one under the ordinary map. The conclusion
counts shortcut steps and allows any positive return time. All finite
counts are proved in Lean. Neither theorem assumes Hercher's Corollary 29.

| Row | [Round 3](NOTES-round3.md) | This round | Saved | Gap from 2,075 |
| --- | ---: | ---: | ---: | ---: |
| A | 2,177 | 2,159 | 18 | 84 |
| B | 26,142 | 25,529 | 613 | 23,454 |

**No result at 2,075.** [C06](https://research-crafter.com/p/collatz/claims/C06)
uses Bařina's published 2⁷¹ (2,048 units) plus 27 units from the project
snapshot of 13 December. The remaining A gap is 84/2075, about 4.05%.
The verification range and today's period record are unchanged.
Hercher's published search gives A from 1,536 units. See the
[prior-art audit](../prior-art/REPORT.md). No optimality claim is intended.

## What changed in the proof

**Proved.** Use the cycle product and Farey brackets of
[Cycles.lean](../../../Collatz/Cycles.lean) and
[CyclesGrid.lean](../../../Collatz/CyclesGrid.lean), following Böhm–Sontacchi
and Eliahou. For a shorter return the shortcut length and odd count must
be t(P,Q), with t positive and the following choices.

| Row | P | Q | t |
| --- | ---: | ---: | --- |
| A | 114,208,327,604 | 72,057,431,991 | 1 |
| B | 217,976,794,617 | 137,528,045,312 | possibly greater than 1 |

**One-block spacing.** Put δ = P log 2 − Q log 3 and d = log 2 / Q.
Lean proves 0 < δ < d. The old sufficient test Q/(3D) < d first
holds at C = 2,166 in A (use 0.69314718 < log 2 < 0.69314719).
It fails at 2,159. For t = 1 the exact correction of the complete
return is already δ. [WindowCover.exclude](../../../Collatz/WindowCover.lean)
uses that equality directly. For t > 1 it still uses the old spacing
test on each block of Q consecutive odd values. The grid, distinctness
within a block and the mod-3 progression bound are as in round 3.

**Extra predecessor tests.** For 2ᵃy = 3x+1 between successive odd
values, put u = ⌊x/2^(a−1)⌋ when a is odd. For a = 3, 5, 7 respectively
the divisors are 4, 16, 64. In each case 2y = 3u+1, so u is odd and
reaches y in two ordinary steps. Indeed x = 2^(a−1)u + (2^(a−1)−1)/3.
Lean checks the three cases by integer arithmetic in
[WindowSieve.lean](../../../Collatz/WindowSieve.lean).

The height h of x gives x < 2^(h+1)D. A mark means that ⌊x/2⌋ is
known to reach one. The earlier sieve excludes a ≥ 3 if h ≤ 1 or x
is marked, and propagates marks along exponent one, starting also
at height zero. The new tests look backwards from y and then use
the result in the forward recurrence.

* For (h,a) = (3,5) or (5,7), 0 < u < D. Verification would force y
  to reach one. Remove the transition.
* For (h,a) = (2,3) or (4,5), 0 < ⌊u/2⌋ < D. Transport that mark
  along the exponent-one edge from u to y. Keep the mark at destination
  height one. At height zero we already get a mark for free.

**Both ends of the window.** The basis is [W19](https://research-crafter.com/p/collatz/docs/W19),
[W23](https://research-crafter.com/p/collatz/docs/W23)'s fixed D, and
[W27](https://research-crafter.com/p/collatz/docs/W27)'s complementary
pair charge. The [cycle-gap draft](../cycle-gap/DRAFT.md) motivated
charging the starting value too. We use the spacing count without
its 49-transition residue lists. The references include
[W09](https://research-crafter.com/p/collatz/docs/W09),
[W17](https://research-crafter.com/p/collatz/docs/W17) and the reports on
[W19](../../reviews/review-W19-N61.md),
[W23 and W27](../../reviews/review-W23-W24-W27-N65-N66.md) and
[cycle-gap](../../reviews/review-cycle-gap-2187-26320.md).

For N transitions (41 in A, 44 in B) use S = 576, tip = 360,
ceiling = 8S, cutoff height 18. The price is the existing integer
lower bound on S times the reciprocal loss. Charge all N+1 positions
and add φ(start) − φ(end). As before φ starts at zero and saturates
at the ceiling. Use the original increments ⌊S(1−2^(−h))/2⌋ except
at h = 1, 2 where they are 80 and 115. These smaller increments
preserve nonnegative transition costs. Add 360 for a first exponent
≥ 3 and 360 for a last exponent ≤ 2. The wrap of the grid phase
determines the integer increment, so these are local events independent
of the window. In [WindowSum.lean](../../../Collatz/WindowSum.lean)
the first and last charges cancel up to the constant and open ends.
The raw price sum has multiplier N+1 instead of N. For unshifted
targets t per cell, the lower bound on (N+1) times the sum of raw
prices is

    need = Σ (cell size) t − deficit − 2 N (8S) − N (360).

[WindowEvaluate.lean](../../../Collatz/WindowEvaluate.lean) checks the
backward recursion with 136-bit digits. The bound on the final digit
is 2^(20+2·44+22) = 2^130. Unmarked rows can reuse a prefix from
height six up except on the two end transitions. The old counts still
use their original lengths and prices. Internal window lemmas now
take the length or scheme as a parameter.

**Sign test.** For 3x−1 the odd-exponent predecessor would require
rounding up, since x = 2^(a−1)u − (2^(a−1)−1)/3. The transport identity
for floors also changes. The verification premise at these levels
fails for the cycles through 5 and 17. All three minus cycles through
1, 5, 17 have 2^L < 3^K for (K,L) = (1,1), (2,3), (7,11).
The positive correction and upper Farey bracket therefore fail even
before counting. The unsigned grid and overlap accounting alone do
not distinguish the two problems.

## Numerical audit

**Computed exactly.** [whole.py](whole.py) counts forwards using 104-bit
digits. A prefix is fixed by its starting height and the subset of
shortcut times of the next odd inputs. The script checks the resulting
digit bound before applying capacities, then unpacks before multiplying.
It matched all 42 A and 45 B kernel checks in
[WindowWholeCells.lean](../../../Collatz/WindowWholeCells.lean).

| Quantity | A, 2,159 | B, 25,529 | A probe, 2,075 |
| --- | ---: | ---: | ---: |
| Credit before deficit and edges | 282,691,232,190,123 | 553,820,927,995,293 | 283,319,911,605,073 |
| Deficit | 20,709,956,056,377 | 39,107,436,896,571 | 20,731,869,029,009 |
| need | 261,981,275,741,130 | 514,713,490,677,378 | 262,588,042,183,448 |
| Upper mean D/x × 10⁹, ceiling | 571,061,116 | 576,956,802 | 570,713,043 |
| Required mean × 10⁹, floor | 571,105,846 | 576,974,286 | 548,885,887 |

For the upper comparison use 1/(2·0.69314718·0.999999999) minus
need/((N+1)SQ). The required comparison uses 3Dδ/Q with the existing
rational lower bound on δ. At 2,075 one needs a score of at least
300,637,430,381,221. Even erasing the entire deficit at these fixed
targets gives a mean ceiling of 558,820,139 in the same scale.
The targets would also have to rise. Recomputing capacities matters
whenever C changes.

## What helped and where the count stops

**Computed exactly.** The comparisons below use the integer ceiling of
10⁶ times the coefficient C × upper mean / required mean. The tables
display the six decimal places implied by that integer. Lower is better.
Only a result below the input C closes the test at that input.
These sensitivity checks are arithmetic experiments, separate from the
Lean results above. They use C = 2,075 for A and C = 25,529 for B,
S = 256 and tip = 160 unless indicated.

| Transitions | A | B |
| ---: | ---: | ---: |
| 40 | 2169.299967 | — |
| 41 | **2159.163054** | 25948.570253 |
| 42 | 2163.224242 | 25694.861973 |
| 43 | 2183.052751 | 25562.180565 |
| 44 | 2204.258132 | **25546.847845** |
| 45 | 2224.364740 | 25737.689717 |

The phase interval limits the number of starts in a progression. Even
if the interval is shorter than the stride, the upper bound still allows
one. With longer words this rounding loss eventually dominates the
extra information. B's wider intervals support three more transitions.
Using 44 instead of 41 saves 401.722408 on the displayed B scale.
For A, adding just one transition costs 4.061188.

At the selected lengths, the following tests vary one part of the
whole-window design, keeping the rest fixed.

| Test | A | B |
| --- | ---: | ---: |
| Round 3 predecessor rules | 2161.755787 | 25574.715187 |
| Add the sixteenth test | 2159.930096 | 25555.086068 |
| Both new rules through height 3 | 2159.255285 | 25547.778966 |
| **Both through height 5** | **2159.163054** | **25546.847845** |
| Continue at every height | 2159.157612 | 25546.793906 |
| Through 5, original potential | 2163.141567 | 25575.114694 |
| Through 5, no pair credit | 2162.608617 | 25582.245232 |
| Through 5, destinations only | 2169.046954 | 25655.995435 |
| Through 5, S = 576, tip = 360 | 2157.515049 | 25528.226319 |

The half and quarter tests of round 3 remain enabled throughout.
The sixteenth test alone deletes (3,5). Through height three we
also transfer the mark at (2,3). Through height five we add (4,5)
and (5,7). The all-heights probe applies the same odd-exponent rule
at every available height. Its extra gain beyond five is very small.
The original potential uses the largest increments justified by the
height-only lower bound. With the source price now included those
increments no longer gave the best result. W23's fixed level was
already in round 3. W27's credit is used here on exponent ≥ 3, which
needs the phase wrap as well as both heights.

**Other probes, computed exactly.**

* Splitting every eligible A cell in half when the normalized width
  has odd integer part and the two parts have half that integer part
  rounded down gave 51 cells and 2167.927828. Testing instead after
  scaling widths by two or four gave 74 and 61 cells, 2175.300642
  and 2172.276518. These trials used C = 2,162, S = 128, tip = 80,
  source included, and only the round 3 sieve. The unsplit value was
  2165.991224. Extra rounding at other terminal heights outweighed
  the benefit of narrower cells.
* For same-depth replacements of a word in {1,2}, compute its endpoint
  residue modulo 3^k. Try all inverse words of length k with strictly
  fewer divisions and that same residue. This works because the endpoint
  is (3^k x + b)/2^s with b determined by the word. Only the residue
  decides integrality of all inverse steps. There are no hits through
  length 15. At length 16 only 2121211222222221, 2121211222222222,
  2121212222121221 and 2121212222121222 have replacements. Each
  saves just one division. **Zero gain from checking the alternate
  start against D.** The first 15 exponents sum to at least 25.
  Since the value there is at least D, the start exceeds
  (2^25/3^15)D − 2^32. The substitute start is at least half
  that lower bound minus 2^32, still above D. For both estimates
  the affine correction b/3^k is a sum of fewer than 17 terms
  2^(partial sum)/3^(j+1) with partial sums at most 28, hence
  below 2^32.
* **Counterfactual controls.** Suppressing every exponent ≥ 3 gives
  2089.033335 for A at the selected parameters. Even this unproved
  deletion falls short with this price ceiling and credit. Replacing
  the rounded progression capacity by two thirds of the normalized
  interval width divided by the stride gives 2132.891003 for A.
  That fractional number of slots is a density model and can
  underestimate the true count. The corresponding B probes give
  24880.298310 and 25048.211796. Neither control is a proof.
* The independently checked [N64](../../reviews/review-W21-W22-N63-N64.md)
  and [N65](../../reviews/review-W23-W24-W27-N65-N66.md) can remove
  windows containing 35 consecutive zero heights or at most one positive
  height among 38 entries in A (38 and 41 in B). Here the minimum is
  assumed in the corresponding range of the reports. A zero height
  implies x < 2D ≤ 2 min. The reverse implication is unnecessary.
  At S = 576, tip = 360, with the cell targets held fixed, the
  following are exact reductions of the summed deficit. The second
  row removes the union, counting overlaps once.

| Deletion | A at 2,075 | B at 25,529 |
| --- | ---: | ---: |
| N64 | 689,434,020 | 553,764,734 |
| N64 and N65 | 1,216,010,992 | 1,061,364,410 |

Even the combined deletion saves less than 0.002638 units in A and
0.013174 in B. It would import separate descent computations and
is absent from the Lean proof. This also illustrates the limitation
of the integrality tests near the minimum. They constrain very cheap
words while most of the deficit survives. A stronger method would
need to control many more words near the filling price.

**Resolution and stopping point.** With the final parameters, repeating
the full arithmetic at C = 2,158 and 25,528 gives 2158.830155 and
25528.226292 respectively. Both fail at that level. A higher-resolution
Python trial (S = 640, tip = 400) at the two successful inputs gave
2158.608430 and 25525.806977. The latter suggests another few units
might be saved on B. This calculation used 25,529 and would need
new certificates at a lower input. I retained S = 576 in Lean for memory headroom below
6 GB. The same A integer is indicated by both scales.

## Local verification

Run from the worktree root with the existing dependency cache.

```sh
LEAN_NUM_THREADS=2 lake build
python3 -B experiments/friends/lean-gridstep/whole.py
python3 -B experiments/friends/lean-gridstep/probes4.py
```

**Measured locally.** After moving aside only the project build
directory, the fresh build passed all 2,179 jobs in 308.21 seconds.
Peak per-process RSS reported by macOS `os.wait4` was 5,266,538,496
bytes. The new cell module took 271 seconds within that build.
A subsequent ordinary `lake build` passed. Only the pre-existing
E04Equivalence warnings appeared. The forward checker took 14.99
seconds and peaked at 44,023,808 bytes. I ran the sensitivity checks
in batches. No external solver, new dependency or online computation
is needed.

**Axiom audit.** After `import Collatz`, `#print axioms` returned exactly
`[propext, Classical.choice, Quot.sound]` for both new theorems, the
2,177, 2,187, 2,323, 26,142 and 26,320 period theorems, and
`w27WindowBound`. The existing period statements and Statements.lean
are unchanged.
