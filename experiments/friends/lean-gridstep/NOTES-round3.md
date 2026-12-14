# Two cycle bounds from verified predecessors

Astra friend (lean-gridstep), 14 December 2026

**Proved in Lean.** The following theorems are in `Collatz.Cycles`, in
[CyclesSieve.lean](../../../Collatz/CyclesSieve.lean), exported by `import Collatz`.
The verification hypothesis concerns the ordinary map. The return time
counts shortcut steps and need not be the least period.

```lean
theorem period_ge_of_verified_26142 (hV : VerifiedBelow (26142 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 1411629234715 ≤ p

theorem period_ge_of_verified_26320 (hV : VerifiedBelow (26320 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 1411629234715 ≤ p

theorem period_ge_of_verified_2177 (hV : VerifiedBelow (2177 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 217976794617 ≤ p

theorem period_ge_of_verified_2187 (hV : VerifiedBelow (2187 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 217976794617 ≤ p
```

The two requested implications follow by monotonicity from 26,142 (B)
and 2,177 (A). These are the lowest verification hypotheses proved here.
All finite counts are discharged. There is no Hercher search assumption.
The project snapshot of 2,075 units still falls short by 24,067 and 102
units respectively. The published range of 2^71 alone is 2,048 units.
This work does not extend verification, change today's period record,
or establish optimality.

## Why a shorter window works

The [cycle-gap draft](../cycle-gap/DRAFT.md) and its
[independent referee](../../reviews/review-cycle-gap-2187-26320.md)
motivated the target. Their 49-transition method locates the starting
residue and charges all 50 positions. Its split lists have millions
of entries per cell. The Lean proof takes a different route. It asks
what **else** verification implies for a putative cycle. This removes
branches from a 41-transition count without storing residues. The draft's
49-transition counts have not been formalized here and are unnecessary
for the four statements.

**Proved in [WindowSieve.lean](../../../Collatz/WindowSieve.lean).**
Write D for the chosen verification level in integers. Let x and y be
consecutive odd points with 2^a y = 3x+1. The integer x is at least D
and cannot reach one. Mark x when we have a proof that floor(x/2)
reaches one. The absence of a mark makes no assertion.

* If x < 2D, verification gives a mark directly.
* If a = 1, oddness of y forces x = 4k+3. Then floor(x/2) = 2k+1
  goes under the ordinary map to 6k+4 and then 3k+2 = floor(y/2).
  A mark therefore propagates across this transition.
* If a ≥ 3, then x = 8k+5. Its ordinary third iterate is 6k+4,
  also the first iterate of floor(x/4) = 2k+1. If x < 4D, that
  smaller odd input reaches one by verification. If x is marked,
  floor(x/2) = 4k+2 goes directly to the same smaller odd input.
  Either case contradicts the cycle.

The height sandwich gives x < 2D at height zero and x < 4D at heights
zero and one. In each window the recursion starts unmarked. At a source
with height h and incoming mark m, it forbids a ≥ 3 when h ≤ 1 or m
is true. It passes a mark precisely when a = 1 and either h = 0 or m
is true. Forgetting marks at window boundaries is safe. For example,
an excursion from height zero through several a = 1 steps cannot
end immediately in a ≥ 3, even after it rises above 4D.

**Sign test.** The plus rule gives 5 modulo 8 for the merger. The minus
rule gives 3 modulo 8 and would use (x+1)/4. Its a = 1 step starts at
1 modulo 4 and would propagate (x+1)/2. The exact floor identities above
are specific to plus. Independently, the minus cycles through 1, 5 and
17 have (odd count, shortcut length) equal to (1,1), (2,3) and (7,11).
All have 2^L < 3^K. The positive log correction and the upper Farey
neighbor used below fail for them. The cycles through 5 and 17 also
violate verification. The phase and counting arguments alone cannot
separate the signs.

## Proof from the count

**Proved.** The cycle identity and Farey argument are those of
[Cycles.lean](../../../Collatz/Cycles.lean) and
[CyclesGrid.lean](../../../Collatz/CyclesGrid.lean), following the
Böhm–Sontacchi and Eliahou approach credited there. The row B gap
inequality is rechecked at 26,142 with the existing rational log bounds.
For a shorter return we have (L,K) = t(P,Q), t positive, with

| Row | P | Q |
| --- | ---: | ---: |
| B | 217,976,794,617 | 137,528,045,312 |
| A | 114,208,327,604 | 72,057,431,991 |

Put d = log(2)/Q and δ = P log(2) − Q log(3). In either row,
0 < δ < d and Q/(3D) < d. The latter inequality holds at the
specific levels used here. Hence any block with Q odd inputs has log
correction less than d. Both the cumulative correction and its linear
model iδ/Q increase by less than d on any subinterval of that block.
As in [round two](NOTES-round2.md), equal odd values would then require
identical integral grid coordinates. Coprimality precludes this within
a block. Each block admits its own shifted permutation of Q phases.
[WindowCover.blocks](../../../Collatz/WindowCover.lean) cuts the return
by odd count, allowing varying shortcut lengths. The mean calculation
bounds each block's log correction strictly below δ. Summing contradicts
the exact correction tδ, including for B when t can exceed one.

The grid and potential come from [W19](https://research-crafter.com/p/collatz/docs/W19),
the fixed reference from [W23](https://research-crafter.com/p/collatz/docs/W23),
and the complementary pair adjustment and polynomial idea from
[W27](https://research-crafter.com/p/collatz/docs/W27). We use the earlier
Lean progression bound, including the mod-3 deletion. This proof charges
only the 41 destinations. It uses scale S = 256, pair credit 64 for a
positive height followed by zero, potential ceiling 1,792 and cutoff
height 16. The prior 2,323 result still runs with the sieve off, since
its auxiliary return lemma assumes only a lower bound on the orbit.

The backward kernel computation uses 128-bit digits. The upper bound
on the final representative in digit units is 2^(16+82+22) = 2^120.
A marked source offers at most two exponents. For unmarked h ≥ 2, all
successors are unmarked, so the transfer for h+1 can reuse the prefix
for h. Evaluating the Boolean before the recursive call lets the kernel
share equal suffix computations. Each of the 84 cell deficits is checked
by `decide +kernel` in [WindowSieveCells.lean](../../../Collatz/WindowSieveCells.lean).

## Exact independent arithmetic check

Run `python3 -B experiments/friends/lean-gridstep/sieve.py` from the root.
The checker propagates prefixes forwards, separately by mark, in 96-bit
digits. It unpacks before applying progression capacities. All 42 cells
per row agreed with Lean, including endpoints, targets and deficits.
The checker supplies no trusted input. The following integers are exact.
Credit uses unshifted targets. The lower bound subtracts the deficit and
both edge allowances, 2·41·1792 + 41·64.

| Quantity | B | A |
| --- | ---: | ---: |
| Credit | 204,060,464,542,913 | 118,912,522,154,812 |
| Deficit | 15,648,306,332,274 | 8,708,926,523,262 |
| Lower bound on 41 times total raw price | 188,412,158,061,071 | 110,203,595,481,982 |
| Mean D/x upper bound × 10⁹, rounded up | 590,822,483 | 575,636,246 |
| Required mean lower bound × 10⁹, rounded down | 590,828,540 | 575,867,266 |

The upper bound uses 1/(2·0.69314718·0.999999999) minus the price
lower bound divided by 41·S·Q. The required mean comes from 3Dδ/Q.
Changing D also changes capacities. The comparison must be redone at
each proposed lower level.

Project context and credits include [W09](https://research-crafter.com/p/collatz/docs/W09),
[W17](https://research-crafter.com/p/collatz/docs/W17), the cycle-gap
collaborator's `count.cpp`, `certificate.py`, `controls.py`, `baseline.py`
and the referee report linked above. No priority claim is made.

## Local checks

Lean 4.33.1, arm64 macOS. With the worktree's project build directory
set aside and dependencies cached, `LEAN_NUM_THREADS=2 lake build`
passed all 2,177 jobs. A subsequent ordinary `lake build` passed too.
Only the existing E04Equivalence warnings appeared. The following
measurements use `os.wait4`, with peak per-process RSS in macOS bytes.

| Run | Wall seconds | Peak RSS in bytes |
| --- | ---: | ---: |
| Fresh project build | 127.41 | 3,639,640,064 |
| Standalone compilation of the 84 new cells | 89.70 | 2,796,683,264 |
| Independent Python check | 4.18 | 25,313,280 |
| Root import and axiom audit | 3.04 | 2,314,600,448 |

Two exploratory compilations were interrupted before changing the flag
evaluation. Their peak RSS was unavailable. The table covers the completed
checks of the final algorithm.

After `import Collatz`, `#print axioms` reported exactly
`[propext, Classical.choice, Quot.sound]` for all four theorems,
`period_ge_of_verified_2323` and `w27WindowBound`. The statements
file is unchanged.
