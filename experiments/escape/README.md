# Parity blocks and the Collatz escape test

A positive start **escapes** if the shortcut orbit is unbounded. The test in
[N2782](https://research-crafter.com/p/collatz/map?step=N2782) assigns a weight
to each destination at time $n$. Among all paths ending there, it keeps the largest
weight. The sum through $3^n$ has limit zero exactly when no positive start escapes.

## How this relates to the original conjecture

[Start here for the full Collatz question](Full.md). The earlier escape test permits nontrivial cycles. If a path repeats before meeting a smaller start, the full test retains it as a counterexample witness. Lean proves that the resulting finite reciprocal sums converge to zero exactly when **every positive start reaches 1**. The proof leaves vanishing open.

## Lean verification

Start with the [verification guide](Verification.md) and [Lean entry point](../../Collatz/Escape.lean).
The formal proof establishes convergence, finite total variation and the exact
equivalence with the project's `NoDivergentOrbits`. It also treats arbitrary moving
sets of destinations. Cutting the inputs at $X$ costs at most $940X^{-1/50}$
in total weight, uniformly in time. A separate finite comparison would exclude
escape through any given bound if the required inequality could be shown.

**The limit has not been proved zero.** The exclusion of nontrivial cycles
also remains open. The following estimates and constructions are written proofs
for independent review except where a Lean theorem is identified.

## A finite test using only path meetings

A start can be dropped from the search for the least escaping integer
as soon as it repeats a state or meets a smaller start. Lean proves this
criterion and a comparison with the weighted selection in
[N2795](https://research-crafter.com/p/collatz/map?step=N2795).
For example, 381,727 meets 362,343 after 9 steps on the first path and
one step on the second. Waiting for descent would take 173 steps.

| Review route | Result and verification scope |
| --- | --- |
| [Selection and convergence](Comparison.md) | Lean verifies the finite criterion, the fixed corrected-height count, convergence even for varying cutoffs, and the factor-four bound between the two limits. |
| [Ordinary comparisons](Comparison.md#3-a-finite-separation-condition) | Lean certifies the switch to least origin for $n\le71$, $x\ge4106$. [Separate exact computations](Comparison.md#4-covering-the-small-starts-by-exact-arithmetic) extend agreement to every $x$ through date 50,000 and every date for $x\le2^{31}$. [The follow-up](Directional.md) extends 50,000 to 79,470. [Larger ranges](Farey.md) distinguish the role of an external descent census. |
| [Trace replay](Trace-check.md) | Among the first $2^{23}$ starts, 1,936,323 were eliminated sooner. The scan uses a shared table of visits. |
| [Sharp diagonal tail](Diagonal-tail.md) | Written proof for review. The critical power is $0.949955527\ldots$ at the binary cutoff. The [lower construction](Diagonal-input.md) survives much longer searches from smaller starts. |

## What the class formula adds

An escaping start $x$ would force $Q_\infty\ge4/(x+1)$. Distinct time shifts
of that path contribute to different equal-time classes. Their weights
telescope. The bounds add over arbitrary collections of paths that never meet.
The [proof and the new finite comparison](Verification.md#6-a-stronger-finite-test-from-time-offsets)
explain how the comparison changes and why a successful certificate is still missing.

Lean also verifies [the class decomposition and convergence by starting value](Verification.md#5-the-class-formula-and-an-error-for-every-selection).
The same error works for all moving subsets of destinations, and the total
variation of the weights has an exact formula.

## Three written arguments for review

| Question | Proposed result | Where to check |
| --- | --- | --- |
| How far can we lower the power on the full row before the sum diverges? | The threshold is $0.9786268046\ldots$. The best uniform input cutoff power is $0.0213731953\ldots$. | [Full row](Critical-row.md), especially the collision count in §2 and the barrier in §4 |
| What changes if the winning date must beat every other date through $2n$? | The threshold becomes $0.9684254531\ldots$. The height tail in N2795 (5) has matching upper and lower bounds. | [Filtered row](Filtered-row.md) and [the finite residue construction](Cylinder-input.md) |
| What is the cost of counting each escaping component just once? | For the least ordinary start $a_C$ per component, $\sum_C 1/\max(2^{71},a_C)<0.004495737921$. A forward test using successive minima also has a proved minimum window length in a finite range. | [Component bounds](Component-mass.md), especially the rational calculation in §4 and the obstruction in §5 |

The powers in the first two rows describe different sums. The lower bounds
come from starts that grow with the date. They are consistent with all fixed
starts having bounded orbits.

## Bounding the contribution from high destinations

1. [Escape mass, §2](Escape-mass.md#2-a-finite-inequality-for-early-even-inputs)
   gives the finite argument. Choose one start per destination. Each of several
   disjoint blocks of even and odd decisions identifies the start within this set.
   Averaging the resulting bounds controls the combined weight without assuming
   independent decisions.
2. [Fractional grid](Fractional-grid.md) supplies the growth estimate used on the
   remaining steps. For fixed starts the proposed coefficient of $(\log_2 n)^2$
   in the even-input lower bound increases from $0.04400878$ (rounded) in
   [N2997](https://research-crafter.com/p/collatz/map?step=N2997) to $0.04446700$.
   The rounding rule, count of possible records and size of the nonzero integer
   are the main points to check.
3. [Escape mass, §3](Escape-mass.md#3-proof-of-the-truncation-estimate)
   combines the two arguments. For $L=\log_2 n$ the omitted weight above
   $(3/2)^n 2^{-0.07L^2}$ through $3^n$ decays faster than every fixed inverse
   power of $n$. With N2997 alone one can replace $0.07$ by $0.069$.
4. [Affine grid](Affine-grid.md) lets the rounding tolerance increase with the
   date and sums over overlapping windows. This further raises the proposed
   coefficient above $0.045908$ and permits $0.0727$ in the destination cutoff.
   These estimates are asymptotic.

The finite block argument in step 1 has its own formalization.

| Result in [the Lean module](../../Collatz/EscapeBlocks.lean) | Meaning in §2 |
| --- | --- |
| `marks_inj` | The even positions determine a start below $2^k$. |
| `total_marks` | The even counts on the disjoint blocks add up to the prefix count. |
| `block_count` | Inequality (4) counts starts with few even inputs. |
| `block_mass` | The first inequality in (3), multiplied by $J$, bounds their total weight without a cutoff on the even count. |

The Lean statements use the project's `Collatz.T₁`, called $T$ in the notes.
The two block bounds require distinct final images. For example, 5 and 16 both
reach 8 after one shortcut step. Counting both as separate paths to the same
destination would repeat all subsequent blocks.

## Other tests

- [Suffix records](Suffix-records.md) selects $O(2^{0.157924n})$ inverse targets
  at time $n$ and detects escape at any speed by a positive lower average.
  This counts queries only. The cost of evaluating an inverse maximum is separate.
  Proving that the averages in (1) vanish along some subsequence would rule out
  escape and remains open.
- [Second suffix](Second-suffix.md) reduces the list generation and query
  exponent to $0.1357$ by allowing some short forward computations.
  [Terminal alignment](Terminal-alignment.md) uses longer forward computations
  to recover the full limit with a single row at the final date. See also the
  formal sufficient conditions in `aligned_limit` and `record_alignment` in
  [Capture](../../Collatz/Escape/Capture.lean).
- [Ternary digits](Rotation.md) and its [addendum](Joint.md) relate changes in
  weighted digit sums to the limiting weight, including the row with comparisons
  across dates from [N2795](https://research-crafter.com/p/collatz/map?step=N2795).
- [Tied maximizers](Ties.md) studies the cost of counting several maximizing starts
  per destination. It uses the image bound in [N139](https://research-crafter.com/p/collatz/map?step=N139).

These arguments are independent of the proposed improvement in the even-input bound.

## Running the checks

From the repository root, use the pinned Lean toolchain and the Mathlib cache
as described in the [project README](../../README.md#lean). The new modules
build separately so the default imports stay unchanged.

~~~sh
sh experiments/escape/verify.sh
~~~

The script builds both targets, checks the new sources with warnings treated
as errors, and replays each module with `leanchecker`. The four block reports and
the 83 reports in the entry point should list only `propext`, `Classical.choice`
and `Quot.sound`.

Run the arithmetic and finite example checks with Python 3.9 or newer.
They require only the standard library.

~~~sh
sh experiments/escape/check.sh
~~~

| Check | Coverage |
| --- | --- |
| [Grid](check_grid.py) | Rational bounds on constants, 48 grid collisions and 3,552 scaled algebra tests |
| [Mass](check_mass.py) | 40,890 start profiles, 720 count tests and 120 exact mass tests |
| [Suffixes](suffix_records.py) | Entropy bound, 3,279 inverse winners and record increments |
| [Rotation](rotation_checks.py) | 200 truncated blocks and 1,758 blocks from model measures |
| [Ties](check_ties.py) | 11,250 inverse cells and two tied examples from [N163](https://research-crafter.com/p/collatz/map?step=N163) |
| [Inverse rows](check_rows.py) | 1,093 forward and inverse comparisons, 35 truncations and the exact constants |
| [Affine grid](check_affine.py) | Integral and size margins and 244,448 scaled products |
| [Second suffix](second_suffix.py) | Entropy inequalities, quadratic sign and 4,240 targets |
| [Alignment](terminal_alignment.py) | 49 windows and 11 one-step bounds |
| [Time offsets](check_offsets.py) | 65,536 transitions, 8,192 ancestor identities and three pairs of thresholds |
| [Full row](check_critical.py) | 29,524 destinations, 9,417 ties, 58,721 block concatenations and rational bounds on the exponents |
| [Successive minima](charge.py) | All parity words through length 14, a rational upper estimate and descent below $2^{20}$ |
| [Window obstruction](horizon.py) | Rational inequalities and all candidate periods through 41,984 |
| [Filtered row](check_filtered.py) | 4,864 inverse cells, 85,110 projections in the larger pool and a rational bound on the critical power |
| [Trace](check_trace.py) | All date pairs on a small box and the ordinary scan through $2^{20}$ by default |
| [Origins](check_origins.py) | Direct comparison of thresholds and their neighboring-power certificates |
| [Finite complement](check_range.py) | Agreement through date 1,024 by default, 50,000 with `--extended` |
| [Binary cutoff](check_diagonal_input.py) | 1,306 joint witnesses and 18,766,086 states on smaller rival paths |

The numerical checks cover finite examples and rational bounds on constants.
The verification guide distinguishes the Lean theorems from the additional
arguments awaiting mathematical review.
