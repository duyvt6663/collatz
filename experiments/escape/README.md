# Parity blocks and the Collatz escape test

A positive start **escapes** if the shortcut orbit is unbounded. The test in
[N2782](https://research-crafter.com/p/collatz/map?step=N2782) assigns a weight
to each destination at time $n$. Among all paths ending there, it keeps the largest
weight. The sum through $3^n$ has limit zero exactly when no positive start escapes.

The main estimate here bounds how much of that sum can come from the largest
destinations. **The weight below the cutoff remains an open problem.** These results
also leave nontrivial cycles open.

## What to review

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
   Both estimates are asymptotic.

Only the finite results below have been formalized. The remaining proofs are
written arguments for independent review. References to numbered project notes
identify the inputs used, including those still under review.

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
- [Ternary digits](Rotation.md) and its [addendum](Joint.md) relate changes in
  weighted digit sums to the limiting weight, including the row with comparisons
  across dates from [N2795](https://research-crafter.com/p/collatz/map?step=N2795).
- [Tied maximizers](Ties.md) studies the cost of counting several maximizing starts
  per destination. It uses the image bound in [N139](https://research-crafter.com/p/collatz/map?step=N139).

These arguments are independent of the proposed improvement in the even-input bound.

## Running the checks

From the repository root, use the pinned Lean toolchain and the Mathlib cache
as described in the [project README](../../README.md#lean). The new module is
a separate target so the default imports stay unchanged.

~~~sh
lake build Collatz Collatz.EscapeBlocks
lake env lean -DwarningAsError=true Collatz/EscapeBlocks.lean
lake env leanchecker Collatz.EscapeBlocks
~~~

The four axiom reports should list only `propext`, `Classical.choice` and
`Quot.sound`. The last command replays the compiled module in the Lean kernel.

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

The constant bounds use rational enclosures. Finite examples test the identities
and edge cases, leaving the limiting arguments to mathematical review.
