# Exact toy system, interpretation class, and soundness sketch

## String rewriting system `odd-run-carry-toy`

Alphabet: `0`, `1`.  Rules:

```
111 -> 1101
00  -> 0
11  -> 1
```

This is a handmade, deliberately tiny "weakened Collatz-like" toy: `00 -> 0`
and `11 -> 1` are local contractions, while `111 -> 1101` inserts a `0` into a
run of three `1`s, loosely analogous to an odd-step expansion with a carry.
It is not a derived fragment of the Collatz map, and nothing here is a
statement about the Collatz conjecture.

## Affine natural-number matrix interpretations

For dimension `d`, each letter `a` gets a nonnegative integer matrix
`M_a` and a nonnegative integer vector `b_a`.  Its interpretation is

```
F_a(x) = M_a x + b_a.
```

The interpretation of a word `a1...ak` is the composition
`F_a1 o ... o F_ak` (rightmost letter applied first).  We require
`(M_a)[0][0] >= 1` for every letter, so each `F_a` is strictly monotone for the
order below.

Vectors are ordered by

```
x > y  iff  x[0] > y[0] and x[i] >= y[i] for i >= 1.
```

This order is well-founded: a descending chain strictly decreases its
nonnegative first coordinate.  A rule `l -> r` is certified when the affine
difference `F_l - F_r` has nonnegative coefficient matrix and a constant vector
whose first coordinate is at least 1 and whose remaining coordinates are
nonnegative.  Then `F_l(x) > F_r(x)` for every `x` in `N^d`.

For soundness, note that applying a letter map with nonnegative entries and
`(M_a)[0][0] >= 1` preserves the strict first coordinate and non-strict
remaining coordinates.  Hence the inequality at a redex remains true in every
left and right context.  Fixing `x = 0`, the values `I(w) = F_w(0)` give a
well-founded measure that strictly decreases at each rewrite, so the system is
terminating.

## Bounded search

`run_experiment.py` searches, for `d` in `{1,2,3}` and every pair of bounds
`Bm, Bb` in `{1,2,3,4}^2`, for integer matrix entries in `[0,Bm]` and constant
entries in `[0,Bb]` satisfying the rule conditions.  Z3 solves the resulting
nonlinear integer queries with a 5000 ms timeout per query; every returned
certificate is exact-integer checked and sampled.  A separate unbounded Z3
query checks whether the 1D class for this fixed system can work at all.
