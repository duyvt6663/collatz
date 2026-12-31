# Computational checks for Synchronized pairs in the Collatz map

Duy Khanh Le, Tu Phan Manh Nguyen, Khanh Linh Nguyen and Hai Nam Duong.

Use Python 3.9 or later in this directory. The scripts require only the standard library. Run without optimization, since some checks use Python assertions.

```sh
python3 -B verify.py
python3 -B mergers.py
python3 -B visits.py --check
python3 -I -B certify.py
python3 -B framework.py
python3 -I -B crossings.py
python3 -I -B contacts.py
python3 -I -B outlets.py
python3 -I -B scale.py
python3 -I -B lifts.py
python3 -I -B dyadic.py
python3 -I -B check_windows.py
python3 -B -m unittest discover -q
```

## Finding a calculation

| Sections | Files and commands |
|---|---|
| 2–13 | `pairs.py` and `verify.py` compute the weights, first meetings, examples and finite optimization bounds. The entropy checks use floating point with numerical tolerance. |
| 14–16 | `mergers.py` and `visits.py` reconstruct complete groups and check simultaneous demands. `python3 -B saving.py --example` illustrates the coverage calculation in `transfer.py`. |
| 17–18 | `trits.py` and `test_trits.py` check deletions, inverse paths and signed comparisons. |
| 19–22 | `gaps.py` implements the twelve-word test. `certify.py` checks the cutoff and singleton estimates, including both thresholds and finite arrivals. |
| 23 | `framework.py` computes the joint comparison, the contribution of distinct ordered pairs and the missing label squares. `test_framework.py` checks the calculations against direct enumeration. |
| 24 | `dyadic.py` checks the integer inequalities, path bounds and repeated comparisons. `test_dyadic.py` checks parity counts and the first-entry convention. |
| 25 | `crossings.py` checks the crossing constants, exponents, delay threshold, five supplying-label bounds and two selected-quota bounds. `test_crossings.py` checks collisions, first-entry clocks, finite peaks and retained parity words. |
| 26 | `contacts.py` checks the upper bounds, signed comparisons and interval counts. `test_contacts.py` checks the finite optimizations against first entry, subset and tree enumeration, including competitors in other pieces. `outlets.py` checks the recurrence, contraction and three 72-bit examples with integers or rational numbers. |

The tests for Section 27 and Appendix A are in `check_windows.py`. The functions `lag_shares` and `persistence_shares` use the values of the two trajectories at time b and the number of steps H minus b. The first takes an odd lag as its last argument. The second takes the first lag of each disjoint block. The fractions refer to the correction on the first trajectory. A visit to the same value at another time is counted separately.

The function `required_intervals(10**10, 10**18, 1, 30, 1)` returns (17, 235). This is the numerical example in Section 27. It assumes the cubic population bound and the stopping rule in that section. Its inputs alone cannot establish that such a pair exists.

`test_illustrations.py` checks the examples in all 15 diagrams and independently tests the numerical boundary in Section 27. The illustrations are drawn by TikZ in the manuscript. No external plot files are needed.

The conditional debit lines of `contacts.py` use separate input prices 0.0401798 and 0.0023598 to illustrate equation (26.4). The two strict lower bounds in Corollary 26.5 use only Theorem 25.9 and the signed displacement sums. Proposition 26.8 also uses no additional price input. The last two lines of the halving comparison in §26.9 condition on the same two prices. The integer examples in the paper use no conditional price.

For Corollary 26.11 and Theorem 26.12, `interval_bounds()` prints the two stages of each lower bound under the original component hypotheses. The finite check uses `unexposed_upper` with `image_power=r` and `depths=(u,v)`. It stops the image exclusion at the observed cutoff even though the proof excludes image multiples at every height. In Proposition 26.13, `odd_bound()` counts individual starts at a cubic maximum. It does not impose any selection. The horizon-97 search in `outlets.py` visits 21,296,630 nodes after pruning and `test_singleton_through_97` checks both tests on the resulting piece. Run `python3 -B saving.py --part singleton 1 1 1 1` for the unit allocation with zero loss.

For Propositions 26.13–26.14 and Theorems 26.16–26.17, distinguish individual starts from scoring classes. In `scale.py` the interval counts are divided by the number of integers in the interval. The 104-step count is 162202708832699892071740723488. The peak implication uses a component minimum at most $2^{72}$ and a mean at most 2.05. Neither finite calculation uses a translated-interval hypothesis.

Run `python3 -I -B lifts.py` for the three different original inputs reaching equality. The ages 21, 34 and 38 measure time to the specified smaller start, two steps before the displayed meeting. The tests in `test_scale.py` subtract words at the first failure, check the cycle entry cost and enumerate complete inverse lists for 32 choices of run lengths at the smaller-start threshold.

The following examples print the individual lists.

```sh
python3 -I -B certify.py --sample 17 67 --height 3
python3 -B framework.py --sample 17 67
python3 -B framework.py --sample 72 199 --test 3/8
python3 -B framework.py --sample 38 4882 --test twelve
```

In the joint output, divide `m`, `support`, `debit` and `weighted` by `C` for the normalized quantities. The elementary lower bound is `grouped`. Using all earlier quotas gives `tree_grouped`. Compare with the actual `paired` weight and the upper bounds `original_upper` and `restricted_upper`. For the sample at time 72 these two lower bounds are 25/121 and 256/121. Each row lists the label, parent count, favorable count, passing images, marked weight, marked weight on the passing images and the elementary lower bound.

A sample uses the cutoff supplied. Only the stated exhaustive peak calculations verify maximality. The tests give no estimate at arbitrarily late times.
