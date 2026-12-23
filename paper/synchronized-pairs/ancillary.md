# Computational checks for Synchronized pairs in the Collatz map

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
python3 -I -B dyadic.py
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

The conditional debit lines of `contacts.py` use separate input prices 0.0401798 and 0.0023598 to illustrate equation (26.4). The two strict lower bounds in Corollary 26.5 use only Theorem 25.9 and the signed displacement sums. Proposition 26.8 also uses no additional price input. The last two lines of the halving comparison in §26.9 condition on the same two prices. The integer examples in the paper use no conditional price.

For Corollary 26.11 and Theorem 26.12, `interval_bounds()` prints the two stages of each lower bound under the original component hypotheses. The finite check uses `unexposed_upper` with `image_power=r` and `depths=(u,v)`. It stops the image exclusion at the observed cutoff even though the proof excludes image multiples at every height. In Proposition 26.13, `odd_bound()` counts individual starts at a cubic maximum. It does not impose any selection. The horizon-97 search in `outlets.py` visits 21,296,630 nodes after pruning and `test_singleton_through_97` checks both tests on the resulting piece. Run `python3 -B saving.py --part singleton 1 1 1 1` for the unit allocation with zero loss.

The following examples print the individual lists.

```sh
python3 -I -B certify.py --sample 17 67 --height 3
python3 -B framework.py --sample 17 67
python3 -B framework.py --sample 72 199 --test 3/8
python3 -B framework.py --sample 38 4882 --test twelve
```

In the joint output, divide `m`, `support`, `debit` and `weighted` by `C` for the normalized quantities. The elementary lower bound is `grouped`. Using all earlier quotas gives `tree_grouped`. Compare with the actual `paired` weight and the upper bounds `original_upper` and `restricted_upper`. For the sample at time 72 these two lower bounds are 25/121 and 256/121. Each row lists the label, parent count, favorable count, passing images, marked weight, marked weight on the passing images and the elementary lower bound.

A sample uses the cutoff supplied. Only the stated exhaustive peak calculations verify maximality. The tests give no estimate at arbitrarily late times.
