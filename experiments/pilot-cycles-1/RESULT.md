# Pilot cycles 1 — re-building the C08 cycle-period arithmetic

**In plain words.** I independently re-built the arithmetic that turns two published
inputs into the statement that a nontrivial loop of the shortcut Collatz map must have
at least `217976794617` steps. The inputs are (i) all numbers below `2^71` have already
been checked to reach 1, and (ii) Hercher 2023, Corollary 29, is taken here to say that
such a loop has at least `137500000000` odd elements. The claimed period is exactly the
numerator of the rational approximation `217976794617/137528045312` to
`log2(3) = 1.584962500721156...`. Using exact integer fractions, I checked that every
possible smaller period with at least `137500000000` odd elements lies at least
`4.2048781528732507...e-19` away from `log2(3)`, while the cycle product inequality at
`2^71` allows a gap of at most `1.4117215787571672...e-22`. The arithmetic therefore
reproduces `217976794617` **conditionally on those two literature inputs**. I did not
read Hercher's paper or Eliahou's paper; this is a conditional arithmetic audit only.

## 1. Inputs and the short derivation being checked

I use the shortcut map

`T1(n) = n/2` if `n` is even, and `T1(n) = (3n+1)/2` if `n` is odd.

For a cycle of period `p` with `k` odd elements and minimum element `m`, multiply the
ratio `x_{i+1}/x_i` around the cycle. Each even step contributes `1/2`, each odd step
contributes `(3x+1)/(2x) = (3/2)(1+1/(3x))`. Hence

`2^p / 3^k = product over odd x in the cycle of (1 + 1/(3x))`
`         <= (1 + 1/(3m))^k`.

Because `log(1+z) < z` for `z > 0`,

`p/k - log2(3) < 1/(3m) <= 1/(3*2^71) = 1.4117215787571672...e-22`.

The two inputs used are:

1. verification: `m >= 2^71` for a nontrivial cycle, from claim C06 and the task
   statement (`research/logic/claims.md`, `research/logic/problem.md`);
2. Hercher 2023 Corollary 29: `k >= Q = 137500000000` odd elements, as
   reported in `research/logic/related_work.md:296` and supplied by the task.

**These inputs were not independently verified in this pilot.** The arithmetic below
is conditional on them.

## 2. Continued fraction and convergents of `log2(3)`

At 250 decimal digits (`decimal.Decimal`, then integer recurrence for the convergents),
the first 32 continued-fraction terms are:

```
[1, 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55, 1, 4, 3, 1, 1, 15, 1, 9, 2, 5, 7, 1, 1, 4, 8, 1, 11]
```

The relevant convergents are:

| index (a0 at index 0) | fraction | decimal error from `log2(3)` | where produced |
|---|---|---|---|
| 21 | `10439860591/6586818670` | `+2.2172437758088024558...e-21` | `cycles_out.txt`, `cycles_results.json` |
| 22 | `103768467013/65470613321` | `-1.0163413093082374599...e-22` | `cycles_out.txt`, `cycles_results.json` |
| 23 | `217976794617/137528045312` | `+9.4270584790307865798...e-24` | `cycles_out.txt`, `cycles_results.json` |

The exact convergent determinant is

`217976794617 * 65470613321 - 103768467013 * 137528045312 = 1`.

The first 26 continued-fraction terms were unchanged at decimal precisions 120, 250,
500, and 1000; the reconstructed index-23 convergent was
`217976794617/137528045312` in that check. See
`experiments/pilot-cycles-1/precision_check_out.txt`.

## 3. Farey neighbours at Hercher's denominator bound

For `Q = 137500000000`, the Farey neighbours of `log2(3)` are:

| quantity | exact value | decimal error from `log2(3)` |
|---|---|---|
| lower neighbour `L = a/b` | `103768467013/65470613321` | `-1.0163413093082374599...e-22` |
| upper neighbour `U = c/d` | `114208327604/72057431991` | `+1.1033606933208349301...e-22` |

Exact checks from `cycles.py`:

- `c*b - a*d = 114208327604*65470613321 - 103768467013*72057431991 = 1`;
- `b + d = 65470613321 + 72057431991 = 137528045312`;
- `a + c = 103768467013 + 114208327604 = 217976794617`.

Thus the mediant of the two Farey neighbours is exactly the claimed convergent
`217976794617/137528045312`. Because `L` and `U` have determinant 1, no rational
number strictly between them has denominator smaller than `b+d = 137528045312`.
The script also checks that the same neighbour pair is obtained when the Farey
limit is `N = 137528045311`.

For completeness: if `a/b < r/s < c/d`, then `rb-as >= 1` and `cs-rd >= 1`; adding the distances gives `1/(bd) >= 1/(sb)+1/(sd)`, so `s >= b+d`.

## 4. Exact determinant certificate below the target period

Let `P = 217976794617` and `N = 137528045311 = 137528045312 - 1`.
If a cycle had period `p < P`, then `p/k > log2(3)` and

`k = 137528045311` is already an upper bound: `floor((P-1)/log2(3)) = 137528045311`.

Together with Hercher's lower bound, any counterexample with `p < P` would have
`k` in the interval `[137500000000, 137528045311]`. Since `L` and `U` are adjacent
at order `N`, such a fraction `p/k` would have to lie above `U`.

Write `D = p*b - a*k >= 1`, where `L = a/b`. The interval `[Q,N]` has length
`137528045311 - 137500000000 = 28045311`, which is smaller than
`b = 65470613321`; therefore, for each fixed `D`, the equation
`p*b - a*k = D` has at most one solution `k` in `[Q,N]`. The scan below checks the
largest solution not exceeding `N`, which exhausts each residue class. It gave:

| quantity | exact value | source |
|---|---|---|
| first determinant for which `k` is in range and `p < P` | `D0 = 3788` | `cycles_results.json`, field `determinant_certificate.D0`; independently reproduced in `modular_scan_check_out.txt` |
| first candidate fraction | `217942920781/137506673301` | same |
| candidate check | `217942920781*65470613321 - 103768467013*137506673301 = 3788` | `cycles.py` assertion; also `modular_scan_check.py` |
| candidate `k` inside `[Q,N]` | `137506673301`; `k-Q = 6673301`; `N-k = 21372010` | `cycles_results.json`; `modular_scan_check_out.txt` |
| smaller determinants checked | `3787` determinants (`D=1,...,3787`), none with `k` in range and `p<P` | field `checked_determinants_before_feasible`; independent modular scan found `0` with any `k` in `[Q,N]` |
| candidate above `L` | `3788/9002646236746845642621 = 4.2076517285975396...e-19` | field `candidate_above_L` |
| candidate above `U` | `463/1100930862188384774699 = 4.2055320265949105...e-19` | field `candidate_above_U` |
| candidate above `log2(3)` | `4.2066353872882313...e-19` | field `candidate_above_alpha_decimal` |

For every `D >= D0` and `k <= N`, the distance above `U` satisfies

`p/k - U = D/(k*b) - 1/(b*d) >= D0/(N*b) - 1/(b*d)`.

The script evaluates that uniform lower bound exactly as

`272816024336597/648808394483864129754010476301521`
`= 4.2048781528732507...e-19`.

The cycle product inequality, using `m >= 2^71`, gives the upper bound

`1/(3*2^71) = 1/7083549724304467820544 = 1.4117215787571672...e-22`.

The exact comparison performed by `cycles.py` is

`272816024336597/648808394483864129754010476301521 > 1/7083549724304467820544`.

Cross-multiplying, this is

`1932505873975342662788470552047648768 > 648808394483864129754010476301521`.

Therefore every possible `p < P` with `k >= Q` is farther from `log2(3)` than the
cycle-product inequality allows. The arithmetic reproduces the C08 period bound
conditionally on the two stated inputs. Equivalently, any surviving fraction with
`p < P` would need `k > N`; together with the upper bound this leaves the claimed
convergent numerator as the first possible period.

## 5. The naive rounding route does not give the claimed number

A tempting shortcut is to take only Hercher's rounded denominator bound and round
`log2(3)*Q` up:

`ceil(log2(3) * 137500000000) = 217932343850`.

That is

`217976794617 - 217932343850 = 44450767`

short of the claimed target. So the determinant/Farey argument (or a stronger
denominator input) is genuinely needed. If one used the exact convergent denominator
instead, then `ceil(log2(3)*137528045312) = 217976794617`; this is a consistency check,
not a consequence of Hercher's rounded bound alone. These values are in
`cycles_results.json` fields `naive_ceil_alpha_times_Hercher_bound`,
`naive_shortfall_vs_target`, and `ceil_alpha_times_convergent_denominator`.

## 6. Reproduction

Main run (writes both the human-readable log and the JSON):

```
cd /home/lush/work
python3 experiments/pilot-cycles-1/cycles.py | tee experiments/pilot-cycles-1/cycles_out.txt
```

The script uses Python 3.13's standard-library `decimal.Decimal` at 250 digits and
exact `fractions.Fraction`/Python integers for every certificate comparison. It
asserts the determinant identities and the final inequality before printing.

Precision stability check:

```
python3 experiments/pilot-cycles-1/precision_check.py | tee experiments/pilot-cycles-1/precision_check_out.txt
```

The actual output with the four precision values and reconstructed convergents is
`experiments/pilot-cycles-1/precision_check_out.txt`.

Independent modular cross-check (does not import `cycles.py`):

```
python3 experiments/pilot-cycles-1/modular_scan_check.py | tee experiments/pilot-cycles-1/modular_scan_check_out.txt
```

It reproduced `D0 = 3788`, the candidate `217942920781/137506673301`, and found
no `D < D0` with any `k` in `[Q,N]`.

## Dead ends

- **Primary sources could not be read.** `curl` and `wget` were not installed;
  Python `urllib` requests to arXiv, GitHub raw content, Wikipedia, and
  research-crafter.com returned HTTP 403 through the proxy; `pdftotext` was also not
  installed. I therefore did not read Hercher's Corollary 29, Eliahou's paper, or
  Bařina's paper, and did not verify their hypotheses or wording. The two inputs are
  treated as supplied data from the repository/task.
- **Naive rounding was insufficient.** `ceil(log2(3)*137500000000) = 217932343850`,
  which is `44450767` below the claim. A denominator-only nearest-integer argument
  cannot produce C08; the Farey/determinant exclusion of all smaller periods is needed.
- **A first labelling error in my own script.** I initially recorded
  `D0/(q_c*b)` as if it were the candidate's distance above the upper Farey neighbour
  `U`. It is actually the distance above the lower neighbour `L`. After correcting
  this I derived the uniform exact lower bound above and re-ran the certificate; the
  final numbers and labels in `cycles.py` are the corrected ones.
- **A brute-force search over small cycle patterns timed out** after 30 seconds in an
  early exploratory command and was abandoned. It was replaced by the exact
  continued-fraction/determinant scan; no brute-force cycle enumeration is used in the
  reported result.
- **An early precision-check printout had an off-by-one convergent index** because the
  loop numbering started at 1 instead of 0. It was rerun with `a0` at index 0; the
  corrected output is what appears in `precision_check_out.txt`.

## Caveats

- **The result is conditional.** It uses `m >= 2^71` and Hercher 2023 Corollary 29
  (`k >= 137500000000`). Neither literature input was read or independently checked.
  The repository's RW37 summary also connects Hercher's stated odd-element bound to a
  verification range `3*2^69 = 1536*2^60`, while C08's condition speaks of `2^71`.
  I did not resolve that provenance discrepancy; I used `Q = 137500000000` exactly as
  the task stated.
- **The continued-fraction signs are high-precision decimal evidence, not a formal
  interval-arithmetic proof.** The first 26 terms were stable at 120, 250, 500, and
  1000 decimal digits, and the determinant/Farey arithmetic itself is exact. A fully
  formal audit would need certified rational enclosures for `log2(3)` and a proof of
  the continued-fraction prefix.
- **This is not a line-by-line reproduction of Eliahou or Bařina.** It is an
  independent arithmetic route using the cycle product inequality, continued-fraction
  convergents, Farey neighbours, and Hercher's stated odd-element bound. I did not
  derive Hercher's bound, and I did not check the `google-deepmind/formal-conjectures`
  or Wikipedia statements because they could not be fetched.
- **No formal proof assistant was run.** No Lean file was changed or recompiled in
  this pilot, and no claim is made that the repository's `sorry` placeholders are
  discharged.
- **The claim's wording is taken as the shortcut-map cycle period.** A cycle of `T1`
  with `p` steps has `k` odd elements here by definition. I did not separately prove a
  bijection to a cycle of the original unshortened Collatz map, though the shortcut map
  is the one named in C08.
- **No plots or tables outside this directory were produced.** The scripts, logs, JSON
  certificate, precision check, and this report are all under
  `experiments/pilot-cycles-1/`.

## Bottom line

Re-built the C08 arithmetic; it reproduces
`217976794617` from the stated `2^71` verification bound and the stated Hercher
odd-element bound, with the exact certificate above. The derivation depends on two
unread literature inputs and settles nothing beyond this conditional arithmetic.
