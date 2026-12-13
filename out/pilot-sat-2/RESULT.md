# pilot-sat-2: affine matrix interpretations for a small Collatz-like toy

## Plain-language summary

I did not work on the Collatz conjecture itself.  I built a tiny two-symbol,
three-rule string-rewriting toy (not derived from Collatz) and searched for a
finite "size certificate" in dimensions 1, 2 and 3.  Such a certificate assigns
each symbol a square matrix and an offset; if one is found, it gives a
well-founded measure that strictly decreases at every rewrite of the toy, so
the toy cannot rewrite forever.  Z3 found valid 2D and 3D certificates
immediately at the smallest bounds: the first 2D one in 0.00353 s and the first
3D one in 0.01839 s.  It found no 1D certificate in the bounded grid (all 16 of
16 queries unsat), and an unbounded Z3 query for the 1D form was also unsat.
For 3D, 15 of 16 bounded queries found a certificate and one hit the 5000 ms
timeout.  The 2D and 3D certificates passed exact integer checks and 2000 random
context checks each, with zero failures.  Everything here is a statement about
this toy only; it says nothing about Collatz.

## Exact toy system and certificate class

The system, named `odd-run-carry-toy`, is exactly (also in `SRS.md` and in
`run_experiment.py` lines 17-21):

```
alphabet = {0, 1}
rules:
  111 -> 1101
  00  -> 0
  11  -> 1
```

The two short rules are local contractions; `111 -> 1101` inserts a `0` into a
run of three `1`s, loosely like an odd-step expansion with a carry.  It is my
own handmade weakening, not an encoding of Collatz.

For dimension `d`, each letter `a` is interpreted by an affine map on natural
vectors:

```
F_a(x) = M_a x + b_a,
```

where `M_a` is a `d x d` matrix of nonnegative integers, `b_a` is a
nonnegative integer vector, and `(M_a)[0][0] >= 1`.  A word `a1...ak` denotes
`F_a1 o ... o F_ak`, so the rightmost letter is applied first.  Vectors use the
well-founded order `x > y` iff `x[0] > y[0]` and `x[i] >= y[i]` for all `i >= 1`.
A rule `l -> r` is certified when the integer difference `F_l - F_r` has a
nonnegative coefficient matrix and a constant vector with first coordinate at
least 1 and all other coordinates nonnegative.  Then `F_l(x) > F_r(x)` for
every `x` in `N^d`, and this inequality is preserved in every left and right
context.  Fixing `x = 0` gives a well-founded measure that strictly decreases at
each rewrite.  `SRS.md` contains the soundness sketch.

Search method: `run_experiment.py` enumerates dimensions `{1,2,3}` and every
pair of entry bounds `(Bm,Bb)` in `{1,2,3,4} x {1,2,3,4}`.  It asks Z3 for matrix
entries in `[0,Bm]` and constants in `[0,Bb]`; the nonlinear integer query has
a 5000 ms timeout.  Each SAT result is replayed through an exact integer checker
with fixed sample points.  A separate unbounded integer query in
`verify_certificate.py` asks whether the 1D affine class can satisfy this fixed
system at all.

## Exact results and where they came from

Environment: Python 3.13.17, `z3-solver` 5.5.0.0.  The virtual environment and
dependency are reproduced with:

```
python3 -m venv experiments/pilot-sat-2/.venv
experiments/pilot-sat-2/.venv/bin/pip install -r experiments/pilot-sat-2/requirements.txt
```

Final search command:

```
timeout 40s experiments/pilot-sat-2/.venv/bin/python experiments/pilot-sat-2/run_experiment.py > experiments/pilot-sat-2/search_log.txt 2>&1
```

The search exited 0.  `search_time.txt` records `WALL_SECONDS 13.202026606`;
`search_summary.json` records `total_seconds: 13.100018804019783` and
`queries: 48` (16 bound pairs in each of three dimensions).

| dimension | SAT | UNSAT | UNKNOWN | sum of query times (s) | min query (s) | max query (s) |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 16 | 0 | 0.05371330108027905 | 0.0004633630160242319 | 0.01047685300000012 |
| 2 | 16 | 0 | 0 | 0.6795486399787478 | 0.003529381996486336 | 0.10342683899216354 |
| 3 | 15 | 0 | 1 | 11.616299982881173 | 0.01838597998721525 | 5.044793998997193 |

Source: `search_results.json` and `search_results.csv`.  The only non-SAT
non-UNSAT result is dimension 3 at `(matrix_bound, constant_bound) = (4,2)`,
status `unknown`, reason `timeout`, `seconds: 5.044793998997193` (the 5000 ms
solver timeout plus call overhead); see the matching line in `search_log.txt`.

First certificates and their search times:

| dimension | bounds | search time (s) |
|---|---|---:|
| 2 | `Bm=1, Bb=1` | 0.003529381996486336 |
| 3 | `Bm=1, Bb=1` | 0.01838597998721525 |

Source: `search_summary.json` (`first_certificates`) and
`certificate_d2.json` / `certificate_d3.json`.

### 2D certificate

Exact values from `certificate_d2.json`:

```
M_0 = [[1, 0], [0, 0]]      b_0 = [1, 0]
M_1 = [[1, 1], [0, 1]]      b_1 = [1, 1]
```

Exact per-rule coefficient/constant differences from the independent verifier:

```
111 -> 1101 :  M_l - M_r = [[0, 2], [0, 1]]     b_l - b_r = [1, 1]
00  -> 0    :  M_l - M_r = [[0, 0], [0, 0]]     b_l - b_r = [1, 0]
11  -> 1    :  M_l - M_r = [[0, 1], [0, 0]]     b_l - b_r = [2, 1]
```

All entries of each coefficient difference are nonnegative, the first constant
difference is at least 1, and the second is nonnegative, so the certificate
condition holds.

### 3D certificate

Exact values from `certificate_d3.json`:

```
M_0 = [[1, 0, 1], [0, 0, 0], [0, 0, 0]]     b_0 = [0, 0, 1]
M_1 = [[1, 1, 0], [1, 1, 1], [1, 1, 1]]     b_1 = [1, 1, 0]
```

Exact per-rule coefficient/constant differences from the independent verifier:

```
111 -> 1101 :  M_l - M_r = [[1, 1, 1], [2, 2, 2], [2, 2, 2]]  b_l - b_r = [1, 1, 1]
00  -> 0    :  M_l - M_r = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]  b_l - b_r = [1, 0, 0]
11  -> 1    :  M_l - M_r = [[1, 1, 1], [2, 2, 1], [2, 2, 1]]  b_l - b_r = [2, 2, 2]
```

Again all coefficient-difference entries are nonnegative and the constant
differences satisfy the required strict-first/non-strict-rest conditions.

### Independent certificate checks

Command:

```
timeout 30s experiments/pilot-sat-2/.venv/bin/python experiments/pilot-sat-2/verify_certificate.py > experiments/pilot-sat-2/certificate_check.log
```

`verify_certificate.py` does not import the search/check module; it recomputes
word compositions and differences itself.  The final run reported
`all_checks_ok: true`; for each of the 2D and 3D certificates it reported
`exact_rule_check_ok: true`, `random_rule_samples: 100`,
`random_context_trials: 2000`, `random_context_ok: true`, and empty
`context_failures` / `errors` lists.  The random context checks use contexts of
length up to 3 on each side and points with coordinates in `[0,49)`.

The same verifier's unbounded 1D query returned `status: "unsat"` in
`0.06210327200824395` s.  This is a Z3 result for this restricted 1D affine
class, not a formal unsat proof certificate and not a statement about Collatz.

Regression tests command and result:

```
experiments/pilot-sat-2/.venv/bin/python experiments/pilot-sat-2/test_matrix_search.py
ALL_TESTS_OK
```

They compare the symbolic product encoder against direct matrix products for
dimensions 1-3, word lengths 0-5, and 100 random matrices per case, and include
a valid-certificate / corrupted-certificate test.  The final output is saved in
`test_log.txt`.

## Dead ends

- **Restricted purely componentwise matrix inequalities.**  An early variant
  required each rule's word matrices to be nonincreasing entrywise with at least
  one strict entry.  For this system that forces some required strict
  difference to be invisible to the order; I abandoned it and switched to
  affine maps with the strict-first-coordinate vector order.  No certificate
  from that abandoned variant is claimed here.

- **Random sibling-system screen.**  A scratch screen of 253 random
  three-rule systems with two letters (`random_scan_scratch.log`) logged 147
  systems with no scalar (1D) interpretation and no found 2D/3D interpretation
  within its bounds, taking `55.2403055500472` s.  This did not lead to the
  final system; absence of a certificate in a bounded screen says nothing
  about termination or nontermination.

- **Sibling rule template scan.**  A scratch scan over variants
  `{111 -> w, 00 -> 0, 11 -> 1}` (`template_scan_scratch.log`, 27 valid JSON
  records) found no 1D certificate for `w` in `{0111, 1011, 1101, 1110, 1111}`
  and found a 2D certificate for `w` in `{1011, 1101}`.  For `w` in
  `{0111, 1110, 1111}` neither 1D nor 2D was found in that bounded scan.  This
  was only a guide for choosing the final toy; unsuccessful candidates were not
  analyzed further.

- **A composition-indexing bug in an early symbolic encoder.**  The first
  symbolic product encoder used the wrong index orientation for composed
  matrices.  The direct-product regression test exposed it; I fixed it and the
  randomized test now passes.  The final certificates were re-checked by the
  independent verifier, not merely by the fixed encoder.

- **1D is a dead end for this exact system in this class.**  All 16 bounded 1D
  queries were unsat, and the unbounded Z3 query was unsat.  I did not obtain a
  proof certificate for that unsat claim, and I did not attempt a hand proof in
  this pilot.

- **3D bound `(4,2)`.**  That one query timed out at 5000 ms and is reported as
  `unknown`, not as a negative result.  I did not retry it with a larger
  timeout.

## Caveats

- The rewriting system is a handmade toy and is **not** the Collatz map, the
  YAH system, or a formally derived weakening of either.  Termination of this
  toy has no bearing on the Collatz conjecture.
- The search is bounded (`Bm,Bb in {1,2,3,4}`) and uses only one restricted
  certificate shape: nonnegative affine maps with a strict-first-coordinate
  vector order.  UNSAT or `unknown` in this search does not rule out other
  matrix-interpretation variants, other orders, other bounds, or other
  termination methods.
- The 1D unbounded result is a Z3 solver answer for one integer query.  It is
  not a formal proof checked by a proof assistant; label it "Z3 reports unsat"
  rather than "proved".
- The exact checks are finite arithmetic checks of the stated certificate
  conditions.  The 100 sample points and 2000 random contexts are additional
  tests, not a substitute for the exact condition check.
- I did not run the exact YAH rule set from the literature: its rule table was
  not in this checkout and I did not fetch it.  No external source or number is
  claimed here.
- I did not run any search outside the reported bounds, any hand proof of the
  1D obstruction, or any proof-assistant formalization.

## Main files

- `run_experiment.py` -- bounded Z3 search and result writing.
- `matrix_search.py` -- affine interpretation construction/checking.
- `verify_certificate.py` -- independent exact checker and 1D Z3 query.
- `test_matrix_search.py` -- regression tests (`ALL_TESTS_OK`).
- `search_results.csv`, `search_results.json`, `search_summary.json` -- table
  and exact search records.
- `search_log.txt`, `search_time.txt`, `certificate_check.log`, `test_log.txt`
  -- logs.
- `certificate_d2.json`, `certificate_d3.json` -- found certificates.
- `SRS.md` -- exact system, interpretation class, soundness sketch.
