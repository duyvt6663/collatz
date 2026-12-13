# pilot-2adic-1: computer check of Terras parity vectors through k = 20

## Plain-language summary

The shortcut Collatz rule sends an even number to half itself and an odd number to \((3n+1)/2\). A Terras parity vector records the even/odd pattern of the first \(k\) values in that orbit. I wrote and ran two independent Python checks for every length \(k\) from 1 through 20. The first check walked through every residue class modulo \(2^k\) (up to 1,048,576 classes at \(k=20\)), recorded each class's first \(k\) parity bits, and confirmed that all \(2^k\) possible 0/1 patterns appeared **exactly once**. For every class it also compared five different integers in that class and found no change in the pattern. The second check started at each 0/1 pattern, reconstructed the unique residue that should produce it, and verified the reconstruction against the shortcut map; it reproduced all 2,097,150 pattern/residue pairs over all \(k\) with no missing residue, no duplicate residue, and no mismatch. A supplementary randomized check compared full 64-bit and 256-bit starting values with their residues modulo \(2^k\) in 400,000 cases and found no mismatch. There were no exceptions: every run exited 0 and every recorded pass flag was true. These are finite computer checks of the stated parity-vector properties, not a result about the Collatz conjecture itself.

## Definition and methods

`research/logic/concepts.md` K02 defines the shortcut (Terras) map as
\(T_1(n)=n/2\) for even \(n\) and \(T_1(n)=(3n+1)/2\) for odd \(n\).
`research/logic/concepts.md` K08 defines the parity vector as the parities of
\(n,T_1(n),\ldots\). I pack bit \(i\) as the parity of \(T_1^i(n)\), so bit 0 is the first parity.

Two independent checks were run:

1. **Forward exhaustive check** (`verify_parity_vectors.py`): for each
   \(k=1,\ldots,20\), enumerate all residues \(r=0,\ldots,2^k-1\); compute the
   first \(k\) parities by iterating \(T_1\) from \(r\); count all \(2^k\)
   patterns. Separately, for every residue \(r\), compare its pattern with the
   patterns from \(r+t\,2^k\) for \(t=1,2,3,4\), i.e. five representatives of
   each residue class.
2. **Independent inverse reconstruction** (`verify_by_decoding.py`): for each
   \(k\), take every 0/1 pattern and reconstruct the residue modulo \(2^k\)
   using the affine form \(T_1^i(n)=(a_i n+b_i)/2^i\) and the forced parity
   bit at each branch. This path computes no forward parity counts. It then
   checks that decoding all patterns gives every residue exactly once and
   that re-iterating the map from the decoded residue returns the same pattern.

A third script, `random_large_check.py`, is sampling only, not exhaustive.

## Exact numbers

### 1. Forward exhaustive check

Command (run from `/home/lush/work`):

```bash
python3 experiments/pilot-2adic-1/verify_parity_vectors.py 20 4 \
  > experiments/pilot-2adic-1/parity_vectors.csv \
  2> experiments/pilot-2adic-1/run.log
```

Result: exit status 0; `run.log` ends with `ALL_PASS=True`, `rows=20`, and
`total_seconds=21.552443` (Python 3.13.17, Linux x86_64). The complete per-\(k\)
table is in `parity_vectors.csv`; it is reproduced here:

| k | residues = vectors | observed | missing | not exactly once | count range | dep. checks | dep. mismatches | uniqueness s | dependence s |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 2 | 0 | 0 | 1..1 | 8 | 0 | 0.000023 | 0.000011 |
| 2 | 4 | 4 | 0 | 0 | 1..1 | 16 | 0 | 0.000005 | 0.000016 |
| 3 | 8 | 8 | 0 | 0 | 1..1 | 32 | 0 | 0.000008 | 0.000032 |
| 4 | 16 | 16 | 0 | 0 | 1..1 | 64 | 0 | 0.000009 | 0.000031 |
| 5 | 32 | 32 | 0 | 0 | 1..1 | 128 | 0 | 0.000014 | 0.000070 |
| 6 | 64 | 64 | 0 | 0 | 1..1 | 256 | 0 | 0.000031 | 0.000170 |
| 7 | 128 | 128 | 0 | 0 | 1..1 | 512 | 0 | 0.000069 | 0.000402 |
| 8 | 256 | 256 | 0 | 0 | 1..1 | 1,024 | 0 | 0.000156 | 0.000907 |
| 9 | 512 | 512 | 0 | 0 | 1..1 | 2,048 | 0 | 0.000367 | 0.002076 |
| 10 | 1,024 | 1,024 | 0 | 0 | 1..1 | 4,096 | 0 | 0.000849 | 0.004654 |
| 11 | 2,048 | 2,048 | 0 | 0 | 1..1 | 8,192 | 0 | 0.001919 | 0.010122 |
| 12 | 4,096 | 4,096 | 0 | 0 | 1..1 | 16,384 | 0 | 0.004242 | 0.022124 |
| 13 | 8,192 | 8,192 | 0 | 0 | 1..1 | 32,768 | 0 | 0.009363 | 0.047853 |
| 14 | 16,384 | 16,384 | 0 | 0 | 1..1 | 65,536 | 0 | 0.020288 | 0.103664 |
| 15 | 32,768 | 32,768 | 0 | 0 | 1..1 | 131,072 | 0 | 0.047963 | 0.225231 |
| 16 | 65,536 | 65,536 | 0 | 0 | 1..1 | 262,144 | 0 | 0.095423 | 0.476816 |
| 17 | 131,072 | 131,072 | 0 | 0 | 1..1 | 524,288 | 0 | 0.206185 | 1.000612 |
| 18 | 262,144 | 262,144 | 0 | 0 | 1..1 | 1,048,576 | 0 | 0.442356 | 2.093044 |
| 19 | 524,288 | 524,288 | 0 | 0 | 1..1 | 2,097,152 | 0 | 0.940006 | 4.452879 |
| 20 | 1,048,576 | 1,048,576 | 0 | 0 | 1..1 | 4,194,304 | 0 | 1.968205 | 9.239526 |

Aggregates computed directly from `parity_vectors.csv`:

- Residues/vectors checked over all \(k=1,\ldots,20\): **2,097,150**
  (`summary.json`, `exhaustive_forward.total_residues_checked`).
- Patterns observed exactly once: **2,097,150**
  (`exhaustive_forward.total_vectors_observed`).
- Missing patterns: **0**; patterns not occurring exactly once: **0**
  (`exhaustive_forward.total_vectors_missing`,
  `exhaustive_forward.total_vectors_not_exactly_once`).
- Every per-\(k\) count range is **1..1** (`parity_vectors.csv`,
  `min_vector_count`, `max_vector_count`).
- Dependence comparisons \(r\) versus \(r+t\,2^k\), \(t=1,2,3,4\):
  **8,388,600** checks, **8,388,600** matches, **0** mismatches
  (`summary.json`, `exhaustive_forward.total_dependence_*`).
- At \(k=20\): **1,048,576** residues, **1,048,576** patterns observed,
  **0** missing, **0** not exactly once, **4,194,304** dependence checks,
  **0** dependence mismatches, 1.968205 s for the uniqueness pass and
  9.239526 s for the dependence pass (`parity_vectors.csv`, row k=20).
- Exceptions: **none**; all 20 rows had `PASS=True` in `run.log`.

### 2. Independent inverse reconstruction

Command (run from `/home/lush/work`):

```bash
python3 experiments/pilot-2adic-1/verify_by_decoding.py 20 \
  > experiments/pilot-2adic-1/decoding_results.csv \
  2> experiments/pilot-2adic-1/decoding_run.log
```

Result: exit status 0; `decoding_run.log` ends with `ALL_PASS=True`,
`rows=20`, and `total_seconds=12.224346`.

- Patterns decoded over all \(k\): **2,097,150** (`decoding_results.csv`).
- Missing residues: **0**; duplicate residues: **0**; forward-vector
  mismatches after decoding: **0** (`summary.json`,
  `independent_decoder.total_missing_residues`,
  `total_duplicate_residues`, `total_forward_mismatches`).
- At \(k=20\): **1,048,576** patterns decoded, **1,048,576** distinct
  residues, **0** missing, **0** duplicates, **0** forward mismatches,
  6.483482 s (`decoding_results.csv`, row k=20).
- Exceptions: **none**; every row in `decoding_results.csv` has zero
  missing residues, zero duplicates, and zero forward mismatches.

### 3. Randomized large-start stress check (sampling, not exhaustive)

Command (run from `/home/lush/work`):

```bash
python3 experiments/pilot-2adic-1/random_large_check.py 20 10000 \
  > experiments/pilot-2adic-1/random_large_results.csv \
  2> experiments/pilot-2adic-1/random_large_run.log
```

Result: exit status 0; `random_large_run.log` ends with
`ALL_PASS=True`, `total_checks=400000`, `total_mismatches=0`, and
`total_seconds=0.989143`.

- Seed **20261213**; for each \(k=1,\ldots,20\), **10,000** random 64-bit
  and **10,000** random 256-bit starts were compared with their residues
  modulo \(2^k\), for **20,000** checks per \(k\) and **400,000** checks
  total (`random_large_results.csv`; `summary.json`,
  `random_large_sampling`).
- Mismatches: **0** total; the \(k=20\) row has 20,000 checks, 0 mismatches,
  0.092137 s (`random_large_results.csv`).
- This is a randomized spot check, **not** an exhaustive statement about all
  large integers.

### Files

All artifacts are in `experiments/pilot-2adic-1/`: the three scripts, the
CSVs and logs listed above, `summary.json` (aggregates), and `SHA256SUMS`.
`SHA256SUMS` was produced with:

```bash
sha256sum experiments/pilot-2adic-1/*.py experiments/pilot-2adic-1/*.csv \
  experiments/pilot-2adic-1/*.log experiments/pilot-2adic-1/summary.json \
  > experiments/pilot-2adic-1/SHA256SUMS
```

## Dead ends

- **No C compiler in the sandbox.** `command -v gcc`, `clang`, `g++`, and
  `cc` all produced nothing, so the planned C implementation was not
  possible. I used Python instead; the exhaustive runs were still fast enough
  (21.55 s for the main check and 12.22 s for the independent decoder).
- **First attempt to collect external wall time failed.** `/usr/bin/time -v`
  is not installed: the wrapper exited 127 before doing any work and left an
  empty `parity_vectors.csv` and `run.log`. I reran the command without the
  wrapper and used the verifier's own `time.perf_counter()` measurements; the
  failed attempt did not produce any reported numbers.
- **First smoke-test script mixed diagnostics into stdout.** The initial
  version printed human-readable progress lines and the CSV to the same
  stream, so its redirected CSV was not clean. I changed all diagnostics to
  stderr, reran a \(k\le6\) smoke test, and only then ran the final full
  command. The final `parity_vectors.csv` contains only the CSV header and 20
  rows.
- **A one-pair dependence test would have been weaker.** Comparing only
  \(r\) with \(r+2^k\) checks two representatives per residue class. I kept
  that check but extended it to five representatives
  (\(r+0\cdot2^k,\ldots,r+4\cdot2^k\)), and added the separate inverse
  decoder and the randomized large-start check. Even so, this is finite
  testing, not a formal universal quantification over all integers.

## Caveats

- **Finite range only.** The exhaustive checks cover \(k\le20\), exactly as
  requested. They do not establish the property for \(k>20\) and say nothing
  about the Collatz conjecture.
- **Residue 0 is included.** The residue system is
  \(0,\ldots,2^k-1\); residue class 0 represents positive multiples of
  \(2^k\) as well as 0. The dependence pairs for \(r=0\) use the positive
  representatives \(2^k,\ldots,5\cdot2^k\).
- **"Depends only on \(n\bmod 2^k\)" was tested finitely.** Every residue class
  was tested for \(k\le20\) using five representatives, plus 400,000 random
  64- and 256-bit starts. This is strong computational evidence and checks all
  residue classes, but it is not a formal proof for every integer in every
  class.
- **Independent implementations share the same map definition.** The inverse
  decoder does not use the forward counting routine, but both scripts encode
  the same project definition of \(T_1\). Neither result was checked against
  an external oracle or a proof assistant.
- **Run times are from this sandbox only.** They are Python 3.13.17 timings
  on the reported Linux x86_64 machine and will vary elsewhere. External
  `/usr/bin/time` was unavailable, so the totals are the programs'
  `perf_counter()` wall-clock measurements.
