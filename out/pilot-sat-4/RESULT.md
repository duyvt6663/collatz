# pilot-sat-4: stopping-time certificates for residue classes mod \(2^k\), \(k \le 16\)

## Plain-language summary

I wrote a program that takes a residue class of integers, for example all numbers of
the form \(n \equiv 287 \pmod{65536}\), and follows the Collatz rules symbolically
instead of on one number at a time. It keeps an exact formula for the value after
each step. If at some step \(j\) the formula shows the value is below the starting
number for every \(n \ge 2\) in the class, I record a finite stopping-time
certificate for that class. At \(k=16\), about 94% of the \(65{,}536\) residue
classes get such a certificate without any further splitting; the other 4,096
classes need more parity bits. I stored all certificates as JSON and checked them
against direct Collatz runs on the smallest class representatives, on 609,085
random representatives (16- to 256-bit), and on every \(n<2^{20}\) whose class is
certified. I found zero mismatches. This is a finite check of residue-class
certificates, not a result about the Collatz conjecture.

## What was generated and what the certificate means

The map is the standard Collatz map \(T(n)=n/2\) for even \(n\) and
\(T(n)=3n+1\) for odd \(n\); all step counts are ordinary \(T\)-steps, not
shortcut-map steps. The class is \(n \equiv r \pmod{2^k}\). I excluded \(n=1\)
from every claim: its orbit \(1\to4\to2\to1\) never drops below 1. For each class,
the smallest allowed positive member is called `n_min`: it is \(2^k\) when
\(r=0\), \(2^k+1\) when \(r=1\), and \(r\) otherwise.

While iterating symbolically, suppose after \(t\) steps

\[
T^t(n)=\frac{a_t n+b_t}{d_t},\qquad d_t=2^{e_t},
\]

where \(e_t\) is the number of even steps so far. The parity at each step is fixed
by the residue class modulo \(2^k\): two members of the class differ by \(2^kq\),
and at a parity decision made within the first \(k\) steps
\(a_t 2^kq/d_t\) is an even integer. The program checks this condition at every
step and records the parity string.

A certificate is emitted at the first \(j\le k\) for which

\[
\frac{a_j n+b_j}{d_j}<n
\]

holds for every \(n\ge2\) in the class. If \(a_j<d_j\), the difference
\((a_j-d_j)n+b_j\) is increasing in \(n\), so checking `n_min` proves the
inequality for the whole infinite class. If \(a_j=d_j\), the left side minus
\(n\) is constant, so the same `n_min` check is again enough. A class that has no
such prefix is counted as **needing further splitting**: its first \(k\) parity
bits do not yield a certificate, so one would need a larger modulus / more parity
bits.

The JSON file stores each certificate as `r`, `j`, `a`, `b`, `d`, `n_min`, and the
`parity` string. One example from the generated file is

```json
{"a": 729, "b": 697, "d": 1024, "j": 16, "n_min": 287,
 "parity": "1010101010010000", "r": 287}
```

for \(n\equiv287\pmod{65536}\), with
\(T^{16}(n)=(729n+697)/1024<n\) for every \(n\ge287\) in that class.

## Exact numbers

All commands are run from the repository root. The full reproduction command is:

```bash
bash experiments/pilot-sat-4/run_all.sh
```

The individual commands are:

```bash
python3 experiments/pilot-sat-4/stopping_certificates.py \
  --max-k 16 --compact --outdir out/pilot-sat-4
python3 experiments/pilot-sat-4/verify_certificates.py \
  --certificates out/pilot-sat-4/certificates.json \
  --outdir out/pilot-sat-4 --reps-per-certificate 5 \
  --exhaustive-limit 1048576 --seed 20261213
python3 experiments/pilot-sat-4/dead_ends.py
```

The per-\(k\) numbers below come from `out/pilot-sat-4/summary_by_k.csv`, written
by the generator command above and also present in
`out/pilot-sat-4/certificates.json` under `summary_by_k`.

| \(k\) | classes \(2^k\) | certified | need further splitting | certified fraction | max \(j\) |
|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 1 | 1 | 1/2 | 1 |
| 2 | 4 | 2 | 2 | 1/2 | 1 |
| 3 | 8 | 6 | 2 | 3/4 | 3 |
| 4 | 16 | 12 | 4 | 3/4 | 3 |
| 5 | 32 | 24 | 8 | 3/4 | 3 |
| 6 | 64 | 52 | 12 | 13/16 | 6 |
| 7 | 128 | 104 | 24 | 13/16 | 6 |
| 8 | 256 | 224 | 32 | 7/8 | 8 |
| 9 | 512 | 448 | 64 | 7/8 | 8 |
| 10 | 1,024 | 896 | 128 | 7/8 | 8 |
| 11 | 2,048 | 1,840 | 208 | 115/128 | 11 |
| 12 | 4,096 | 3,680 | 416 | 115/128 | 11 |
| 13 | 8,192 | 7,584 | 608 | 237/256 | 13 |
| 14 | 16,384 | 15,168 | 1,216 | 237/256 | 13 |
| 15 | 32,768 | 30,336 | 2,432 | 237/256 | 13 |
| 16 | 65,536 | 61,440 | 4,096 | 15/16 | 16 |

Further exact generation numbers:

| Quantity | Number | Source |
|---|---:|---|
| total certificates over all \(k=1,\ldots,16\) | 121,817 | `out/pilot-sat-4/generation.log`, `total_certificates=`; `summary_by_k.csv` |
| total classes over all \(k=1,\ldots,16\) | 131,070 | `out/pilot-sat-4/generation.log`, `total_classes_all_k=` |
| total certificates needed further splitting at \(k=16\) | 4,096 | `out/pilot-sat-4/summary_by_k.csv`, row `k=16` |
| SHA-256 of `out/pilot-sat-4/certificates.json` | `9410b333e01f112d7c27ca1e14d6b849ab60eb1dc9d57c4e84ff58b91ce375da` | `out/pilot-sat-4/generation.log`, `certificates_sha256=`; repeated in `verification.json` |
| JSON-encoded \(j\)-histogram at \(k=16\) | `{1: 32768, 3: 16384, 6: 4096, 8: 4096, 11: 1536, 13: 1792, 16: 768}` | `out/pilot-sat-4/certificates.json`, `certificate_lists_by_k["16"]["j_histogram"]` |

The verification numbers come from `out/pilot-sat-4/verification.json`, written by
the verifier command above:

| Verification quantity | Exact result | How checked |
|---|---:|---|
| certificates checked at their `n_min` | 121,817 | one direct Collatz run per certificate |
| random representatives checked | 609,085 | 5 per certificate, bit lengths 16, 32, 64, 128, 256, seed 20261213 |
| random affine-formula mismatches | 0 | direct \(T^j(n)\) compared with \((a n+b)/d\) |
| random descent failures (`T^t(n)<n` missing for some \(t\le j\)) | 0 | direct iteration |
| parity-dependence pairs checked | 131,070 | all residue classes at all \(k=1,\ldots,16\), comparing \(n_{\min}\) with \(n_{\min}+2^k\) |
| parity-dependence failures | 0 | same |
| exhaustive certified \(n\) checked for \(2\le n<2^{20}\) | 983,038 | direct run using the \(k=16\) certificate table |
| exhaustive failures | 0 | same |
| negative-control corrupted certificate rejected | true | deliberately corrupted certificate in verifier |
| `failure_count` | 0 | `out/pilot-sat-4/verification.json` |
| `all_pass` | true | same |

The verifier's direct-run histograms also sum to the exact checked counts:
`random_first_drop_histogram` sums to 609,085 and
`exhaustive_first_drop_histogram` sums to 983,038. Both are in
`out/pilot-sat-4/verification.json`.

## Dead ends

1. **Waiting until the full \(k\)-bit prefix was too weak.** I first tried testing
   only the affine state after all \(k\) steps. At \(k=16\) that certifies 54,272
   classes, versus 61,440 if every prefix \(t=1,\ldots,k\) is tested; it loses
   7,168 classes. The reason is that the first descent can happen before all
   \(k\) parity bits have been consumed, so checking only the final state throws
   away valid shorter certificates. Reproduced by
   `python3 experiments/pilot-sat-4/dead_ends.py`; stored in
   `out/pilot-sat-4/dead_ends.json` as
   `headline_k16.final_prefix_only_certified` and
   `headline_k16.lost_by_checking_final_prefix_only`.

2. **The coefficient test alone is not enough for finite representatives.** The
   asymptotic condition \(a_j<d_j\) says the affine image eventually grows slower
   than \(n\), but the constant \(b_j\) and the smallest allowed class member can
   still make the inequality fail there. At \(k=16\), 30 of the 650,880 symbolic
   steps satisfying the coefficient-only condition failed the exact inequality
   at `n_min`. So I kept the exact `n_min` inequality rather than accepting
   \(a_j<d_j\) alone. Reproduced by
   `python3 experiments/pilot-sat-4/dead_ends.py`; stored as
   `headline_k16.coefficient_condition_failed_at_n_min` in
   `out/pilot-sat-4/dead_ends.json`.

3. **A direct run on one or a few representatives cannot certify a whole
   residue class.** I used direct runs only as an independent implementation
   check. The infinite-class statement in the JSON rests on the affine
   inequality at `n_min`; random representatives are a check on the encoding and
   arithmetic, not the certificate argument itself. I did not try to replace the
   inequality with representative sampling.

## Caveats

- This experiment checks only the stated stopping-time property
  ("drops below the starting value"), not the Collatz conjecture and not even
  eventual arrival at 1. A class that drops below itself can still, in
  principle, enter a different cycle or diverge.
- The domain is \(n\ge2\). \(n=1\) is excluded because \(1\to4\to2\to1\) never
  drops below 1. For a class with \(r=1\), the certificate starts at
  \(n_{\min}=2^k+1\), not at 1.
- The 61,440 certified classes at \(k=16\) are a union of residue classes with
  natural density \(15/16\), but the 4,096 unresolved classes are not handled
  here. They are marked as needing further splitting; I did not extend the
  certificate search beyond \(k=16\) in this task.
- The result depends on the parity-prefix fact and on integer arithmetic in
  Python 3.13.17. The verifier independently re-runs the Collatz map and checks
  all 121,817 class representatives plus random and exhaustive samples, but this
  is still a computer experiment, not a Lean/Coq formalization.
- The random check uses a fixed seed and five bit lengths per certificate. It
  found zero mismatches; it is not a proof over all representatives.
- Generated timestamps and the SHA-256 hash can change if the generator is rerun.
  The hash quoted above is specifically for the `certificates.json` checked by
  the verifier in this run.
