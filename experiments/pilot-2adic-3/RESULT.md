# Pilot 2-adic 3: residue-class stopping table and decay fit

I computed the Terras shortcut-map stopping-time table for parity-prefix lengths `k = 1..32`. For each `k`, every residue modulo `2^k` corresponds to one length-`k` even/odd pattern. I counted the patterns for which no prefix has `3^(number of odd steps) < 2^(prefix length)`: those are the stopping-time survivors (their density is the fraction of `n` with stopping time `> k`). The complementary fraction is the fraction whose pattern guarantees a drop below the start by step `k`. The survivor share fell from `0.5` at `k=1` to `0.00962696108035743` at `k=32`; the guaranteed-drop share rose from `0.5` to `0.990373038919643`. This agrees with the known Terras--Everett statement (recorded in `research/logic/related_work.md`, RW06 and RW07, and as `TerrasEverett` in `Collatz/Statements.lean:52-54`) that the set of finite stopping times has natural density one, so the survivor density tends to zero. The decay is not a clean single exponential over the computable range: the descriptive exponential fit for `k=8..32` has `lambda = 0.917176244124`, but extending the same exact recurrence to `k=512` gives a later-window `lambda = 0.962279262471`. No claim is made about reaching 1 or about the Collatz conjecture; this is a finite residue-class computation.

## Reproduce and artifacts

Main command (run from `/home/lush/work`; exited 0):

```bash
python3 experiments/pilot-2adic-3/stopping_density.py > out/pilot-2adic-3/stdout.log 2>&1
```

The script uses only the Python standard library. Its exact output numbers are in:

- `out/pilot-2adic-3/stopping_density_table.csv` -- the 32-row table below.
- `out/pilot-2adic-3/stopping_density_table.txt` -- same table plus fits in plain text.
- `out/pilot-2adic-3/extended_decay_k1_512.csv` -- exact recurrence extended to `k=512` for the fit-stability check.
- `out/pilot-2adic-3/fit_and_validation.json` -- all fit parameters and validation flags.
- `out/pilot-2adic-3/validation_k1_20.csv` -- brute-force residue validation.
- `out/pilot-2adic-3/stopping_density.svg` -- plot of `log10(D_k)` with the `k=8..32` fit.
- `out/pilot-2adic-3/run.log`, `out/pilot-2adic-3/stdout.log` -- logs.

## Exact table

Definition: `D_k = N_k / 2^k`, where `N_k` is the number of length-`k` parity words satisfying `3^(a_i) > 2^i` for every prefix `i=1..k`, with `a_i` the count of odd steps in the prefix. `D_k` is the density of integers with stopping time `> k`; `1 - D_k` is the fraction whose pattern already forces a drop by step `k`. These exact values are in `out/pilot-2adic-3/stopping_density_table.csv`, produced by the command above.

| k | surviving words `N_k` | `2^k` | survivor density `D_k` | forced-drop fraction `1-D_k` |
|---:|---:|---:|---:|---:|
| 1 | 1 | 2 | 0.5 | 0.5 |
| 2 | 1 | 4 | 0.25 | 0.75 |
| 3 | 2 | 8 | 0.25 | 0.75 |
| 4 | 3 | 16 | 0.1875 | 0.8125 |
| 5 | 4 | 32 | 0.125 | 0.875 |
| 6 | 8 | 64 | 0.125 | 0.875 |
| 7 | 13 | 128 | 0.1015625 | 0.8984375 |
| 8 | 19 | 256 | 0.07421875 | 0.92578125 |
| 9 | 38 | 512 | 0.07421875 | 0.92578125 |
| 10 | 64 | 1024 | 0.0625 | 0.9375 |
| 11 | 128 | 2048 | 0.0625 | 0.9375 |
| 12 | 226 | 4096 | 0.05517578125 | 0.94482421875 |
| 13 | 367 | 8192 | 0.0447998046875 | 0.9552001953125 |
| 14 | 734 | 16384 | 0.0447998046875 | 0.9552001953125 |
| 15 | 1295 | 32768 | 0.039520263671875 | 0.960479736328125 |
| 16 | 2114 | 65536 | 0.032257080078125 | 0.967742919921875 |
| 17 | 4228 | 131072 | 0.032257080078125 | 0.967742919921875 |
| 18 | 7495 | 262144 | 0.0285911560058594 | 0.971408843994141 |
| 19 | 14990 | 524288 | 0.0285911560058594 | 0.971408843994141 |
| 20 | 27328 | 1048576 | 0.02606201171875 | 0.97393798828125 |
| 21 | 46611 | 2097152 | 0.0222258567810059 | 0.977774143218994 |
| 22 | 93222 | 4194304 | 0.0222258567810059 | 0.977774143218994 |
| 23 | 168807 | 8388608 | 0.0201233625411987 | 0.979876637458801 |
| 24 | 286581 | 16777216 | 0.0170815587043762 | 0.982918441295624 |
| 25 | 573162 | 33554432 | 0.0170815587043762 | 0.982918441295624 |
| 26 | 1037374 | 67108864 | 0.0154580771923065 | 0.984541922807693 |
| 27 | 1762293 | 134217728 | 0.0131301060318947 | 0.986869893968105 |
| 28 | 3524586 | 268435456 | 0.0131301060318947 | 0.986869893968105 |
| 29 | 6385637 | 536870912 | 0.0118941757827997 | 0.9881058242172 |
| 30 | 12771274 | 1073741824 | 0.0118941757827997 | 0.9881058242172 |
| 31 | 23642078 | 2147483648 | 0.01100920047611 | 0.98899079952389 |
| 32 | 41347483 | 4294967296 | 0.00962696108035743 | 0.990373038919643 |

The CSV also contains `density_first_drop_exactly_k = (2N_{k-1}-N_k)/2^k`. Example values: `k=1: 0.5`, `k=2: 0.25`, `k=3: 0`, `k=4: 0.0625`; the zeros are expected because the first coefficient drop need not occur at every step. These exact-time fractions are not the same thing as the cumulative forced-drop fraction in the task.

## Decay fits

All fit numbers below are in `out/pilot-2adic-3/fit_and_validation.json`, produced by the reproduce command.

- Descriptive log-linear fit over `k=8..32`: `D_k = C * lambda^k` with `C = 0.146653472963`, `lambda = 0.917176244124`, `R^2(log D) = 0.991115060624`.
- Descriptive power-times-exponential fit over `k=8..32`: `D_k = C * k^b * lambda^k` with `C = 0.344013169337`, `b = -0.466723654013`, `lambda = 0.940904405172`, `R^2(log D) = 0.994030226846`.
- Extended exact recurrence fit, log-linear, `k=8..512`: `lambda = 0.959215125449`, `C = 0.0186465954389`, `R^2 = 0.996043683577`.
- Extended exact recurrence fit, log-linear, later window `k=256..512`: `lambda = 0.962279262471`, `C = 0.00568564497634`, `R^2 = 0.999874280528`.
- Extended exact recurrence fit, power-times-exponential, `k=8..512`: `lambda = 0.964875002719`, `b = -1.09751988083`, `C = 1.35986359621`, `R^2 = 0.99996054575`.
- Extended exact recurrence fit, power-times-exponential, `k=64..512`: `lambda = 0.965396849012`, `b = -1.22782283749`, `C = 2.39108558299`, `R^2 = 0.999979540177`.

A diagnostic large-deviation scale, not a finite-k asymptotic theorem and not used as data, is `delta = 2/log2(3)-1 = 0.261859507142915`, rate `0.0346881852320175`, `exp(-rate) = 0.965906553233`. The later-window fits move toward this scale; the `k=8..32` fit should not be read as an asymptotic rate.

## Validation and comparison

- Brute-force validation: `out/pilot-2adic-3/validation_k1_20.csv` was produced by the same command. It enumerates all residues modulo `2^k` for `k=1..20` (2,097,150 residues total), checks the prefix criterion directly, and simulates the shortcut orbit for each representative. There were **0 mismatches for every residue `r >= 2`** across all `k=1..20`. The only mismatches were the density-zero fixed-point residues `0` and `1` (for example at `k=20`, prefix survivors `27328`, actual representative-orbit survivors `27330`). This is why the reported Terras density is the prefix-criterion density, not a literal count of representatives.
- Monotonicity: `D_{k+1} <= D_k` was true for all `k=1..512` (`out/pilot-2adic-3/fit_and_validation.json`, `monotonicity`). This is consistent with the known qualitative result that the stopping-time survivor density decreases toward zero.
- Comparison to known values: the repo's sourced summary says Terras (1976) showed the set with finite stopping time has natural density one and that stopping-time sets are unions of residue classes mod `2^k` (`research/logic/related_work.md`, RW06), and Everett (1977) independently obtained natural density one (`RW07`). The computed table reproduces the structural picture: positive survivor density at every finite tested `k`, non-increasing in `k`, falling to `0.00962696108035743` by `k=32`. No external numeric density table was available in the checkout, so no literal literature numbers are claimed beyond that sourced qualitative statement.

## Dead ends

- **Direct residue enumeration through `k=32` was not run.** It would require enumerating `2^32 = 4,294,967,296` residues and simulating orbits; that is not practical in the available budget. I used an exact prefix-count dynamic program for `k=1..32` and brute-force residue/orbit validation only through `k=20`.
- **External OEIS/literature lookup of a numeric table failed.** The environment had no `curl`, and a Python `urllib` request to OEIS failed with `URLError: Tunnel connection failed: 403 Forbidden`. Therefore I did not invent or import external table values; the comparison above is to the sourced Terras--Everett statement only.
- **A single pure exponential was not a stable decay description over the full computed range.** It fits the `k=8..32` window with high `R^2`, but its `lambda` drifts from `0.917176244124` (`k=8..32`) to `0.959215125449` (`k=8..512`) and `0.962279262471` (`k=256..512`). I added the power-times-exponential descriptive fit and report the drift as a caveat instead of presenting one biased rate.
- **Counting only `T^k(r) < r` at exactly step `k` is the wrong quantity for the task.** That exact-time count has zeros at `k=3,6,9,...` and is not the stopping-time density; I instead count a drop at any step up to `k`, and separately report the exact-first-drop density as a diagnostic column.

## Caveats

- This is a finite residue-class computation. It says nothing about whether every positive integer reaches 1, and it is not a claim about the Collatz conjecture.
- "Forces a drop" is used in the natural-density/Terras sense: the parity class eventually drops. For a literal small representative, there can be exceptions. Up to the brute-force limit `k=20`, all such mismatches were the two fixed-point representatives `0` and `1`; at `k=32` the literal representative-orbit count would differ by at most `2/2^32 = 4.656612873077393e-10` in density.
- The dynamic-program recurrence was checked against direct residue/orbit enumeration for `k=1..20`; values for `k=21..32` rely on the same exact recurrence. The script also checks only that its final histogram sums to `N_k`, which is a bookkeeping check, not an independent verification for `k=21..32`.
- The fits are descriptive statistics of the computed sequence, not a derivation of the asymptotic decay law. The large-deviation benchmark is a diagnostic only. The extended `k` values were computed to test fit stability and are not part of the requested `k=1..32` table.
