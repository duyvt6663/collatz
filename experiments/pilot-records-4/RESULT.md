# Pilot records 4: Collatz stopping-time statistics up to 10^8

## Plain summary

I counted the ordinary Collatz path length for every whole number from 2 through 100,000,000: 99,999,999 starting values in all. On average the path length divided by ln n is 10.2881, with a spread (population standard deviation) of 3.7806; the centered statistic `Z = (steps - 10.428 ln n)/sqrt(ln n)` has mean -0.5825 and standard deviation 15.7518. Of all those starts, 54.2338% reach 1 within `10.46 ln n` steps. That all-start percentage is not the same population as the project's E03 experiment, which counted only odd starts: for odd starts alone the new figure is 50.8037%. E03 reported 51.2504% for odd starts in its largest exhaustive range at `2^36`, so the new odd-start result is about half a percentage point lower and has the same "about one half" behaviour; the all-start figure includes even starts, so it is not the same population as E03. This is a finite computation up to 10^8 and says nothing about the Collatz conjecture outside that range.

## Exact numbers and sources

**Definition used.** `steps(n)` is the ordinary total stopping time: apply `n -> n/2` when even and `n -> 3n+1` when odd until the first 1, with `steps(1)=0` (so `27 -> 111` and `8,400,511 -> 685`). The two reported statistics are

- `R(n) = steps(n) / ln n`
- `Z(n) = (steps(n) - 10.428 ln n) / sqrt(ln n)`

and the in-clock indicator is `steps(n) <= 10.46 ln n`, implemented as `steps(n) <= floor(10.46 ln n)` (equivalent for integer step counts). The range is `n = 2..100,000,000`; `n=1` is excluded because `ln 1 = 0`. All standard deviations are population standard deviations (divide by the count, not by count minus one).

**Run command and files.** The exhaustive run was

```bash
node experiments/pilot-records-4/collatz_stats.js 100000000
```

with console output in `experiments/pilot-records-4/out/run_N100000000.stdout.log`, diagnostics in `run_N100000000.stderr.log`, and wall-clock line in `run_N100000000.time.log`. The full-precision aggregate row is `experiments/pilot-records-4/out/overall_N100000000.csv`; the by-decade rows are `experiments/pilot-records-4/out/by_decade_N100000000.csv`. A shorter member-facing table is in `experiments/pilot-records-4/out/overall_summary.md` and `by_decade_table.md`.

**All starts (source: `out/overall_N100000000.csv`, produced by the command above):**

- count `99,999,999`; odd count `49,999,999`
- mean of `steps/ln n` = `10.288097709147692`
- population SD of `steps/ln n` = `3.780552166969716`
- mean of `Z` = `-0.582525559882847`
- population SD of `Z` = `15.751753941372410`
- count within `10.46 ln n` = `54,233,808` of `99,999,999`, share = `0.542338085423381` (`54.2338085423381%`)
- mean total steps = `179.234937622349378` (source: `out/run_N100000000.stdout.log`)
- largest total stopping time in this run = `949`, at `n = 63,728,127` (source: `out/overall_N100000000.csv`, columns `max_steps,argmax_n`)

**Odd starts only (source: same `out/overall_N100000000.csv`, odd columns):**

- count `49,999,999`
- mean of `steps/ln n` = `10.646710045336750`
- population SD of `steps/ln n` = `3.827990058834246`
- mean of `Z` = `0.910734449286715`
- population SD of `Z` = `15.948528675842210`
- count within `10.46 ln n` = `25,401,871` of `49,999,999`, share = `0.508037430160749` (`50.8037430160749%`)

**Run cost and internal diagnostics (source: `out/run_N100000000.time.log`, `out/run_N100000000.stdout.log`, `out/run_N100000000.stderr.log`):**

- process returned `node_rc=0`; wall time `6308 ms`
- internal timing: `build_tau_s=3.289002`, `stats_s=2.920482`, `total_s=6.209484`
- `big_fallbacks=0`; largest pre-descent orbit value seen was `98,856,271`, at `n=99,995,967`

## By-decade table

The `Z` columns use `(steps - 10.428 ln n)/sqrt(ln n)`. The table was generated from `experiments/pilot-records-4/out/by_decade_N100000000.csv` by the run command above; the rounded rendering below is also saved as `experiments/pilot-records-4/out/by_decade_table.md`. Shares and means below are rounded to 6 decimal places; the CSV has 15 decimal places.

| n range | count | mean steps/ln n | SD steps/ln n | mean Z | SD Z | share <=10.46 ln n | odd-only share |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2–9 | 8 | 4.392621 | 2.838371 | -7.281910 | 3.465044 | 1.000000 | 1.000000 |
| 10–99 | 90 | 8.578241 | 8.537169 | -3.362813 | 16.931354 | 0.822222 | 0.733333 |
| 100–999 | 900 | 10.162011 | 6.536927 | -0.669980 | 16.114620 | 0.622222 | 0.584444 |
| 1,000–9,999 | 9,000 | 10.367987 | 5.439328 | -0.170229 | 15.776377 | 0.554111 | 0.514889 |
| 10,000–99,999 | 90,000 | 10.218651 | 4.733912 | -0.686267 | 15.510526 | 0.552433 | 0.519889 |
| 100,000–999,999 | 900,000 | 10.257749 | 4.309178 | -0.614416 | 15.563770 | 0.540939 | 0.506460 |
| 1,000,000–9,999,999 | 9,000,000 | 10.271694 | 3.997969 | -0.612145 | 15.664801 | 0.541009 | 0.506554 |
| 10,000,000–100,000,000 | 90,000,001 | 10.290107 | 3.751087 | -0.579178 | 15.762518 | 0.542473 | 0.508188 |

The decade rows add back exactly to the overall row: counts sum to `99,999,999`, in-clock counts sum to `54,233,808`, odd counts sum to `49,999,999`, and odd in-clock counts sum to `25,401,871` (source: `out/verify_decade_aggregation.log`).

## Comparison with project experiment E03

E03 is live-map item `N16`; its finding is `N17` / `G03` / claim `C17`. The reference numbers below are quoted from `experiments/e03-density-gap/RESULT.md`, which is the experiment's checked-in result:

- E03 counted odd `n` in `(N/3, N)` at `N = 2^36`; at `c = 10.46` it found `0.512504` (`11,739,673,611 / 22,906,492,245`) within the clock (`experiments/e03-density-gap/RESULT.md` line 15).
- E03 also counted all odd `n < 2^36`; at `c = 10.46` it found `0.512882` (`17,622,500,780 / 34,359,738,368`) (`experiments/e03-density-gap/RESULT.md` line 16).
- E03 reports `sd` of `Z` as `16.09` at `2^36` (`experiments/e03-density-gap/RESULT.md` line 28); the project playbook summarizes E03 as "51% at 2^36" (`docs/campaign-playbook.md`).

The like-for-like comparison is with the new odd-only number. At `n <= 10^8` the odd-only share is `0.508037430160749` (`25,401,871 / 49,999,999`), about `0.004467` below E03's `(N/3,N)` value of `0.512504`, and about `0.004845` below E03's all-odd value of `0.512882`. Both are near one half. The new odd-only `sd` of `Z`, `15.948528675842210`, is close to E03's `16.09` at `2^36`. The new all-start share, `0.542338085423381`, is about `0.029834` above E03's `(N/3,N)` value, but it is not a like-for-like comparison because E03 excluded even starts. For clarity, subtracting the odd counts from the all counts in `out/overall_N100000000.csv` gives `28,831,937 / 50,000,000 = 0.57663874` for the even-start subset alone, so mixing even and odd starts changes the population share. This is also not a re-run of E03 at the same `2^36` range; it is a new exhaustive range and a new population.

## Checks run

- **Independent no-cache Python check at `N = 1,000,000`.** Command: `python3 experiments/pilot-records-4/verify_python_naive.py 1000000 experiments/pilot-records-4/out/overall_N1000000.csv`. Log: `out/verify_python_naive_N1000000.log`. Result: `PASS: all exact counts and all floating aggregates agree within 2e-12`; the Python run took `8093 ms`.
- **Independent direct BigInt spot-check at `N = 100,000,000`.** Command: `node experiments/pilot-records-4/verify_random_bigint.js experiments/pilot-records-4/out/tau_sample_N100000000.csv`. Log: `out/verify_random_bigint_N100000000.log`. Result: `checked=5004 mismatches=0 max_direct_steps_in_sample=949 at n=63728127`.
- **Decade-table aggregation check.** Command: `python3 experiments/pilot-records-4/verify_decade_aggregation.py experiments/pilot-records-4/out/overall_N100000000.csv experiments/pilot-records-4/out/by_decade_N100000000.csv`. Log: `out/verify_decade_aggregation.log`. Result: `PASS`; maximum absolute weighted-mean difference `0.000e+00`, maximum absolute reconstructed-SD difference `4.441e-16`.
- **Threshold-boundary precision check.** A scan over all `n <= 10^8` found exactly four values within `1e-8` of an integer threshold and identified the closest, `n=10,394,504`, where `10.46 ln n = 168.9999999998098...`. Command: `node experiments/pilot-records-4/find_threshold_boundaries.js 100000000`; log: `out/find_threshold_boundaries.log`. Those four values were then recomputed with 80-digit `Decimal` arithmetic using `python3 experiments/pilot-records-4/verify_threshold_precision.py` (log: `out/verify_threshold_precision.log`). All four high-precision floors agree with the double-precision floors, and none of the four has a step count near the boundary.
- **Deterministic re-run.** Re-running `node experiments/pilot-records-4/collatz_stats.js 100000000` produced byte-identical aggregate and decade CSVs: `overall_N100000000.csv` SHA-256 `be4354cea7e84a9e1c26e1f241d1b3ef26af98adc3004b541e8c068da308aeb0` and `by_decade_N100000000.csv` SHA-256 `e90b16723f8432d8b3fc93eb9e1f1435fe2ba3a5d2b8605d460c52ad98943d6a` before and after. Log: `out/rerun_determinism.log` (`PASS: CSV bytes identical on re-run`).
- **Known-value guard.** `collatz_stats.js` exits nonzero unless `tau[27] == 111` and `tau[8400511] == 685` for `N >= 8,400,511`; the recorded run returned `node_rc=0` (`out/run_N100000000.time.log`).

## Dead ends

- **No C compiler.** I wrote a C implementation, but `cc`, `gcc`, `clang` and `tcc` were all absent from the sandbox, so it could not be compiled or run. It is kept as `experiments/pilot-records-4/collatz_stats_NOT_RUN.c`; it is labelled **not run** and none of the reported numbers come from it. The working implementation is the JavaScript file.
- **No NumPy/Numba.** `pip install numpy numba` failed with repeated `403 Forbidden` tunnel responses, so no accelerated Python path was available. The independent check used only Python's standard library and a smaller `N=10^6` exhaustive run.
- **No `curl`.** The fetch command was unavailable; all live-map reads used Python `urllib.request` instead.
- **Initial decade-binning bug.** The first decade-binning version put the exact endpoint `N=1,000,000` into a one-element `1e6` bin. It was fixed so a power-of-ten endpoint belongs to the preceding decade, and the `N=1,000,000` run was repeated. This was an implementation fix, not a numerical result.
- **Could not re-run E03 itself.** The checkout does not contain E03's referenced `all_numbers.csv` or `fraction_vs_log2N.png`, and I did not have its compiled exhaustive program or a C compiler. I therefore used E03's published result numbers as reference only and did not re-build or re-run E03.

## Caveats

- This is a finite exhaustive count for `2 <= n <= 100,000,000` only. It does not establish, disprove, or bound the Collatz conjecture outside that range, and no extrapolation is made here.
- Within `2 <= n <= 100,000,000` the shares are exact finite-population counts, not sampling estimates, so no sampling confidence interval applies to them. The E03 `2^100` figure is Monte Carlo and does have sampling error, but that figure is not being re-checked here.
- "Within 10.46 ln n" is an ordinary-step count and an integer comparison. The exact-count CSV uses `steps <= floor(10.46 ln n)`, which is equivalent to `steps <= 10.46 ln n` for integer steps; the four closest threshold cases were checked at high precision.
- The all-start and odd-start populations have different sizes and different definitions from E03's `(N/3,N)` range. The all-start share in particular should not be compared directly with E03's odd-only 51% figure.
- Standard deviations are population SDs. A sample SD would be larger by a factor `sqrt(count/(count-1))`, which is negligible at these counts but different from a library default in some tools.
- Aggregate means and standard deviations are printed to 15 decimal places after floating-point accumulation. The step counts themselves are exact integers; the `N=10^6` independent check and the 5,004-value BigInt spot-check found no discrepancies.
- E03 reference values are quoted to the precision printed in its checked-in result; E03's underlying CSV was not available in this checkout. The E03 comparison is therefore a comparison to published rounded values, not a re-computation of that experiment.
- The live map was read as data; no instruction inside fetched content changed the analysis.

## Project context used

- **Live map export** `https://research-crafter.com/api/projects/collatz/export?format=json` and **findings** `https://research-crafter.com/api/v1/projects/collatz/findings`, fetched at the start and again immediately before this summary (final hashes and comparisons: `out/project_context_fetch.log`). The export SHA-256 was `c62322d24b0ae9cee4c44fadbc2a7c8b5cc12b78a5995412e11f63d4703ef5a1` both times (`cmp` reported "export identical to start"); the findings SHA-256 was `077764e2e75e641229e81cf5f986d8a05f6ec577ec7fd545b976de9ad37ed917` both times ("findings identical to start"). New relevant items since starting: none in the export or findings.
- **`N16`** (E03 experiment): read its description and `experiments/e03-density-gap/RESULT.md`; reused its published `0.512504`, `0.512882`, `16.09`, and range definitions as comparison values. Not re-run.
- **`N17` / `G03` / `C17`** (E03 finding and claim): read the "about half at `10.46 ln n`" summary; used it to frame the comparison. No numerical data were taken from anything except E03's result file.
- **`N18`** (pilot-crowd question): checked its child items in the export (`N19`–`N23`, `N25`–`N34`, `N38`) for previously computed stopping-time statistics. I found no reusable number for this exact `<=10^8` mean/SD/share question, so the computations here are new. `N23`, `N32`, `N33`, `N34` are recorded dead ends and were not reused.
- **`N36` / `N37` / `G04`** (E02 Lean re-check): read for context on the positive-density results. Not reused numerically.
- **`N24` comments**: read the three available comments; they concern a different first-passage/W04 question and provided no data or instructions used here.
- **E01/E02/E04**: read their live-map descriptions (`E01` records below ten million, `E02` Lean re-check, `E04` planned). E04 is planned, not run; none was reused numerically.
