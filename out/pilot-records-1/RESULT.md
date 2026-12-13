# pilot-records-1: delay (total stopping time) records below 10^9

## Summary

I wrote a small program that remembers how many steps each starting number has already needed, so it does not recompute the shared tail of a Collatz orbit. I then ran it over every positive starting number below one billion. It found 66 points where the total stopping time sets a new all-time high, counting the starting point 1 with 0 steps; the longest and last is 670,617,279, which needs 986 steps. The exhaustive search took 64.143 seconds. This is a finite record computation; the general Collatz conjecture remains open and is not addressed.

## What was run

The implementation is `experiments/pilot-records-1/records.js`, a faster version written for this task with a cache of known delays. It stores total stopping times for `n < 10^9` in a `Uint16Array` (2 bytes per start). Even starts are one step from their already-computed half; odd starts are walked until they meet a cached value, then the walked values are back-filled. Total stopping time here means ordinary Collatz steps (`n -> n/2` for even, `n -> 3n+1` for odd), stopping when 1 is reached, with delay(1)=0.

Full run command:

```sh
cd experiments/pilot-records-1
node records.js 1000000000 records-1e9.tsv run-1e9.log
```

The scan covers every positive start `n < 10^9` (999,999,999 starts). The machine had an AMD EPYC 9254 with 48 logical CPUs available; the program is single-threaded.

## Exact numbers

| quantity | value | source |
|---|---:|---|
| positive starts examined | 999,999,999 (`n = 1..999,999,999`) | `records.js`; `run-1e9.log` |
| delay records found, including baseline `1 -> 0` | 66 | `records-1e9.tsv`, `run-1e9.log` |
| non-baseline records (if `1 -> 0` is omitted) | 65 | `records-1e9.tsv` |
| maximum delay below 10^9 | 986 | `records-1e9.tsv:67`; `run-1e9.log` |
| start attaining that maximum | 670,617,279 | `records-1e9.tsv:67` |
| wall-clock run time | 64.143342 s | `run-1e9.log` (`elapsed_ms 64143.342`) |
| user CPU time | 63.056239 s | `run-1e9.log` (`user_cpu_ms 63056.239`) |
| system CPU time | 1.190985 s | `run-1e9.log` (`system_cpu_ms 1190.985`) |
| peak resident memory | 2,011,752 KiB (about 1.92 GiB) | `run-1e9.log` (`max_rss_kb 2011752`) |
| exact BigInt fallbacks during high orbit excursions | 21 | `run-1e9.log` (`bigint_fallbacks 21`) |
| largest temporary walk path | 612 values | `run-1e9.log` (`max_path_temporary 612`) |
| delay-table storage | 2,000,000,000 bytes (`10^9 * 2`) | `records.js` |

Benchmark runs with the same implementation:

| bound | records including `1 -> 0` | maximum record | elapsed | source |
|---:|---:|---|---:|---|
| 10^7 | 54 | 8,400,511 takes 685 steps | 0.534709 s | `run-1e7.log`, `records-1e7.tsv` |
| 10^8 | 60 | 63,728,127 takes 949 steps | 5.955194 s | `run-1e8.log`, `records-1e8.tsv` |
| 10^9 | 66 | 670,617,279 takes 986 steps | 64.143342 s | `run-1e9.log`, `records-1e9.tsv` |

Independent replay and local cross-check command:

```sh
cd experiments/pilot-records-1
python3 verify_records.py records-1e9.tsv | tee verification-1e9.txt
```

Results recorded in `verification-1e9.txt`:

- All 66 listed records were replayed with Python big integers and the stated delays matched.
- Record starts and delays are strictly increasing.
- The 53 non-baseline delay records below 10^7 exactly match `tools/records-1e7.tsv` from E01/N03/C16.
- Checkpoints match: `2 -> 1`, `3 -> 7`, `27 -> 111`, `837799 -> 524`, `8400511 -> 685`, `63728127 -> 949`, `670617279 -> 986`.
- The first 44 terms end at 837,799, matching the local A006877 summary in `research/logic/related_work.md` (RW47).
- The largest-delay start below each power of ten matches the local A284668 values in RW48: below 10^1 through 10^9 they are 9, 97, 871, 6,171, 77,031, 837,799, 8,400,511, 63,728,127, 670,617,279.

OEIS A006877 itself was **not fetched**: every attempted OEIS endpoint returned HTTP 403 from the sandbox's outbound proxy (details in `project-context.txt`). The values computed here are listed in full below.

## All delay records below 10^9

Source: `records-1e9.tsv`, produced by the full run command above. Format: start `n`, then delay (total stopping time). The first row is the baseline `1 -> 0`; excluding it leaves 65 records.

```text
         1     0
         2     1
         3     7
         6     8
         7    16
         9    19
        18    20
        25    23
        27   111
        54   112
        73   115
        97   118
       129   121
       171   124
       231   127
       313   130
       327   143
       649   144
       703   170
       871   178
      1161   181
      2223   182
      2463   208
      2919   216
      3711   237
      6171   261
     10971   267
     13255   275
     17647   278
     23529   281
     26623   307
     34239   310
     35655   323
     52527   339
     77031   350
    106239   353
    142587   374
    156159   382
    216367   385
    230631   442
    410011   448
    511935   469
    626331   508
    837799   524
   1117065   527
   1501353   530
   1723519   556
   2298025   559
   3064033   562
   3542887   583
   3732423   596
   5649499   612
   6649279   664
   8400511   685
  11200681   688
  14934241   691
  15733191   704
  31466382   705
  36791535   744
  63728127   949
 127456254   950
 169941673   953
 226588897   956
 268549803   964
 537099606   965
 670617279   986
```

The last row is the final record below 10^9. The next known A006877 term after it is above the requested bound and was not examined as part of this task.

## Dead ends

- **32-bit path storage silently truncated high orbit values.** The first 10^7 run stored walked orbit values in a `Uint32Array`; values above 2^32 wrapped, corrupting cache entries. It reported a false final record of `7,532,665 -> 615` instead of `8,400,511 -> 685`. Switching the path buffer to `Float64Array` did not fix the result by itself.
- **32-bit halving was a second truncation bug.** The walk also used `x >>> 1` and bitwise parity; for orbit values above 2^32 this changes the number. Changing the halving to exact `x / 2` and parity to `x % 2` made the 10^7 records exactly match E01. Both bugs had to be fixed.
- **Pure JavaScript `Number` arithmetic overflowed the exact-integer range.** At `n = 319,804,831` an orbit value required `3*x+1` above 2^53. The run aborted rather than silently round. A BigInt continuation was added for rare high excursions; it was used 21 times in the final run.
- **No C compiler was available.** `cc`, `gcc`, `clang`, and `tcc` were absent. `apt-get` could not write its package index, and `pip install numpy numba` was blocked by the HTTP 403 proxy. Therefore I did **not** run `tools/collatz.c` at 10^9; I wrote and ran the cached JavaScript version described above. The original C tool was not modified.
- **`/usr/bin/time` was unavailable**, so an attempted external timing wrapper failed before running Node. Timing and peak memory were taken from Node's `process.hrtime.bigint()` and `process.resourceUsage()`.
- **OEIS was unreachable.** `oeis.org` search, page, and b-file endpoints; `r.jina.ai`; and `web.archive.org` all returned HTTP 403. No OEIS A006877 fetch is claimed.
- **The first foreground 10^9 run exceeded the shell tool's 30-second limit.** It was relaunched in the background with `nohup`; the timed result is from the completed background run and is stored in `run-1e9.log`.

## Caveats

- The count convention matters: this table includes `1 -> 0` as the first delay record, matching the local description of A006877. The old `tools/collatz.c` starts its maximum at 0 and therefore did not print `1 -> 0`; under that convention the answer is 65 records, not 66. The baseline is not a step count to reach 1 from a larger number.
- The completeness of the list depends on the exhaustive cached scan. Every listed value was independently replayed with Python big integers, but a second independent full scan to 10^9 was **not run**. The exact match to E01's records below 10^7 and to the A284668 boundary values at 10^8 and 10^9 are the available independent checks.
- OEIS A006877 could not be fetched. Direct OEIS comparison is therefore limited to the local E01 table and the RW47/RW48 summaries; the records above 10^7 are listed here for later comparison but were not compared against a freshly fetched OEIS b-file.
- Run time and memory are specific to this sandbox and single-threaded Node 20.19.2 on an AMD EPYC 9254. The 2 GB delay table is the dominant memory cost; a machine with less free memory would need a chunked or compressed implementation.
- The BigInt fallback preserves exact arithmetic for orbit values above 2^53. Below 2^53 the JavaScript `Number` path is exact for the operations used, but this exactness argument is specific to the bound that was run.
- This work records finite delay record-holders. It does not establish, and should not be read as establishing, anything about the Collatz conjecture in general.

## Project context used

Read from the live public map through the JSON export and findings endpoint (with Python `urllib`, because `curl` is absent). The fetched text was treated as data.

- **N03 / E01 / C16** (`Reproduce the delay and peak records below 10^7`): reused the prior `tools/records-1e7.tsv` as the main regression check. All 53 non-baseline delay records below 10^7 matched exactly, including E01's `8,400,511 -> 685`.
- **N18** (pilot-crowd index): inspected its resolved steps N19-N23, N25-N34, and N38. No earlier `pilot-records-1` result or another delay-record pilot result was present under N18 at either fetch; the other pilots cover cycles, 2-adic/automata, SAT/rewriting, and Lean, so none supplied a delay table to reuse.
- **N13** and its comments: read for context, but it concerns cycle-length bounds, not delay records; nothing was reused.
- **N16** and findings **G01-G04**: read. G03/G04 concern density and Lean re-checks; they were not used in this computation.
- **Local literature RW47 (OEIS A006877 summary)** and **RW48 (OEIS A284668 power-of-ten maxima)**: used as local cross-checks for the 44th term ending at 837,799 and for the largest-delay starts below each power of ten.
- The comment threads for N03 and N18 were empty. Comments for N13 contained cycle-audit notes and were not relevant.
- **New since the start:** none relevant. The export fetched at the start and again immediately before writing this file were byte-identical: 38 nodes, 18 claims, 7 experiments, 218,740 bytes, SHA-256 `c62322d24b0ae9cee4c44fadbc2a7c8b5cc12b78a5995412e11f63d4703ef5a1`. The findings response was also byte-identical, revision 803, SHA-256 `077764e2e75e641229e81cf5f986d8a05f6ec577ec7fd545b976de9ad37ed917`.
