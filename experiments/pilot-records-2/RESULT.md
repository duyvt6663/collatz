# pilot-records-2: path (peak) records below \(10^9\)

I followed the Collatz rule from every starting number below one billion and recorded the highest number reached by each orbit. A start is a "path record" when its high point is higher than the high point of every smaller start. I found 44 such starts. The largest high point is 1,414,236,446,719,942,480, reached from 319,804,831; after that start, no smaller-than-one-billion start sets a new high point. The bulk sweep is exact integer arithmetic with an overflow abort, and every reported orbit was independently re-walked with Python arbitrary-precision integers below \(2^{128}\). I could not reach OEIS from the sandbox, so the only independent known-list comparison available was the project's own table below \(10^7\): all 38 peak records there match exactly.

## Results and exact numbers

- Exhaustive range: every integer \(1 \le n < 1{,}000{,}000{,}000\). The final line of `out/records_1e9-run.log` is `wrote experiments/pilot-records-2/data/records_1e9.json and experiments/pilot-records-2/data/records_1e9.tsv`; no overflow or error line occurs in that log.
- Run command:
  `/opt/mini/bin/python experiments/pilot-records-2/peak_records.py --N 1000000000 --C 30000000 --chunk 1000000 --workers 2 --out experiments/pilot-records-2/data --label records_1e9`
- Wall time: **609.7644217014313 s** (10 min 9.76 s), from `out/records_1e9.json` field `wall_seconds`.
- Total orbit updates: **34,475,174,738**, from `out/records_1e9.json` field `total_orbit_ops`. Of these, 5,000,834,492 were in the two direct precompute ranges and 29,474,340,246 were table-assisted updates, from the `results` array in the same file.
- Number of peak records: **44** (`n_records` in `out/records_1e9.json`; 44 data rows plus header in `out/records_1e9.tsv`).
- Largest peak: **1,414,236,446,719,942,480** at start **319,804,831**, bit length **61** (`max_peak`, `max_peak_n`, `max_peak_bit_length` in `out/records_1e9.json`).
- Table SHA-256: `3e7873401a68c4436fc612cfb307e1e7c72d0f28c37093fc46ec1d5e436481bf` for `out/records_1e9.tsv` (also in `out/records_1e9_verified.json`).
- Full table: `out/records_1e9.tsv` (columns `n`, `peak`) and `out/records_1e9_with_steps.tsv` (adds total stopping time and peak bit length).

### The six records at or above \(10^7\)

| n | peak |
|---:|---:|
| 19,638,399 | 306,296,925,203,752 |
| 38,595,583 | 474,637,698,851,092 |
| 80,049,391 | 2,185,143,829,170,100 |
| 120,080,895 | 3,277,901,576,118,580 |
| 210,964,383 | 6,404,797,161,121,264 |
| 319,804,831 | 1,414,236,446,719,942,480 |

These six rows are the final six data rows of `out/records_1e9.tsv`. The preceding 38 rows are exactly the peak records below \(10^7\).

### Independent re-check of the reported peaks

- Command:
  `/opt/mini/bin/python experiments/pilot-records-2/verify_records.py --tsv experiments/pilot-records-2/data/records_1e9.tsv --out-json experiments/pilot-records-2/data/records_1e9_verified.json`
- Result: **44 / 44** reported peaks recomputed exactly, `all_recomputed_peaks_equal: true`, `failures: []` in `out/records_1e9_verified.json`.
- Largest bit length of any visited value in those 44 orbits: **61** (`max_visited_bit_length` in `out/records_1e9_verified.json`). The verifier asserts every visited value is below \(2^{128}\).
- The verifier's wall time was 0.0016028881072998047 s; this is only the re-check of 44 orbits, not the exhaustive sweep.

### Comparison with the accessible known list

- Command:
  `/opt/mini/bin/python experiments/pilot-records-2/compare_known.py --ours experiments/pilot-records-2/data/records_1e9.tsv --out-json experiments/pilot-records-2/data/comparison_1e7.json --out-tsv experiments/pilot-records-2/data/comparison_1e7.tsv`
- Result below \(10^7\): **38 records in our table, 38 known peak records, 0 differences**, `exact_match: true` in `out/comparison_1e7.json`.
- The known table used was the project's `tools/records-1e7.tsv`, SHA-256 `589c4b871f2c5cd1a808ba7e03b31629066a29d5064ef6a7ea9326283eb671a5`.
- **OEIS A006884 / A006885 were not reachable.** A fetch of `https://oeis.org/A006884/b006884.txt` failed with proxy HTTP 403; attempts through `http://oeis.org`, `https://r.jina.ai/...`, `http://ericr.nl/wondrous/pathrecs.html`, and `https://sweet.ua.pt/tos/3x+1.html` also returned HTTP 403. Therefore no OEIS numbers were used and no OEIS comparison is claimed.
- Difference summary: no difference against the accessible known table below \(10^7\); the six records from \(10^7\) to \(10^9\) have no independently fetched known-list counterpart in this sandbox.

## Reproducibility files

- `out/RUN.md`: exact reproduce commands.
- `out/environment.txt`: machine, CPU quota, Python and NumPy versions.
- `out/records_1e9-run.log`: full run log.
- `out/records_1e9.json`: run parameters, timings, per-range operation counts, record list.
- `out/records_1e9.tsv`: all 44 records.
- `out/records_1e9_with_steps.tsv`: 44 records plus orbit lengths.
- `out/records_1e9_verified.json`: arbitrary-precision re-check of all 44 peaks.
- `out/comparison_1e7.json` and `out/comparison_1e7.tsv`: exact comparison against the in-repo known table.

## Dead ends

1. **OEIS and other external record tables were unreachable.** The sandbox proxy returned HTTP 403 for `oeis.org`, `r.jina.ai`, `ericr.nl`, and `sweet.ua.pt`. I did not substitute remembered or generated values for a known list; the external comparison is simply not run.
2. **No C compiler was available.** `gcc`, `cc`, `clang`, `tcc`, `zig`, `rustc`, and `go` were absent, so I could not compile `tools/collatz.c` (the existing 128-bit program). The scan was implemented in Python/NumPy instead.
3. **The first table-cache benchmark hung and then timed out.** It called `np.arange(lo, ...)` with `lo=0`, and the orbit of 0 never reaches 1. Fixing the lower bound to `max(1, lo)` made it run; this is why the production script starts the direct table at 1.
4. **More workers did not give more speed.** On a 5M-start test, 2 workers ran at about 57.4M orbit updates/s, 4 at about 50.6M, and 8 at about 53.5M; the cgroup quota is 2 CPUs (`cpu.max = 200000 100000`). The production run therefore used 2 workers.
5. **A literal 128-bit-cell bulk sweep was not available.** The bulk pass is vectorized 64-bit arithmetic with an explicit abort if an odd update would exceed the 64-bit range. The run completed with no abort, and the separate re-check uses unbounded Python integers under a \(2^{128}\) assertion. See the caveat below.

## Caveats

- The exhaustive sweep uses `uint64` NumPy cells, not literal `__int128` cells. It is exact for this range because the guard never fired: the largest reported peak is 61 bits, and the verifier found no visited value above 61 bits. A literal 128-bit implementation would therefore produce the same values, but I did not run one.
- The 44-orbit verifier confirms the reported peak values and their ordering. It does not by itself re-prove that the underlying sweep covered every start; that rests on the algorithm (direct table below 30,000,000 plus exhaustive table-assisted scan above it) and on the exact match to the known table below \(10^7\).
- The known table `tools/records-1e7.tsv` is a project artifact; the project claims it matches OEIS, but I could not independently fetch OEIS in this sandbox.
- `N = 10^9` means starts \(n < 1,000,000,000\), not \(\le 1,000,000,000\).
- Run time is specific to this sandbox: 48 visible CPUs but a 2-CPU cgroup quota, 4 GiB memory cap, Python 3.13.17, NumPy 2.5.5.
- This is a finite computation. It does not assert anything about the Collatz conjecture beyond the checked finite range.

## Project context used

- Read at the start: `README.md`, `research/logic/problem.md`, and `docs/campaign-playbook.md`.
- Live map export at revision **803**, build `2026-12-13 17:15`, commit `121aadd059d69bfec9ed7c0fc21c412215d3a929`; saved as `project-export-start.json` and `project-export-finish.json`, both SHA-256 `c62322d24b0ae9cee4c44fadbc2a7c8b5cc12b78a5995412e11f63d4703ef5a1`.
- Read findings `G01`–`G04` (saved as `findings-start.json` / `findings-finish.json`, revision 803). They concern the crowd tree, the toy proof, density, and Lean density checks; none supplied peak-record data.
- Reused:
  - `E01` and `N03`: the project's delay/peak-record run below \(10^7\), including the baseline `tools/records-1e7.tsv`;
  - `C16`: the claim that the below-\(10^7\) records reproduce (used as the comparison target, not as a proof);
  - `RW45`, `RW42`, `RW43`, `RW47`, `RW48`: related-work summaries on delay/path/stopping-time records and OEIS tables. Their external tables were not reachable, so they informed context only.
- Checked for other pilot work: `N18` is the pilot-crowd step; its child steps `N25`–`N38` concern other topics. Searches for `pilot-records` returned no results at start and finish. `E02`–`E04` concern density and cycles, not peak records, and were not reused.
- Comments: `N18`, `N03`, and `N13` comment fetches returned no comments or comments unrelated to peak records; saved start/finish comment files are in the task directory.
- Anything new since the start: **none**. The finish export and finish findings are byte-identical to the start files (same SHA-256 values, revision 803), the `pilot-records` search still returns no items, and the `N18`/`N03` comment responses are still empty.
