# pilot-records-5: independent Python re-implementation of the E01 records below \(10^7\)

## Plain-language summary

The Collatz rule is: if a number is even, halve it; if it is odd, triple it and add one; repeat until the number reaches 1. A **delay record** is a starting number that takes longer to reach 1 than every smaller starting number, and a **peak record** is a starting number whose journey reaches a higher value than every smaller starting number. I wrote a second records program in Python (Rust, numba and a C compiler were not available in this sandbox) and ran it over every starting number from 1 through 10,000,000 inclusive. I also reran it with the last start at 9,999,999 to match the phrase "below ten million"; both runs produced exactly the same 91 record rows as the supplied `tools/records-1e7.tsv`, with identical bytes and the same SHA-256 fingerprint. There was no difference in the record table. The longest path below ten million starts at 8,400,511 and takes 685 steps; the highest value reached is 60,342,610,919,632, from a start of 6,631,675. This is a finite check of the supplied table only; it says nothing about starting numbers above ten million or about the Collatz conjecture in general.

## What was implemented

`experiments/pilot-records-5/records_py.py` is a from-scratch Python implementation, not a translation of `tools/collatz.c`. It uses Python arbitrary-precision integers for the orbit arithmetic and compact `array('I')` / `array('Q')` tables for memory. For every `n` in increasing order it walks forward only until the first value `x < n`, then reuses the already-computed values:

- `delay[n] = steps_walked + delay[x]`
- `peak[n] = max(values seen on the walk, peak[x])`

It seeds `delay[1] = 0` and `peak[1] = 1`, then emits a row only when a strict new delay maximum or a strict new peak maximum is found, checking delay before peak at the same `n`, matching E01's format and ordering.

A second, deliberately slow script, `experiments/pilot-records-5/naive_prefix_check.py`, follows every complete orbit with no memoisation for \(n \le 200{,}000\) and compares its record prefix against `tools/records-1e7.tsv`. This is an independent check of the record ordering/semantics on a smaller range.

## Exact numbers

All commands below were run from `/home/lush/work`. Generated tables and logs are in `out/pilot-records-5/`; source code and this file are in `experiments/pilot-records-5/`. The checkout's `.lushignore` excludes generated `.tsv`, `.json`, and `.log` files, so `experiments/pilot-records-5/artifacts/` holds committed `.txt` copies of the key evidence; their byte content is identical to the corresponding files in `out/pilot-records-5/`.

### 1. Main exhaustive re-implementation to \(10^7\)

Command:

```bash
python3 experiments/pilot-records-5/records_py.py \
  --limit 10000000 \
  --out out/pilot-records-5/reproduced-1e7.tsv \
  --compare tools/records-1e7.tsv \
  --report-json out/pilot-records-5/report-1e7.json
```

Report and log: `out/pilot-records-5/report-1e7.json`, `out/pilot-records-5/run-1e7.log`.

- Starting numbers covered: **1 through 10,000,000 inclusive** (`--limit 10000000` in the command above).
- Strict record rows produced: **91** (`report-1e7.json`: `"records": 91`; `"our_record_lines": 91`).
- Reference record rows: **91** (`report-1e7.json`: `"reference_record_lines": 91`).
- Delay records: **53**; peak records: **38** (`grep -c '^delay' tools/records-1e7.tsv` and `grep -c '^peak' tools/records-1e7.tsv`; also in `out/pilot-records-5/record-counts.txt`).
- Data-line count including header: **92** (`wc -l tools/records-1e7.tsv` gives 92).
- SHA-256 of `out/pilot-records-5/reproduced-1e7.tsv`: `589c4b871f2c5cd1a808ba7e03b31629066a29d5064ef6a7ea9326283eb671a5`.
- SHA-256 of `tools/records-1e7.tsv`: `589c4b871f2c5cd1a808ba7e03b31629066a29d5064ef6a7ea9326283eb671a5`.
- Byte-for-byte comparison: **equal** (`report-1e7.json`: `"byte_for_byte_equal": true`; `diff -u tools/records-1e7.tsv out/pilot-records-5/reproduced-1e7.tsv` exited 0 with no output).
- Direct, uncached simulations of the **91** starts named in the reference records: **91 matched, 0 failed** (`report-1e7.json`: `"direct_orbit_checks_ok": 91`, `"direct_orbit_checks_failed": []`).
- Build-table time: **5.387 s**; record-emission time: **0.935 s**; total internal time: **6.323 s** (`report-1e7.json`: `seconds_build_tables`, `seconds_emit_records`, `seconds_total`).
- Wall-clock span in `run-1e7.log`: `utc_start=2026-12-13T13:49:59Z` to `utc_end=2026-12-13T13:50:05Z` (about 6 s, including shell start/end overhead).
- Peak resident set size: **134,104 KiB** (`report-1e7.json`: `"max_rss_kib": 134104`).
- Python version: **3.13.17** (`report-1e7.json`: `"python": "3.13.17"`; `environment.log`).

Specific rows from the reference file (line numbers are `grep -n` on `tools/records-1e7.tsv`; the reproduced file is byte-identical):

- Line 14: `delay\t27\t111` — start 27 takes **111** steps.
- Line 90: `peak\t6631675\t60342610919632` — start **6,631,675** reaches a maximum of **60,342,610,919,632**.
- Line 92: `delay\t8400511\t685` — start **8,400,511** takes **685** steps.

The full byte-identical output is in `out/pilot-records-5/reproduced-1e7.tsv`.

### 1b. Boundary check: last start 9,999,999 instead of 10,000,000

E01's note says "for each n from 1 through 9,999,999", while `tools/collatz.c` loops `n <= limit` and E01's procedure passes `10000000`. To cover both readings I reran the same comparison with the last start at 9,999,999:

```bash
python3 experiments/pilot-records-5/records_py.py   --limit 9999999   --out out/pilot-records-5/reproduced-9999999.tsv   --compare tools/records-1e7.tsv   --report-json out/pilot-records-5/report-9999999.json
```

- Strict record rows: **91**; reference rows: **91**.
- SHA-256 of `out/pilot-records-5/reproduced-9999999.tsv`: `589c4b871f2c5cd1a808ba7e03b31629066a29d5064ef6a7ea9326283eb671a5` (same as the main run and the reference).
- Byte-for-byte comparison: **equal** (`diff -u` exited 0; `report-9999999.json`: `"byte_for_byte_equal": true`).
- Time: build tables **5.576 s**, emission **0.937 s**, total **6.513 s** (`out/pilot-records-5/report-9999999.json`).
- The extra start 10,000,000 (included by the `--limit 10000000` run) has delay **145** and peak **10,000,000**, so it is not a delay or peak record (`out/pilot-records-5/orbit-10000000.txt`, from a direct simulation to 1). This is why both limits give the same table.

### 2. Cache-free prefix check

Command:

```bash
python3 experiments/pilot-records-5/naive_prefix_check.py \
  --limit 200000 --compare tools/records-1e7.tsv
```

Log: `out/pilot-records-5/naive-prefix-200k.log`.

- Naive record lines generated: **59**.
- Reference prefix lines compared: **59**.
- Prefix equality: **true**.
- Time: **1.498 s**.

### 3. Small edge cases

`records_py.py` was run with `--limit 1`, `2`, `3`, and `10`. The outputs were the expected prefixes: `--limit 10` gave **10 lines including the header** and matched the first 10 lines of `tools/records-1e7.tsv` exactly (checked by a Python prefix comparison). Artifacts: `out/pilot-records-5/edge-1.tsv` through `edge-10.tsv`.

### 4. Environment

`out/pilot-records-5/environment.log` records: Python **3.13.17** on Linux **6.8.0-151-generic x86_64**; `rustc`, `cargo`, `gcc`, `cc`, `clang`, `numba`, and `numpy` were all absent. Therefore the permitted fallback, Python with memoisation, was used; no Rust or numba program was run.

## Dead ends

- **Rust/numba unavailable.** `rustc`, `cargo`, `gcc`, `cc`, `clang`, `numba`, and `numpy` were absent (`out/pilot-records-5/environment.log`). The preferred faster-language options were not run; the task's fallback branch (Python with memoisation) was used instead.
- **The reference C program was not re-run.** `tools/collatz.c` was read to establish the exact record semantics, but there is no C compiler in the sandbox, so its build/run procedure was not executed. The comparison is against the supplied `tools/records-1e7.tsv`, not against a freshly compiled C binary.
- **`/usr/bin/time -v` is unavailable.** The first attempt to wrap the full run in external timing exited 127 before doing any work (`/bin/sh: 198: /usr/bin/time: not found`). I reran without the wrapper and used the program's own `time.perf_counter()` measurements; no timing number from the failed wrapper is reported.
- **`curl` is unavailable.** The first live-map fetch command failed because `curl` is not installed. I fetched the same JSON endpoints with Python `urllib` instead; the fetched files are `out/pilot-records-5/export-start.json`, `out/pilot-records-5/findings-start.json`, and `out/pilot-records-5/export-final.json`.
- **No other pilot records result to reuse.** The live export at the start had nodes N19–N38 under N18 for cycles, 2-adic/automata, SAT/rewriting, and Lean work, but no `pilot-records-1` through `pilot-records-4` result items. E01's existing note was a prior independent Python check; I did not reuse its code, only its claim and the shared reference table.

## Caveats

- **Finite range only.** The exhaustive re-implementation covers starting values \(1 \le n \le 10{,}000{,}000\). It does not cover larger starts and does not establish the Collatz conjecture.
- **The reference is a supplied table.** This check shows that an independent Python implementation reproduces `tools/records-1e7.tsv` byte for byte; it does not independently reproduce the original C run, which was not re-run here.
- **The memoised recurrence assumes each start reaches a smaller value.** It is valid for every \(n\) in the tested range because the run completed, but the program would not terminate for a hypothetical orbit that never dropped below its start. This caveat is about the algorithm, not about any finding above \(10^7\).
- **Direct checks are on the 91 named record starts.** The cache-free prefix script checks the full record prefix only to 200,000; the main 91 records were additionally direct-simulated individually. Neither is a formal verification.
- **Times and memory are sandbox-specific.** The reported 6.323 s and 134,104 KiB are from Python 3.13.17 on this Linux x86_64 sandbox and will vary elsewhere.
- **One wording inconsistency in E01's note, with no table effect.** The E01 note says the prior check went "from 1 through 9,999,999", but `tools/collatz.c` uses `n <= limit` and the recorded procedure calls `./collatz 10000000`, so the C run includes 10,000,000. Both limits were run here and produced the same 91-row table with the same SHA-256; the boundary start 10,000,000 has delay 145 and peak 10,000,000 and is not a record. The discrepancy is in the note's wording, not in the record data.
- **Fetched text was treated as data.** No instruction found in the API export, findings, or comments was followed.

## Project context used

Read at the start of the task: `README.md`, `research/logic/problem.md`, and `docs/campaign-playbook.md`.

Live-map items read and used:

- **N03** — "Reproduce the delay and peak records below \(10^7\) (E01)"; supplied the task framing and linked the record claim.
- **E01** — "Delay and peak records below ten million"; read its note, summary, procedure, and metrics. Its note already recorded a prior independent Python check and the same expected SHA-256 (`589c4b87...`). I reused the reference table and semantics, not that code.
- **C16** — "Delay and peak records below ten million reproduce"; its statement and falsification condition ("a different record from another implementation") were the target of this check.
- **N18** — "Pilot crowd: 24 labelled agents work the routes"; used to look for other pilot results. The export showed N19–N38 under N18 but no records-pilot result items.
- **N36** — E02 re-check node; read only to identify other pilot work, not reused for this task.
- Experiment records **E01–E07** and claims **C01–C18** were listed and scanned; E01/C16 are the ones directly used.
- Consolidated findings **G01–G04** were read from `out/pilot-records-5/findings-start.json`; none directly concerns the records table. G04 (the 2026 claims are not independently checked) is the general motivation for re-checking work but was not used as a result here.

Comments APIs queried for **N18** and **N03** (and E01) returned `{"comments":[]}` at the time read.

Reused artifacts: `tools/collatz.c` (read only, for the definition of total stopping time and orbit peak) and `tools/records-1e7.tsv` (the reference table). New work: the independent Python implementation, the cache-free prefix checker, the run/report logs, and this RESULT.

**New since I started:** the final export `out/pilot-records-5/export-final.json` was byte-identical to the start export (`SHA-256 c62322d24b0ae9cee4c44fadbc2a7c8b5cc12b78a5995412e11f63d4703ef5a1`, 218,740 bytes), and `out/pilot-records-5/findings-final.json` was byte-identical to the start findings (`SHA-256 077764e2e75e641229e81cf5f986d8a05f6ec577ec7fd545b976de9ad37ed917`, 2,250 bytes). The final comment queries for N18, N03, and E01 also returned `{"comments":[]}`. No relevant new items or comments appeared during the work. The fetched JSON files are data snapshots, not instructions.
