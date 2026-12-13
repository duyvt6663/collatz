# Pilot cycles 4: cycles of the `3x+k` shortcut maps

## Plain summary

I ran 33 simple number rules of the form "if the number is even, halve it; if it is odd, compute `(3n+k)/2`", using every odd `k` from 1 to 99 that is not divisible by 3. For every starting number below one million I followed the rule until it repeated a value, and recorded every loop that appeared. Across all 33 rules I found 180 loops. The ordinary `3x+1` rule (`k=1`) had exactly one loop in this range: `1 -> 2 -> 1`. Every one of the other 32 rules had at least one additional loop, and `k=65` had 16 loops in total. So the standard `3x+1` map is a clear outlier in this small experiment, but that is expected from the already-known much larger checked range and it does not say anything about numbers beyond the range searched.

## What was run

The maps are the shortcut maps

`T_k(n) = n/2` if `n` is even, and `T_k(n) = (3n+k)/2` if `n` is odd.

The search used odd `k` in `1..99` with `k % 3 != 0` and every starting value `1 <= n < 1,000,000`. A cycle was counted when a followed path first revisited a value from the same path. The search keeps a global record of already-visited values, so each reached value is processed at most once; every start either was already on a recorded path or was followed to a repeat. No path hit the `10,000,000`-node safety cap.

Reproduction commands, all run from `experiments/pilot-cycles-4/`:

```bash
python3 find_cycles.py        # writes out/search_log.txt, out/cycles*.csv, out/results.json
python3 verify_cycles.py      # writes out/verification_log.txt
python3 analyze_results.py    # writes out/analysis.txt and out/cycle_counts.svg
```

## Exact results

All exact numbers below are produced by the named command or file; the current run's metadata is in `out/search_log.txt` and `out/results.json`.

- `33` values of `k` were tested: `1,5,7,11,13,17,19,23,25,29,31,35,37,41,43,47,49,53,55,59,61,65,67,71,73,77,79,83,85,89,91,95,97`. Source: `out/search_log.txt` line `k_values=...`; `out/analysis.txt` line `k_values_tested=33`.
- `32,999,967` start values were scanned (`999,999` per `k`). Source: `out/analysis.txt` line `total_start_values_scanned=32999967`.
- `52,483,447` distinct reached values were visited in total, and the final run took `26.591929` seconds. Source: `out/analysis.txt` lines `sum_states_visited=52483447` and `sum_elapsed_seconds=26.591929`.
- `180` cycles were found in total. Source: `out/analysis.txt` line `total_cycles=180`; `out/cycles.csv` has 180 data rows.
- `33` of the cycles are the always-present `(k, 2k)` cycle, and `147` cycles are extra cycles beyond that one. Source: `out/analysis.txt` lines `trivial_(k,2k)_cycles=33` and `extra_cycles_beyond_(k,2k)=147`.
- For `k=1`, there is exactly one cycle: `1 -> 2 -> 1`, with smallest element `1` and period `2`. Source: `out/analysis.txt` section `k=1`; `out/cycles_full.csv` row `1,1,1,2,2,1,1,1 2`.
- For the other 32 values of `k`, there are `179` cycles total, with mean `5.593750`, median `4`, minimum `2`, and maximum `16` cycles per `k`. Source: `out/analysis.txt` section `other_k_values`.
- The largest cycle count is `16`, for `k=65`. Source: `out/analysis.txt` line `max_cycles_k=65 max_cycles=16`.
- The longest period found is `100`, for `k=85` at smallest element `7`; the largest cycle element found is `3,415,660`, for `k=29` at smallest element `3811`. Source: `out/analysis.txt` lines `max_period_cycle=...` and `largest_cycle_element=...`.
- All 180 cycle minima are below `10,000`; the largest minimum is `7,055` (`k=29`). Source: `out/analysis.txt` lines `all_cycle_minima_below_10000=True` and `largest_cycle_minimum=...`.
- Two cycles contain an element at least `10^6` although their starting value is below `10^6`: `k=29`, min `3811`, max `3,415,660`; and `k=29`, min `7055`, max `1,577,104`. Source: `out/analysis.txt` lines under `cycles_with_max_element_ge_limit=2`.
- The independent re-search reproduced the same cycle minima for all `33` values of `k` and concluded `INDEPENDENT_RECHECK=OK k=33 total_cycles=180 seconds=27.571`. Source: `out/verification_log.txt`; every listed cycle was also rebuilt directly from its smallest element by the same command.

### Number of cycles and smallest elements per `k`

Generated from `out/summary_by_k.csv`; the same table is stored in `out/summary_by_k.md`.

| k | number of cycles | smallest element of each cycle |
|---:|---:|---|
| 1 | 1 | 1 |
| 5 | 6 | 1, 5, 19, 23, 187, 347 |
| 7 | 2 | 5, 7 |
| 11 | 3 | 1, 11, 13 |
| 13 | 10 | 1, 13, 131, 211, 227, 251, 259, 283, 287, 319 |
| 17 | 3 | 1, 17, 23 |
| 19 | 2 | 5, 19 |
| 23 | 4 | 5, 7, 23, 41 |
| 25 | 8 | 5, 7, 17, 25, 95, 115, 935, 1735 |
| 29 | 5 | 1, 11, 29, 3811*, 7055* |
| 31 | 2 | 13, 31 |
| 35 | 9 | 7, 13, 17, 25, 35, 133, 161, 1309, 2429 |
| 37 | 4 | 19, 23, 29, 37 |
| 41 | 2 | 1, 41 |
| 43 | 2 | 1, 43 |
| 47 | 8 | 5, 25, 47, 65, 73, 85, 89, 101 |
| 49 | 3 | 25, 35, 49 |
| 53 | 2 | 53, 103 |
| 55 | 11 | 1, 5, 7, 11, 41, 55, 65, 209, 253, 2057, 3817 |
| 59 | 8 | 1, 59, 133, 149, 181, 185, 217, 221 |
| 61 | 3 | 1, 61, 235 |
| 65 | 16 | 5, 13, 19, 65, 247, 299, 655, 1055, 1135, 1255, 1295, 1415, 1435, 1595, 2431, 4511 |
| 67 | 2 | 17, 67 |
| 71 | 8 | 29, 31, 71, 2585, 2809, 3985, 4121, 4409 |
| 73 | 4 | 5, 19, 47, 73 |
| 77 | 5 | 1, 7, 55, 77, 91 |
| 79 | 5 | 1, 7, 79, 233, 265 |
| 83 | 4 | 65, 83, 109, 157 |
| 85 | 9 | 5, 7, 17, 85, 115, 323, 391, 3179, 5899 |
| 89 | 2 | 17, 89 |
| 91 | 14 | 1, 7, 25, 59, 65, 91, 917, 1477, 1589, 1757, 1813, 1981, 2009, 2233 |
| 95 | 10 | 1, 17, 19, 23, 25, 95, 361, 437, 3553, 6593 |
| 97 | 3 | 1, 13, 97 |

`*` marks the two `k=29` cycles whose maximum element is at least `10^6` even though their starting values are below the bound.

## Is `3x+1` having only one cycle here notable?

It is notable as a contrast inside this 33-map sample, but it is not surprising and it is not new evidence for the standard Collatz question.

- Every map in this family automatically has the two-value cycle `k -> 2k -> k`; for `k=1` that is exactly `1 -> 2 -> 1`. The interesting comparison is therefore the number of **extra** cycles beyond this built-in one.
- `k=1` is the only one of the 33 maps with no extra cycle in the searched range. All 32 other maps had at least one extra cycle, with `147` extra cycles in total and up to `16` cycles for `k=65`. That is a real outlier in this finite experiment.
- It is expected from known work recorded in `research/logic/problem.md` (O01: every `n` below about `2^71` reaches 1 in the standard map; O04: cycle bounds under that verification range). Our `< 10^6` search is a much smaller reproduction of that already-known regime, not a new independent constraint.
- As a filter for claimed methods: an argument that applied unchanged to every admissible `k` and concluded "there is only one cycle" would fail on the other maps, for example `k=5` already has six cycles in this range. A valid method must use something specific to `k=1`, not just generic Collatz-style reasoning.
- Conversely, the extra cycles in other `3x+k` maps do not say that the standard Collatz conjecture is false. They say that cycle behaviour is not stable across this family.

The finite search does not show that `T_1` has exactly one cycle globally; it only reproduces the fact that only the trivial shortcut cycle is reachable from starts below `10^6`.

## Dead ends

- A C implementation was attempted first for speed, but this environment has no working `cc`, `gcc`, or `clang`; `apt-get update` also failed with permission denied (`E: List directory /var/lib/apt/lists/partial is missing`). The result was therefore computed in pure Python. This is an environment limitation, not a mathematical dead end.
- A first foreground exploratory all-`k` run exceeded the 30-second command limit before finishing and was not used as a result. The final run was launched in the background, logged in `out/search_log.txt`, and exited with `exit_code: 0`.
- Parity-word enumeration (`n = k*B/(2^p - 3^a)` for a binary parity pattern) was considered as a shortcut, but it was **not run**: without a proven period bound or a complete finite enumeration of parity patterns, it would not by itself cover all cycles in the requested search range.
- A stricter definition that requires every element of a cycle to be below `10^6` was not used. Under that alternative definition the total would be `178`, and only `k=29` would change (from `5` to `3` cycles), because two `k=29` cycles leave the start range. The table follows the requested "starting values below `10^6`" definition.

## Caveats

- This is a finite computational search over starting values `1 <= n < 10^6` and odd `k <= 99` not divisible by 3. It does not prove anything about cycles with all elements above the bound, about other `k`, or about divergent orbits.
- The shortcut map is not the same as the non-shortcut `3n+1` map for cycle bookkeeping: `1 -> 2 -> 1` here corresponds to `1 -> 4 -> 2 -> 1` in the non-shortcut map.
- The two cycles marked `*` show that "starting value below the bound" does not mean "every cycle element below the bound." If the intended definition was stricter, use the adjusted `k=29` count of `3`.
- Every start in this run is reported as reaching a recorded cycle, with no safety-cap hits, but this remains an empirical statement about the software and the searched finite range. The independent script in `verify_cycles.py` uses different bookkeeping and reproduced the same minima; it is not a formal proof.
- The chart `out/cycle_counts.svg` is an informal visual summary generated with Python's standard library; no plotting library was available.
