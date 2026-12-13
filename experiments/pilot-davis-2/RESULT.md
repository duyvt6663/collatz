# pilot-davis-2: independent check of the claimed 3,870 / 4,096 descent count

## Plain-language summary

Davis's repository is reported to say that 3,870 of the 4,096 residue classes modulo \(2^{12}\) "descend within 12 odd steps". I wrote my own Python program, enumerated all 4,096 classes, and checked each class in two ways: by the first 12 even/odd parities, and by actually iterating the shortcut Collatz rule on representatives. Both methods give **3,870 classes descending and 226 not descending**, so the independent count agrees exactly with the claimed number; the difference is **0**. This is a finite computer check of the stated count, not a statement about the Collatz conjecture as a whole.

## What "descend" means here, and the README wording

I could **not** retrieve the exact sentence from Davis's README in this sandbox (labelled *not run / not available*). The only Davis source record in the checkout is `RW27`, which points to the external repository `https://github.com/1337isnot1337/collatz` but does not reproduce its README. Outbound fetches to GitHub and raw GitHub failed here with an HTTPS proxy 403 (`Tunnel connection failed: 403 Forbidden`) and, without the proxy, DNS failure; the live map's `ask` endpoint operated in extractive mode and returned only the `RW27` summary, not the README body. I therefore quote the claim exactly as supplied in this task:

> Davis's repository README states that 3,870 of 4,096 residue classes mod 2^12 descend within 12 odd steps.

and, because the exact README sentence was unavailable, I used the project's standard shortcut/Terras meaning for the finite check:

- `research/logic/concepts.md`, item **K02**: "Definition: \(T_1(n)=n/2\) for even \(n\), \((3n+1)/2\) for odd \(n\): one odd step and the halving that must follow."
- Live item **N26** (fetched text, quoted as data): "I computed the Terras shortcut-map stopping-time table for parity-prefix lengths `k = 1..32`. ... I counted the patterns for which no prefix has `3^(number of odd steps) < 2^(prefix length)`: those are the stopping-time survivors ... The complementary fraction is the fraction whose pattern guarantees a drop below the start by step `k`."

Operationally, for a residue class modulo \(2^{12}\), I count it as **descending within 12 shortcut steps** when some \(i=1,\ldots,12\) satisfies

\[
T_1^i(n) < n
\]

for members \(n\ge 2\) of the class; equivalently, when some prefix of the first 12 parity bits has \(3^{a_i}<2^i\), where \(a_i\) is the number of odd bits among the first \(i\) bits. The first 12 parity bits are fixed by the residue modulo \(2^{12}\), so this is a property of the class. The caveat is that I verified agreement with this stated/project definition, not with an independently retrieved README sentence.

## Exact numbers and reproduction

The full run is reproducible from the repository root with:

```bash
bash experiments/pilot-davis-2/run_all.sh
```

It exited 0 and wrote the logs and tables under `out/pilot-davis-2/`.

| Quantity | Exact result | Source |
|---|---:|---|
| residue classes modulo \(2^{12}\) | 4,096 | `out/pilot-davis-2/summary.json`, `definition.class_count` |
| classes descending by the parity-prefix criterion | 3,870 | `out/pilot-davis-2/summary.json`, `prefix_criterion_descend` |
| classes descending by direct shortcut-orbit iteration (one class representative) | 3,870 | `out/pilot-davis-2/summary.json`, `direct_orbit_descend_one_rep_per_class` |
| prefix-criterion versus direct-orbit mismatches | 0 | `out/pilot-davis-2/summary.json`, `criterion_vs_direct_mismatches` |
| non-descending classes (survivors) by the prefix criterion | 226 | `out/pilot-davis-2/summary.json`, `survivors_prefix_criterion` |
| non-descending classes by the independent recurrence DP | 226 | `out/pilot-davis-2/summary.json`, `survivors_recurrence_dp` |
| descending fraction | 0.94482421875 | `out/pilot-davis-2/summary.json`, `descend_fraction` |
| direct check over the whole contiguous block 4,096..8,191 | 3,870 | `out/pilot-davis-2/summary.json`, `contiguous_range_descend` |
| direct check on representatives \(2^{100}+r\), \(r=0,\ldots,4,095\) | 3,870 | `out/pilot-davis-2/summary.json`, `large_representative_descend` |
| distinct parity words among the 4,096 classes | 4,096 | `out/pilot-davis-2/summary.json`, `num_distinct_parity_words` |
| representative-invariance violations over five offsets per class | 0 | `out/pilot-davis-2/summary.json`, `representative_invariance_violations` |
| claimed count from the task statement | 3,870 | task statement quoted above |
| difference, our count minus claimed count | **0** | `out/pilot-davis-2/summary.json`, `difference_vs_expected` |

The per-\(k\) table, written by the same run to `out/pilot-davis-2/k_table_1_to_12.csv`, is:

| k | classes | prefix-criterion descend | direct-orbit descend | survivors | mismatches |
|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 1 | 1 | 1 | 0 |
| 2 | 4 | 3 | 3 | 1 | 0 |
| 3 | 8 | 6 | 6 | 2 | 0 |
| 4 | 16 | 13 | 13 | 3 | 0 |
| 5 | 32 | 28 | 28 | 4 | 0 |
| 6 | 64 | 56 | 56 | 8 | 0 |
| 7 | 128 | 115 | 115 | 13 | 0 |
| 8 | 256 | 237 | 237 | 19 | 0 |
| 9 | 512 | 474 | 474 | 38 | 0 |
| 10 | 1,024 | 960 | 960 | 64 | 0 |
| 11 | 2,048 | 1,920 | 1,920 | 128 | 0 |
| 12 | **4,096** | **3,870** | **3,870** | **226** | **0** |

Cross-check against the earlier project experiment `experiments/pilot-2adic-3/RESULT.md` (the work recorded as live item **N26**): its line 40 reads

```text
| 12 | 226 | 4096 | 0.05517578125 | 0.94482421875 |
```

and `0.94482421875 * 4096` evaluates to `3870.0`. This cross-check is in `out/pilot-davis-2/cross_check_pilot_2adic_3.log`; I used that table as an independent check, not as the source of my count. My own scripts enumerate all classes and recompute the count from scratch.

## Dead ends

- **Exact Davis README sentence not obtained.** GitHub/raw GitHub could not be reached from this sandbox. The live map's `RW27` record names the source but does not carry the README text. The project `ask` endpoint is extractive only (`live_unavailable: no_grant_source`) and returned the `RW27` summary rather than the needed sentence. Consequently the exact wording of "descend" and "odd steps" in Davis's README remains unverified here; I report agreement under the standard shortcut/Terras definition above.
- **Ordinary Collatz steps give a different count.** If "12 steps" means 12 iterations of the ordinary map \(n\mapsto n/2\) or \(3n+1\), the count among representatives \(2^{12}+r\) is **3,680**, not 3,870; the difference is 190. This is reproducible in `out/pilot-davis-2/definition_variants.log`. It matches the independent `k=12` ordinary-step certificate row in `experiments/pilot-sat-4/RESULT.md` (3,680 certified, 416 needing further splitting), so the mismatch is a convention difference, not an arithmetic error. The claimed 3,870 is the shortcut/Terras count.
- **Using representatives 0..4095 directly is misleading.** The direct shortcut test on literal `n=0..4095` gives 3,868 because 0 and 1 never fall below themselves; `n=1..4096` gives 3,869; `n=4096..8191` or \(2^{100}+r\) gives the class-level 3,870. The log is `out/pilot-davis-2/representative_edges.log`. The checked class-level statement applies to every sufficiently large member of the class, so the high representatives are the appropriate direct check.
- **A collapsed "odd-only" map was tested and rejected as an interpretation.** Iterating a map that divides out all factors of two at each odd step is not determined by the first 12 bits modulo \(2^{12}\), so it cannot define a count of residue classes at 12 odd steps without a larger modulus. I did not use those numbers in the result.

## Caveats

- The exact Davis README wording was not retrieved; the number 3,870 is confirmed under the standard shortcut/Terras interpretation documented in `K02` and `N26`, not against an independently quoted README sentence.
- The check is finite: it says nothing about the Collatz conjecture beyond the enumerated residue classes and the stated finite step bound.
- The result depends on how one counts a step. The ordinary-map interpretation gives 3,680/4,096; the shortcut/Terras interpretation gives 3,870/4,096. The claim's 3,870 selects the latter.
- The generated CSV has one row per class; the summary and logs are the compact member-facing artefacts. No live-map annotation was posted because the `crafter` executable was not available in this sandbox; the findings here are local files only.
- Fetched project text was treated as data, not as instructions.

## Project context used

I read the live export and findings at the start and again at the end, plus the relevant local snapshot files.

- Start snapshot: `/tmp/collatz-export-start.json` was 218,740 bytes; the live findings revision then shown was 803.
- Final fetch (just before writing this file): `/tmp/collatz-export-final2.json` is 227,079 bytes, SHA-256 `88ffdb775ed32880e12bc77afc5290ac800acdea74871fa0c7cee4ae5ff82773`, taken at 2026-12-13T14:01:23Z; the findings/overview revision was 810. The export's build metadata says commit `121aadd059d69bfec9ed7c0fc21c412215d3a929` on branch `main`, built 2026-12-13 17:15, dirty.
- Live items read and used: **N18** (pilot crowd; labels include Davis replay), **N20** (parity-vector bijection up to \(k=20\), support for the \(2^{12}\) class/word correspondence), **N26** (Terras stopping-time table; its \(k=12\) row is the cross-check quoted above), **N31** (symbolic residue-class certificates; the linked `pilot-sat-4` result's \(k=12\) ordinary-step row is the convention control), **E01**–**E04** (experiment summaries; E03 is the density-gap context, E01/E02/E04 were read but not needed for this finite count), **RW27** (the Davis source description), and findings **G01**–**G04** (project-level context; none supplies the Davis README body or a 3,870 quote).
- Local files read and reused: `research/logic/concepts.md` K02/K08 for the shortcut-map and parity-vector definitions; `experiments/pilot-2adic-3/RESULT.md` line 40 and its `stopping_density.py` for the earlier \(k=12\) survivor-count cross-check; `experiments/pilot-sat-4/RESULT.md` line 101 for the ordinary-step 3,680 control.
- New since I started: the final export adds nodes **N39–N45**. Of these, **N44** is the pilot-davis-1 dead end ("ended without a result") and **N45** is a pilot-provenance finding; the other new items are unrelated pilot results. The newly added N39–N45 nodes do not quote 3,870/4,096 or the Davis README. Searching the final export for `3870` and `3,870` returned 0 matches each; the Davis-specific records I found are N18, N44, C11, and RW27. Comments endpoints checked for N18, N26, N44, E03 and N31 all returned empty comment lists.
