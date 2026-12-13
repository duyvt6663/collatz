# W09 direction 2 — first reverse descents per basin

## Plain-language summary

We asked whether two simple arithmetic tests from earlier project work can tell which repeating loop a number eventually falls into. The ordinary Collatz rule has a known positive loop through 1. The mirror rule `3n-1` has three positive loops, through 1, 5, and 17. We applied the same tests, through depth 20, to a million starting numbers in each of the three mirror groups, and we also computed exactly which remainder classes pass the tests. The answer is no: the three mirror groups have survival rates and depth patterns that look statistically the same as one another and as the ordinary `3n+1` case, and a shared remainder class often contains numbers that end in all three mirror loops. Read group by group, this filter does not separate a second ending from no second ending. This is a no-go for this particular filter as an endpoint discriminator.

## Exact numbers and sources

All commands below were run from the repository root. Member-facing outputs are in `out/w09-mirror-descent/`; scripts are in `experiments/w09-mirror-descent/`. The full reproduction script is `experiments/w09-mirror-descent/reproduce.sh`.

Commands used:

```sh
python3 experiments/w09-mirror-descent/validate_filters.py
python3 experiments/w09-mirror-descent/forward_maps.py
python3 experiments/w09-mirror-descent/report_tables.py
python3 experiments/w09-mirror-descent/run_basin_census.py 1000000 20261213
python3 experiments/w09-mirror-descent/analyze_census.py
python3 experiments/w09-mirror-descent/probe_class_basins.py 10000 12 20261213
python3 experiments/w09-mirror-descent/exhaustive_binary_probe.py 12 20261213
python3 experiments/w09-mirror-descent/analyze_probe.py
python3 experiments/w09-mirror-descent/summarize_depth_z.py
python3 experiments/w09-mirror-descent/make_svg.py
```

### Reproduction and exact class-level counts

`out/w09-mirror-descent/validation.txt` (from `validate_filters.py`) records:

- `total checks run = 2190, failed = 0`.
- `2124` random exact-tree comparisons, all passed.
- The `3n-1` reverse depth map is the exact negation of the `3n+1` map modulo `3^14` at depths `8, 12, 16, 20`.
- The known `3n-1` cycles were verified exactly: minimum 1 with cycle `[1]`; minimum 5 with cycle `[5, 7, 10]`; minimum 17 with cycle `[17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34]`.

The same file records the exact W06/reviewer-B counts:

- Binary depth-20 survivors: `27328` of `2^19 = 524288` odd residue classes, i.e. `27328/524288 = 0.052124023437500`. Over all `2^20` classes this is `27328/1048576 = 0.026062011718750`.
- Ternary depth-20 survivors: `1678710` of `3^14 = 4782969` classes. Among classes coprime to 3 the denominator is `3188646`, so the rate is `1678710/3188646 = 0.526464838053519`. Over all classes the rate is `1678710/4782969 = 559570/1594323 = 0.350976558702346`.
- First-crossing reverse words: `3331`.
- The CRT product of the two independent eligible-class rates is `119468195/4353564672 = 0.027441465557721`; this is the exact expected combined-survivor rate under the uniform-eligible-class model.

These values are also in `out/w09-mirror-descent/expected_rates.txt` and `out/w09-mirror-descent/basin_census.log`, produced by `report_tables.py` and `run_basin_census.py`.

Exact depth-20 class profiles from `out/w09-mirror-descent/filter_depth_classes.tsv` and `expected_rates.txt` (produced by `report_tables.py`):

- Binary forward filter, first-descent depth : class count over the `524288` odd classes: `2:262144, 4:65536, 5:65536, 7:24576, 8:28672, 10:12288, 12:7680, 13:10880, 15:5536, 16:7616, 18:3844, 20:2652, alive:27328`. The same profile holds for both signs.
- Ternary reverse filter, first-descent depth : class count over the `4782969` classes: `1:1062882, 3:354294, 6:39366, 9:13122, 11:20406, 14:8400, 17:4302, 19:7164, alive:1678710`; ineligible multiples of 3: `1594323`. The same profile holds for both signs.
- `out/w09-mirror-descent/forward_class_set_comparison.tsv` (from `forward_maps.py`) shows that although the binary depth counts are identical for signs `+1` and `-1`, the actual class sets are disjoint: intersection `0` at every listed depth and at the survivor set; survivor union `54656`.

The full exact membership maps are:

- `out/w09-mirror-descent/reverse_depth_map_plus.bin` and `reverse_depth_map_minus.bin` (each `4782969` bytes; byte per residue modulo `3^14`; depth, `255` for no descent through depth 20, `0` for multiples of 3). See `reverse_depth_map_README.txt`.
- `out/w09-mirror-descent/forward_depth_map_plus.bin` and `forward_depth_map_minus.bin` (each `524288` bytes; byte per odd residue modulo `2^20`; depth or `255`). See `forward_depth_map_README.txt`.

`out/w09-mirror-descent/cycle_minima_filters.tsv` (from `validate_filters.py`) records that the `3n-1` minima `1, 5, 17` and the `3n+1` minimum `1` all have no forward descent and no reverse descent through depth 20 or depth 40. So the filters do not flag cycle minima; all of them pass.

### Basin-by-basin census

`run_basin_census.py 1000000 20261213` sampled `1000000` eligible starts per sign from `[2^71, 2^72)`, conditioned on being odd and not divisible by 3. For `3n-1`, basin is the cycle minimum reached (`1`, `5`, or `17`); for `3n+1` only the basin `1` was observed. The census totals for `3n-1` are exactly `326279 + 324968 + 348753 = 1000000`.

From `out/w09-mirror-descent/basin_census.tsv` (also printed in `basin_census_1m_stdout.txt`):

| Map | Basin | n | Forward survivors | Reverse survivors | Both survivors | Both rate |
|---|---:|---:|---:|---:|---:|---:|
| `3n+1` | 1 | 1,000,000 | 51,836 | 526,688 | 27,413 | `27413/1000000 = 0.027413000000` |
| `3n-1` | 1 | 326,279 | 17,102 | 171,500 | 9,034 | `9034/326279 = 0.027687960304` |
| `3n-1` | 5 | 324,968 | 17,032 | 171,258 | 9,066 | `9066/324968 = 0.027898131508` |
| `3n-1` | 17 | 348,753 | 18,172 | 183,850 | 9,643 | `9643/348753 = 0.027649941363` |

The empirical forward rates are `0.051836000000`, `0.052415264237`, `0.052411314345`, and `0.052105644969`; the empirical reverse rates are `0.526688000000`, `0.525623775971`, `0.526999581497`, and `0.527163924038`, in the same row order. These are close to the exact global class-level benchmarks `0.052124023437500` and `0.526464838053519`.

Wilson 95% intervals for the combined-survivor rates (from `basin_census.tsv`):

- `3n+1` basin 1: `[0.027094780946, 0.027734849887]`.
- `3n-1` basin 1: `[0.027130505369, 0.028256536677]`.
- `3n-1` basin 5: `[0.027337486228, 0.028469938124]`.
- `3n-1` basin 17: `[0.027110936067, 0.028199352265]`.

The homogeneity chi-square tests in `out/w09-mirror-descent/homogeneity_tests.tsv` (from `analyze_census.py`) give:

- Reverse depth across `3n-1` basins 1, 5, 17: `chi2 = 19.770424447`, `df = 16`, `p = 0.230739097`.
- Forward depth across `3n-1` basins 1, 5, 17: `chi2 = 16.927669535`, `df = 24`, `p = 0.851730492`.
- Reverse depth across all four runs (`3n-1` basins 1/5/17 and `3n+1` basin 1): `chi2 = 24.398151383`, `df = 24`, `p = 0.439028524`.
- Forward depth across all four runs: `chi2 = 37.607177228`, `df = 36`, `p = 0.395488018`.
- `3n-1` basin 1 vs `3n+1` basin 1: reverse `p = 0.407307141`; forward `p = 0.456351459`.
- `3n-1` basin 1 vs basin 5: reverse `p = 0.395892780`; forward `p = 0.863196854`.
- `3n-1` basin 1 vs basin 17: reverse `p = 0.306393061`; forward `p = 0.870468731`.
- `3n-1` basin 5 vs basin 17: reverse `p = 0.152678876`; forward `p = 0.477730698`.

Filter-status independence tests (binary outcome by ternary outcome within each run) give `p = 0.481128691` (`3n-1` basin 1), `p = 0.155259795` (basin 5), `p = 0.333436164` (basin 17), and `p = 0.313344198` (`3n+1` basin 1); these are also in `homogeneity_tests.tsv`. There is no evidence of a binary/ternary interaction in these samples.

Pairwise combined-survivor rate comparisons are in `out/w09-mirror-descent/pairwise_rates.tsv` (from `analyze_census.py`):

| Comparison | z | two-sided p |
|---|---:|---:|
| `3n-1` b1 vs b5 | -0.515901 | 0.605923651 |
| `3n-1` b1 vs b17 | +0.095166 | 0.924182746 |
| `3n-1` b5 vs b17 | +0.619423 | 0.535637560 |
| `3n-1` b1 vs `3n+1` b1 | +0.832176 | 0.405309854 |
| `3n-1` b5 vs `3n+1` b1 | +1.461960 | 0.143752138 |
| `3n-1` b17 vs `3n+1` b1 | +0.735603 | 0.461972522 |

The per-depth observed-versus-exact scan is in `out/w09-mirror-descent/basin_depth_counts.tsv`; the summary in `out/w09-mirror-descent/depth_z_summary.txt` (from `summarize_depth_z.py`) reports `88` tests, `max_abs_z = 2.164117`, `3` tests with `|z| > 2`, `0` with `|z| > 2.5`, and `0` with `|z| > 3`. The Bonferroni threshold for 88 two-sided tests at `alpha = 0.05` is approximately `3.446365`. The three larger values are basin 5 binary depth 5 (`z = +2.164117`), basin 1 ternary depth 17 (`z = -2.155937`), and `3n+1` basin 1 binary depth 13 (`z = +2.076752`); none survives multiple-comparison correction and they point in mixed directions.

### Residue classes and basin composition

The exact residue-class sets that survive the filters are not basin-pure. `out/w09-mirror-descent/class_basin_probe.tsv` (from `probe_class_basins.py 10000 12 20261213`) samples `10000` survivor classes for each of the binary, ternary, and combined filters, with `12` eligible representatives per class (`120000` reps per filter family). Results:

- Binary: `10000/10000` classes mixed; `0` all-same; distinct-basin histogram `{2:236, 3:9764}`; representative basin counts `{1:39295, 5:38846, 17:41859}`.
- Ternary: `10000/10000` mixed; `0` all-same; `{2:250, 3:9750}`; basin counts `{1:39171, 5:39044, 17:41785}`.
- Combined: `10000/10000` mixed; `0` all-same; `{2:227, 3:9773}`; basin counts `{1:39050, 5:39371, 17:41579}`.
- Filter mismatch reps: `0`; unknown basins: `0`, in every family.

`out/w09-mirror-descent/exhaustive_binary_probe.tsv` (from `exhaustive_binary_probe.py 12 20261213`) covers all `27328` binary survivor classes with `327936` eligible reps: all `27328` classes are mixed, `0` are all-same, the minimum number of distinct basins per class is `2`, the distinct-basin histogram is `{2:632, 3:26696}`, and representative basin counts are `{1:107571, 5:106713, 17:113652}`. Again there are no filter mismatches and no unknown basins.

`out/w09-mirror-descent/probe_basin_composition.tsv` (from `analyze_probe.py`) compares the sampled basin composition with the global `3n-1` census proportions: binary `chi2 = 1.091518285`, `df = 2`, `p = 0.579401768`; ternary `chi2 = 0.168605476`, `df = 2`, `p = 0.919152952`; combined `chi2 = 5.636051300`, `df = 2`, `p = 0.059723742`; all-three homogeneity `chi2 = 5.371652765`, `df = 4`, `p = 0.251243767`. The combined `p = 0.059723742` is the closest value to conventional significance, but it is not below 0.05 and is not reproduced by the binary or ternary families or by the all-three test.

`out/w09-mirror-descent/survivor_rates.svg` (from `make_svg.py`) is a descriptive bar chart of the combined-survivor rates and Wilson intervals in `basin_summary.tsv`; it is not used for any inference.

## Dead ends

- **Reading the basin off the residue class.** I tried to use the filter residue classes themselves to identify a basin. Every one of the `27328` binary survivor classes sampled with 12 eligible representatives was mixed, and all `10000` sampled ternary and combined survivor classes were mixed. A residue class alone does not identify an endpoint.
- **Looking for one separating depth.** I scanned all 88 per-depth observed-versus-exact tests. Only three had `|z| > 2`, none had `|z| > 2.5`, and none came close to the 88-test Bonferroni threshold of about `3.446365`. Cherry-picking any one of those three would not be a defensible separation.
- **Using cycle minima as a positive control.** The forward and reverse filters do not flag any cycle minimum: `1, 5, 17` under `3n-1` and `1` under `3n+1` all have no descent through depth 20 or 40 and all “pass” the filters. This is consistent with the filters being endpoint-blind, but it means they cannot supply a positive basin marker.
- **Hoping the mirror sign gives different filter counts.** The exact ternary reverse map for `3n-1` is the exact negation of the `3n+1` map, and the binary forward class counts are identical between signs. The binary survivor sets are actually disjoint between the two signs, but their sizes and depth profiles are identical, so class-set disjointness alone does not produce a basin signal.
- **Trying to make the probe faster with more representatives.** A `10000`-class by `20`-representative exploratory run exceeded the 30-second command window and was not used; the reported probe uses `10000` classes by `12` representatives. The exhaustive binary probe uses all `27328` binary survivor classes.
- **Project tooling.** The `crafter` executable is not installed in this sandbox, so I could not use the project's map/note interface. All work was done with the local repository scripts and the files listed here.

## Caveats

- The experiment is at depth `20` (with a depth-`40` check only for cycle minima). It does not establish anything about behavior past depth `20`, and it is not a statement about the Collatz conjecture or about any possible non-terminating orbit.
- The exact class-level counts and maps are exact for the stated residue moduli. The per-basin survivor rates, by contrast, are estimates from `1000000` eligible sampled starts per sign. They are not exact densities over all integers, because basin membership is not a finite residue-class property.
- The samples were drawn from the window `[2^71, 2^72)` and conditioned on being odd and not divisible by 3, matching the W06 exactness setup. Results outside that window are not tested here.
- The chi-square and pairwise z tests are asymptotic and assume independent samples. The bin composition probes use 12 representatives per class; those representatives are not independent within a class, so the probe p-values are descriptive, not rigorous class-level tests. The per-depth scan is the only place where an explicit multiple-comparison threshold is reported.
- The `3n-1` classifier treats the three cycles named in the task, through `1`, `5`, and `17`, as the possible positive-cycle endpoints. No unresolved basin occurred in the reported census (the code raises on an unresolved basin), but I did not exhaustively classify every positive integer and cannot rule out an unobserved cycle.
- The combined filter composition probe has `p = 0.059723742` against the global basin proportions. This is above 0.05, is based on non-independent representatives, and is not supported by the other two filter families or the all-three test, so it is not treated as evidence of a difference.
- The conclusion is a no-go for this particular binary/ternary filter read basin by basin at depth 20. It is not a no-go for every possible arithmetic test or every possible use of these filters.

## Project context used

- Read `README.md` and `docs/campaign-playbook.md` for the project's working rules and experiment conventions.
- Read `experiments/reviews/review-W06-E06.md` first, and used `experiments/reviews/w06-recount/` as the reference implementation of the W06 binary and ternary filters, including the depth-20 counts `27328` binary survivors and `1678710` ternary survivors.
- Used the W09 background supplied in the task: the three referees found the distributional arguments sign-blind; under `n -> -n`, the `3n+1` rule becomes `3n-1`, whose positive cycles through `1`, `5`, and `17` make it a natural endpoint control. The exact negation relation between the reverse maps is one concrete form of that sign blindness.
- No external web content was needed or used; all computations and checks are local and reproducible with `experiments/w09-mirror-descent/reproduce.sh`.
