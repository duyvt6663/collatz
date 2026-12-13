# W09 analysis: 2-adic / 3-adic minima digits and pre-minimum parity words

Generated 2026-12-13T16:41:09.586601+00:00 from `out/`.

## Run

- Starts: `1 <= n < 10000000` (9,999,999 starts), exact BigInt arithmetic.
- Plus-map basin totals: all 9,999,999 starts have orbit minimum 1.
- Minus-map minima: 1, 5 and 17; the exact basin counts are in `min_counts.csv`.

## Orbit minimum m

| population | exact minima (m:count) |
|---|---|
| plus|1 | 1:9,999,999 |
| minus|1 | 1:3,273,791 |
| minus|5 | 5:3,244,985 |
| minus|17 | 17:3,481,223 |

Because the plus map always reaches 1 and each minus basin's orbit minimum is its cycle minimum, every `(m mod 2^a, m mod 3^b)` table is just a relabelling of these fixed minima. `m_residue_joint.csv` gives the exact tables for a in [1, 2, 3, 4, 5, 6, 8, 10, 12, 16] and b in [1, 2, 3, 4, 5, 6].

## First-hit step

| population | starts | mean | median | p95 | max | mode |
|---|---:|---:|---:|---:|---:|---:|
| plus|1 | 9,999,999 | 103.7279 | 100 | 172 | 429 | 82 |
| minus|1 | 3,273,791 | 83.6338 | 78 | 142 | 349 | 77 |
| minus|5 | 3,244,985 | 82.7256 | 76 | 146 | 355 | 73 |
| minus|17 | 3,481,223 | 86.9681 | 82 | 150 | 429 | 65 |

Exact histograms are in `step_hist.csv` / `min_step_counts.csv`.

### Finite support of first-hit step values

Exact observed support is compared in `step_support_comparison.csv`. These are finite-range, sparse-tail facts; the full exact lists are in the CSV.

| group A | group B | observed steps A | observed steps B | only-A steps | only-B steps | max A | max B |
|---|---|---:|---:|---:|---:|---:|---:|
| plus|1 | minus|1 | 385 | 331 | 54 | 0 | 429 | 349 |
| plus|1 | minus|5 | 385 | 331 | 54 | 0 | 429 | 355 |
| plus|1 | minus|17 | 385 | 375 | 18 | 8 | 429 | 429 |
| minus|1 | minus|5 | 331 | 331 | 16 | 16 | 349 | 355 |
| minus|1 | minus|17 | 331 | 375 | 5 | 49 | 349 | 429 |
| minus|5 | minus|17 | 331 | 375 | 4 | 48 | 355 | 429 |

## 16-bit pre-minimum parity words

A word records the parity (odd=1, even=0) of the 16 states immediately before the first visit to the orbit minimum, oldest to newest. The final bit is necessarily 0 because the immediate predecessor of the odd cycle minimum is even.

| population | first step <16 (no word) | 16-bit-word starts | distinct observed words | structurally valid words | observed = structural? |
|---|---:|---:|---:|---:|---|
| plus|1 | 206 | 9,999,793 | 68 | 68 | True |
| minus|1 | 178 | 3,273,613 | 57 | 57 | True |
| minus|5 | 306 | 3,244,679 | 107 | 107 | True |
| minus|17 | 471 | 3,480,752 | 159 | 159 | True |

Every observed word is one of the words obtained by walking the exact backward predecessor tree from the relevant minimum while keeping all 16 pre-minimum states strictly above that minimum, and conversely every such structurally valid word was observed in this finite range. Thus the support difference is not an artefact of the 10^7 cutoff.

### Forced last-two-bit feature

| population | target min | last bits `10` | proportion (Wilson 95% CI) | last bits `00` |
|---|---:|---:|---|---:|
| plus|1 | 1 | 0 | 0.000000 [0.000000, 0.000000] | 9,999,793 |
| minus|1 | 1 | 0 | 0.000000 [0.000000, 0.000001] | 3,273,613 |
| minus|5 | 5 | 2,682,570 | 0.826760 [0.826348, 0.827171] | 562,109 |
| minus|17 | 17 | 456,778 | 0.131230 [0.130875, 0.131585] | 3,023,974 |

The last bit is always 0 because the immediate predecessor of an odd cycle minimum m is 2m, which is even. The penultimate bit is 1 exactly when the state before 2m can be the odd backward preimage `(4m+1)/3` under 3n-1 (or `(4m-1)/3` under 3n+1). For m=5 and m=17 under 3n-1 these are 7 and 23, both strictly above m, so `10` occurs. For m=1 under 3n-1, `(4*1+1)/3` is not an integer. For m=1 under 3n+1, `(4*1-1)/3 = 1`, which equals m and is therefore excluded from a first-visit word whose pre-minimum states must all be strictly above m. This is forced by the cycle geometry, not an extra empirical phenomenon.

## Chi-square-style comparisons

These are Pearson homogeneity tests on finite, exhaustive ranges. The p-values use the usual multinomial/chi-square approximation and are descriptive; because the range is exhaustive and some full-word cells are sparse, effect size (Cramer's V) and the exact support comparison are more informative than p-values. `categories_with_expected_lt_5` and `min_expected_count` record where the approximation is weak.

| test | feature | categories | n | chi-square | df | p | Cramer's V | min expected |
|---|---|---:|---:|---:|---:|---|---:|---:|
| plus1_vs_minus1_full16 | full 16-bit parity word | 124 | 13,273,406 | 13271818.936 | 123 | 0 (<1e-300) | 0.99994 | 2.220 |
| plus1_vs_minus5_full16 | full 16-bit parity word | 167 | 13,244,472 | 13241128.205 | 166 | 0 (<1e-300) | 0.99987 | 2.205 |
| plus1_vs_minus17_full16 | full 16-bit parity word | 205 | 13,480,545 | 13468158.690 | 204 | 0 (<1e-300) | 0.99954 | 1.807 |
| minus1_vs_minus5_full16 | full 16-bit parity word | 163 | 6,518,292 | 6516933.680 | 162 | 0 (<1e-300) | 0.99990 | 3.484 |
| minus1_vs_minus17_full16 | full 16-bit parity word | 215 | 6,754,365 | 6754273.910 | 214 | 0 (<1e-300) | 0.99999 | 2.423 |
| minus5_vs_minus17_full16 | full 16-bit parity word | 257 | 6,725,431 | 6723021.932 | 256 | 0 (<1e-300) | 0.99982 | 3.377 |
| minus_basins_full16 | full 16-bit parity word | 313 | 9,999,044 | 19992436.004 | 624 | 0 (<1e-300) | 0.99986 | 2.271 |
| plus1_vs_all_minus_full16 | full 16-bit parity word | 359 | 19,998,837 | 19987471.295 | 358 | 0 (<1e-300) | 0.99972 | 3.500 |
| minus_basins_suffix2 | last 2 parity bits | 2 | 9,999,044 | 5999041.112 | 2 | 0 (<1e-300) | 0.54770 | 1018715.042 |
| plus1_vs_minus1_suffix2 | last 2 parity bits | 1 | 13,273,406 | 0.000 | 0 | nan | 0.00000 | 3273613.000 |
| plus1_vs_minus5_suffix2 | last 2 parity bits | 2 | 13,244,472 | 10367232.814 | 1 | 0 (<1e-300) | 0.88474 | 657185.771 |
| plus1_vs_minus17_suffix2 | last 2 parity bits | 2 | 13,480,545 | 1358294.493 | 1 | 0 (<1e-300) | 0.31743 | 117942.630 |
| plus1_vs_all_minus_suffix2 | last 2 parity bits | 2 | 19,998,837 | 3724194.242 | 1 | 0 (<1e-300) | 0.43153 | 1569615.212 |
| all_groups_suffix2 | last 2 parity bits | 2 | 19,998,837 | 13488352.794 | 3 | 0 (<1e-300) | 0.47415 | 509338.444 |
| minus_basins_suffix4 | last 4 parity bits | 5 | 9,999,044 | 16221240.369 | 8 | 0 (<1e-300) | 0.90063 | 2.920 |
| plus1_vs_minus1_suffix4 | last 4 parity bits | 3 | 13,273,406 | 10464708.187 | 2 | 0 (<1e-300) | 0.88792 | 2.220 |
| plus1_vs_minus5_suffix4 | last 4 parity bits | 3 | 13,244,472 | 11649521.430 | 2 | 0 (<1e-300) | 0.93786 | 289800.706 |
| plus1_vs_minus17_suffix4 | last 4 parity bits | 4 | 13,480,545 | 1497722.493 | 3 | 0 (<1e-300) | 0.33332 | 32842.718 |
| plus1_vs_all_minus_suffix4 | last 4 parity bits | 5 | 19,998,837 | 8762095.746 | 4 | 0 (<1e-300) | 0.66191 | 4.500 |
| all_groups_suffix4 | last 4 parity bits | 5 | 19,998,837 | 31333320.293 | 12 | 0 (<1e-300) | 0.72267 | 1.460 |
| minus_basins_word_weight | number of odd bits among the 16 | 9 | 9,999,044 | 6088260.933 | 16 | 0 (<1e-300) | 0.55176 | 820.982 |
| plus1_vs_minus1_word_weight | number of odd bits among the 16 | 8 | 13,273,406 | 2677328.401 | 7 | 0 (<1e-300) | 0.44912 | 603.009 |
| plus1_vs_minus5_word_weight | number of odd bits among the 16 | 8 | 13,244,472 | 2301599.012 | 7 | 0 (<1e-300) | 0.41687 | 183.248 |
| plus1_vs_minus17_word_weight | number of odd bits among the 16 | 9 | 13,480,545 | 7400558.941 | 8 | 0 (<1e-300) | 0.74093 | 94.503 |
| plus1_vs_all_minus_word_weight | number of odd bits among the 16 | 9 | 19,998,837 | 4657806.431 | 8 | 0 (<1e-300) | 0.48260 | 1436.446 |
| all_groups_word_weight | number of odd bits among the 16 | 9 | 19,998,837 | 13984483.983 | 24 | 0 (<1e-300) | 0.48279 | 466.125 |
| plus1_vs_minus1_steps | binned first-hit step | 13 | 13,273,790 | 780323.298 | 12 | 0 (<1e-300) | 0.24246 | 275.739 |
| plus1_vs_all_minus_steps | binned first-hit step | 13 | 19,999,998 | 1459958.963 | 12 | 0 (<1e-300) | 0.27018 | 737.000 |
| minus_basins_steps | binned first-hit step | 13 | 9,999,999 | 79952.802 | 24 | 0 (<1e-300) | 0.06323 | 135.316 |
| all_groups_steps | binned first-hit step | 13 | 19,999,998 | 1534328.008 | 36 | 0 (<1e-300) | 0.15991 | 239.155 |

## Top word-level differences

Each row in `top_word_differences.csv` is an exact word count with a Wald 95% interval for the difference of proportions. Words that occur in one group and not another have a support difference, not a sampling estimate; those are the extreme rows.

| comparison | word | count A | prop A | count B | prop B | difference [95% CI] |
|---|---|---:|---:|---:|---:|---|
| plus|1 vs minus|5 | 0010011100001000 | 4,118,124 | 0.411821 | 0 | 0.000000 | +0.411821 [+0.411516, +0.412126] |
| plus|1 vs minus|5 | 0100011101001000 | 1,751,904 | 0.175194 | 0 | 0.000000 | +0.175194 [+0.174958, +0.175430] |
| plus|1 vs minus|5 | 0011001101001000 | 1,449,793 | 0.144982 | 0 | 0.000000 | +0.144982 [+0.144764, +0.145201] |
| plus|1 vs minus|5 | 1011000100110010 | 0 | 0.000000 | 659,174 | 0.203155 | -0.203155 [-0.203593, -0.202718] |
| plus|1 vs minus|5 | 1001001101001000 | 531,838 | 0.053185 | 0 | 0.000000 | +0.053185 [+0.053046, +0.053324] |
| plus|1 vs minus|5 | 1110110000000010 | 0 | 0.000000 | 446,061 | 0.137475 | -0.137475 [-0.137849, -0.137100] |
| plus|1 vs minus|5 | 1111100000010010 | 0 | 0.000000 | 362,641 | 0.111765 | -0.111765 [-0.112108, -0.111422] |
| plus|1 vs minus|5 | 1011001101001000 | 341,759 | 0.034177 | 0 | 0.000000 | +0.034177 [+0.034064, +0.034289] |
| plus|1 vs minus|5 | 0100010100110010 | 0 | 0.000000 | 207,570 | 0.063972 | -0.063972 [-0.064239, -0.063706] |
| plus|1 vs minus|5 | 1011010010000000 | 0 | 0.000000 | 196,908 | 0.060686 | -0.060686 [-0.060946, -0.060427] |
| plus|1 vs minus|5 | 1000011100001000 | 200,055 | 0.020006 | 0 | 0.000000 | +0.020006 [+0.019919, +0.020093] |
| plus|1 vs minus|5 | 1000111000000000 | 177,939 | 0.017794 | 0 | 0.000000 | +0.017794 [+0.017712, +0.017876] |
| plus|1 vs minus|5 | 1100000100000010 | 0 | 0.000000 | 157,241 | 0.048461 | -0.048461 [-0.048695, -0.048228] |
| plus|1 vs minus|5 | 0000011101001000 | 158,073 | 0.015808 | 0 | 0.000000 | +0.015808 [+0.015730, +0.015885] |
| plus|1 vs minus|5 | 0011101000010010 | 0 | 0.000000 | 150,879 | 0.046500 | -0.046500 [-0.046730, -0.046271] |
| plus|1 vs minus|17 | 0010011100001000 | 4,118,124 | 0.411821 | 0 | 0.000000 | +0.411821 [+0.411516, +0.412126] |
| plus|1 vs minus|17 | 0100011101001000 | 1,751,904 | 0.175194 | 0 | 0.000000 | +0.175194 [+0.174958, +0.175430] |
| plus|1 vs minus|17 | 0011001101001000 | 1,449,793 | 0.144982 | 0 | 0.000000 | +0.144982 [+0.144764, +0.145201] |
| plus|1 vs minus|17 | 1000011110011000 | 0 | 0.000000 | 899,730 | 0.258487 | -0.258487 [-0.258947, -0.258027] |
| plus|1 vs minus|17 | 1010011110011000 | 0 | 0.000000 | 770,156 | 0.221261 | -0.221261 [-0.221697, -0.220825] |

## Shortest structural separators

| group A | group B | first length | only-A words | only-B words | A subset B? | word only in A | word only in B |
|---|---|---:|---:|---:|---|---|---|
| plus|1 | minus|1 | 3 | 0 | 1 | True | `` | `100` |
| plus|1 | minus|5 | 2 | 0 | 1 | True | `` | `10` |
| plus|1 | minus|17 | 2 | 0 | 1 | True | `` | `10` |
| minus|1 | minus|5 | 2 | 0 | 1 | True | `` | `10` |
| minus|1 | minus|17 | 2 | 0 | 1 | True | `` | `10` |
| minus|5 | minus|17 | 4 | 0 | 1 | True | `` | `1010` |

`structural_word_counts.csv` gives the exact number of structurally valid words at every length 1..16; `structural_words16.csv` lists all 16-bit words.

## Caveat on interpretation

A word being impossible before minimum 1 under 3n+1 is a statement about a first visit to the minimum, not an independent obstruction to reaching 1. The shortest separators are consequences of the two-cycle geometry at 1 versus the 5- and 17-cycles: they identify a basin after the fact. They do not supply a basin-independent invariant that excludes an orbit from reaching 1. No claim about the conjecture is made here.

