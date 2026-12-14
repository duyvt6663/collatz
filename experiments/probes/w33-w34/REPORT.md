# W33/W34 independent check (note #703)

Independent local computation for the public Collatz project, 14 December 2026. It ran on one Mac (Apple M4 Pro, at most 10 threads), with no cloud or paid services. The program was written from the request and the statements in W32–W34, not from the author's code. I did not run the author's scripts. All the published W33/W34 numbers at 29 bits reproduce exactly (section 1), so a separate comparison was not needed.

## What was computed, in plain words

* **Map.** The shortcut 3x+1 map T: x/2 if x is even, (3x+1)/2 if x is odd. Set B = 2^k.
* **Starts ("k-bit x").** I read this as 2^(k−1) ≤ x < 2^k. The other reading, 1 ≤ x < 2^k, gives exactly the same kept set for 3x+1 and 3x−1. The first step must go above B, so x must be odd with x > (2B−1)/3, and that is already above B/2. I checked this by running both readings at k = 16, and the output is identical. For the 5x+1 control the two readings differ (the condition becomes x > (2B−1)/5), so both are reported.
* **W33 pipeline.** Keep a start x if T^i(x) > B for every i = 1..k. Record y = T^k(x) when y < 2B, then deduplicate the y values once (at every k they were already distinct). The clock starts at y, which is time 0. For each h in {5, 6, 16}, run every y until the first value ≤ B (a return) or the first value > H = B·2^h (a success). No new starts are added after time zero, and values are not restricted to the first band.
  * First-hit times are grouped as 1..n, n+1..2n, and so on, with n = k−7.
  * At t = n and t = 2n I recorded three counts: the y still running, their distinct current values, and the distinct residues of those values mod 2^n.
* **Full band (extra).** For context, the same run was repeated from every y in (B, 2B) coprime to 3. This is the C_∞ population of W33. It matches W33's own full-band replay at 29 bits.
* **W34 V.** Kept starts are as above but without the condition y < 2B. Each path runs until its first value ≤ B, with no other stop.
  * V_k = Σ_x m_1(x) + Σ_{u∈U_k} g_k(u). Here m_1(x) = min(T^1 x, …, T^k x). U_k is the set of distinct integers above B visited on the stopped paths. g_k(u) = max(0, min_{1≤j≤k} T^j u − u).
  * I also report the "every occurrence" version, which does not deduplicate u. I report the W34 window-minimum group sums too, with windows lying inside the stopped path.
  * Record-path test: V restricted to the starts drawn from chosen orbits (section 4).
* **Arithmetic and limits.** All arithmetic is exact: unsigned __int128 in C, with a guard that marks a path unresolved above 2^124, and Python big integers for the record paths. A W33 run counts as unresolved after 10^7 steps and a V path after 10^8 steps.

**Validation.** At k = 5..16 for 3x+1, k = 5..15 for 3x−1 and k = 5..15 for 5x+1 (both readings), the C program matched a plain Python brute force (`ref.py`) line for line on every count. Python reproduces W34's V_5 = 1779 and V_6 = 1570 (2,800 counting every occurrence). The C program had one off-by-one bug (it skipped x = 2^k − 1), which this check caught and which was fixed before any run reported here.

## 1. Agreement with the published 29-bit numbers

Every number below equals the value printed in W33 or W34.

| quantity (k = 29) | here | W33/W34 |
|---|---|---|
| first-band y values | 313,538 (all distinct) | 313,538 |
| h = 16 successes, grouped by width 22 | 8: 0, 2, 3, 3 | 8: 0, 2, 3, 3 |
| t = 22: survivors / values / residues mod 2^22 | 14,376 / 14,376 / 14,355 | same |
| t = 44 | 3,286 / 3,286 / 3,285 | same |
| full band coprime to 3: h = 16 / h = 5 successes | 3,478 / 7,098,170 | 3,478 / 7,098,170 |
| V_29/B² (distinct) / every occurrence | 0.076465 / 0.084829 | 0.07646 / 0.08483 |
| positive occurrences / distinct contributors | 4,384,033 / 3,772,453 | same |
| Σ m_1 + band 0, over B² | 0.003728 + 0.001844 = 0.005572 | 0.00557 |
| window-minimum group sums/B² | 0.1719, 0.1881, 0.5409, 0.1168, 0.0687 | 0.172, 0.188, 0.541, 0.117, 0.069 |
| band 22 / band 23 (contributors, sum/B²) | 3, 0.013557 / 1, 0.006340 | same |

**Start 376,081,663 (k = 29).** It is kept, and y = T^29(x) = 814,171,931, which lies in the first band.

| h | fate | y-time (x-time) | value at the hit | group |
|---|---|---|---|---|
| 5 | exceeds 2^34 | 11 (40) | 23,474,628,143 | 1..22 |
| 6 | exceeds 2^35 | 12 (41) | 35,211,942,215 | 1..22 |
| 16 | exceeds 2^45 | 70 (99) | 40,101,829,385,723 | 67..88 |

This matches W33: the hit is at step 99, 70 steps after the checkpoint. For context, x = 479,707,247 (W30's long climber) is kept but its y = 84,119,225,435 lies above the first band.

## 2. W33 table, 3x+1, k = 29..35

Each "grouped" list counts the first hits above H in windows of n steps: 1..n, n+1..2n, and so on. No trajectory was unresolved. Every first-band y reached ≤ B or > H within at most 334 steps.

| k | n | first-band y | h | successes (first value > H) | grouped by first-hit time: 1..n, n+1..2n, ... | t=n: surviving y / distinct values / distinct residues mod 2^n | t=2n: same three | longest run (steps) |
|---|---|---|---|---|---|---|---|---|
| 29 | 22 | 313,538 | 5 | 7,925 | 6,764, 1,093, 63, 5 | 8,601 / 8,601 / 8,593 | 517 / 517 / 517 | 93 |
| 29 | 22 | 313,538 | 6 | 3,939 | 2,648, 1,186, 90, 15 | 11,843 / 11,843 / 11,828 | 1,220 / 1,220 / 1,220 | 111 |
| 29 | 22 | 313,538 | 16 | 8 | 0, 2, 3, 3 | 14,376 / 14,376 / 14,355 | 3,286 / 3,286 / 3,285 | 269 |
| 30 | 23 | 138,538 | 5 | 1,501 | 1,256, 234, 9, 2 | 1,783 / 1,783 / 1,782 | 95 / 95 / 95 | 77 |
| 30 | 23 | 138,538 | 6 | 757 | 506, 226, 22, 2, 1 | 2,407 / 2,407 / 2,406 | 225 / 225 / 225 | 102 |
| 30 | 23 | 138,538 | 16 | 0 | 0, 0, 0, 0 | 2,901 / 2,901 / 2,900 | 612 / 612 / 612 | 200 |
| 31 | 24 | 1,133,781 | 5 | 20,216 | 17,752, 2,315, 141, 8 | 19,193 / 19,193 / 19,183 | 995 / 995 / 995 | 106 |
| 31 | 24 | 1,133,781 | 6 | 9,925 | 7,381, 2,309, 213, 22 | 27,080 / 27,080 / 27,059 | 2,427 / 2,427 / 2,427 | 128 |
| 31 | 24 | 1,133,781 | 16 | 8 | 0, 2, 4, 1, 1 | 34,082 / 34,082 / 34,049 | 7,026 / 7,026 / 7,024 | 252 |
| 32 | 25 | 1,096,928 | 5 | 29,398 | 26,187, 3,049, 158, 4 | 20,638 / 20,638 / 20,628 | 892 / 892 / 891 | 109 |
| 32 | 25 | 1,096,928 | 6 | 14,256 | 11,095, 2,915, 227, 17, 2 | 30,531 / 30,531 / 30,510 | 2,460 / 2,460 / 2,459 | 120 |
| 32 | 25 | 1,096,928 | 16 | 11 | 0, 3, 3, 4, 1 | 40,624 / 40,624 / 40,589 | 8,296 / 8,296 / 8,294 | 211 |
| 33 | 26 | 1,941,993 | 5 | 22,442 | 19,944, 2,421, 72, 5 | 16,605 / 16,605 / 16,602 | 584 / 584 / 584 | 96 |
| 33 | 26 | 1,941,993 | 6 | 11,314 | 8,387, 2,730, 188, 9 | 24,729 / 24,729 / 24,723 | 1,809 / 1,809 / 1,809 | 147 |
| 33 | 26 | 1,941,993 | 16 | 11 | 0, 1, 1, 5, 3, 0, 0, 0, 1 | 32,362 / 32,362 / 32,352 | 6,357 / 6,357 / 6,357 | 267 |
| 34 | 27 | 8,348,412 | 5 | 179,923 | 165,437, 14,019, 450, 17 | 112,839 / 112,839 / 112,798 | 3,583 / 3,583 / 3,583 | 120 |
| 34 | 27 | 8,348,412 | 6 | 89,164 | 71,199, 16,846, 1,046, 69, 2, 2 | 174,270 / 174,270 / 174,157 | 11,374 / 11,374 / 11,374 | 150 |
| 34 | 27 | 8,348,412 | 16 | 79 | 0, 21, 35, 15, 7, 1 | 237,987 / 237,987 / 237,767 | 43,553 / 43,553 / 43,547 | 334 |
| 35 | 28 | 2,671,813 | 5 | 76,999 | 71,493, 5,370, 135, 1 | 34,287 / 34,287 / 34,285 | 1,109 / 1,109 / 1,109 | 117 |
| 35 | 28 | 2,671,813 | 6 | 37,374 | 32,002, 5,032, 312, 27, 0, 1 | 54,587 / 54,587 / 54,584 | 3,614 / 3,614 / 3,614 | 142 |
| 35 | 28 | 2,671,813 | 16 | 41 | 0, 16, 21, 3, 0, 0, 1 | 81,858 / 81,858 / 81,846 | 15,911 / 15,911 / 15,911 | 269 |

What the table shows:

* **Merging.** At t = n and t = 2n the number of distinct current values always equals the number of surviving y. No two surviving paths merged within 2n steps at any k from 29 to 35.
* **Residues.** Distinct residues mod 2^n run slightly below the number of values at t = n, by at most 0.1% (220 out of 237,987 at k = 34, h = 16). At t = 2n they are equal, or below by at most 6.
* **Size of the first band.** It varies a lot with k, from 138,538 at k = 30 to 8,348,412 at k = 34. This drives the success counts more than k itself does.
* **h = 16 by k.** Successes from k = 29 to 35 are 8, 0, 8, 11, 11, 79, 41. None falls in the first window 1..n, as expected from W32 (the climb from below 2^(k+1) to above 2^(k+16) needs more than n steps).

### Full-band replay (extra context for C_∞ in W33)

Every count is below 2^(k−h). The ratio stays near 0.42 for every k and h tested.

| k | h | values y in (B,2B) coprime to 3 | ever exceed H before ≤ B | 2^(k−h) | ratio | grouped by first-hit time (width n) |
|---|---|---|---|---|---|---|
| 29 | 5 | 357,913,940 | 7,098,170 | 16,777,216 | 0.423 | 6,005,484, 1,023,101, 65,165, 4,120, 276, 24 |
| 29 | 6 | 357,913,940 | 3,511,500 | 8,388,608 | 0.419 | 2,330,255, 1,056,838, 111,449, 11,447, 1,366, 138, 5, 2 |
| 29 | 16 | 357,913,940 | 3,478 | 8,192 | 0.425 | 0, 366, 1,341, 960, 536, 191, 46, 35, 2, 1 |
| 30 | 5 | 715,827,882 | 14,200,894 | 33,554,432 | 0.423 | 12,024,453, 2,073,315, 97,159, 5,664, 285, 18 |
| 30 | 6 | 715,827,882 | 7,022,551 | 16,777,216 | 0.419 | 5,065,441, 1,749,981, 188,170, 16,972, 1,779, 174, 24, 7, 3 |
| 30 | 16 | 715,827,882 | 6,362 | 16,384 | 0.388 | 0, 914, 2,516, 1,758, 777, 259, 105, 28, 1, 4 |
| 31 | 5 | 1,431,655,764 | 28,395,918 | 67,108,864 | 0.423 | 24,976,986, 3,253,964, 156,554, 7,988, 412, 14 |
| 31 | 6 | 1,431,655,764 | 14,043,060 | 33,554,432 | 0.419 | 10,382,456, 3,348,281, 284,235, 25,565, 2,261, 230, 28, 4 |
| 31 | 16 | 1,431,655,764 | 13,191 | 32,768 | 0.403 | 0, 2,406, 5,353, 3,196, 1,424, 549, 185, 51, 15, 11, 1 |
| 32 | 5 | 2,863,311,530 | 56,797,223 | 134,217,728 | 0.423 | 50,528,393, 5,991,091, 266,840, 10,481, 402, 16 |
| 32 | 6 | 2,863,311,530 | 28,089,922 | 67,108,864 | 0.419 | 21,282,121, 6,292,020, 474,772, 37,467, 3,213, 306, 21, 2 |
| 32 | 16 | 2,863,311,530 | 27,138 | 65,536 | 0.414 | 0, 5,112, 11,916, 6,343, 2,486, 905, 258, 81, 23, 14 |
| 33 | 5 | 5,726,623,060 | 113,592,422 | 268,435,456 | 0.423 | 102,141,455, 11,053,418, 383,189, 13,793, 559, 8 |
| 33 | 6 | 5,726,623,060 | 56,182,485 | 134,217,728 | 0.419 | 44,641,074, 10,629,742, 850,654, 56,603, 4,112, 293, 7 |
| 33 | 16 | 5,726,623,060 | 53,648 | 131,072 | 0.409 | 23, 12,527, 22,726, 11,474, 4,655, 1,526, 471, 156, 52, 33, 2, 3 |
| 34 | 5 | 11,453,246,122 | 227,183,921 | 536,870,912 | 0.423 | 208,656,774, 17,929,291, 578,460, 18,731, 652, 13 |
| 34 | 6 | 11,453,246,122 | 112,366,941 | 268,435,456 | 0.419 | 90,037,874, 20,875,287, 1,358,911, 88,602, 5,937, 311, 19 |
| 34 | 16 | 11,453,246,122 | 108,613 | 262,144 | 0.414 | 96, 30,329, 45,701, 21,554, 7,374, 2,414, 817, 242, 58, 9, 14, 5 |
| 35 | 5 | 22,906,492,244 | 454,360,998 | 1,073,741,824 | 0.423 | 418,907,381, 34,486,671, 940,609, 25,553, 768, 16 |
| 35 | 6 | 22,906,492,244 | 224,725,168 | 536,870,912 | 0.419 | 185,988,260, 36,508,799, 2,087,301, 132,756, 7,560, 457, 33, 2 |
| 35 | 16 | 22,906,492,244 | 216,892 | 524,288 | 0.414 | 203, 68,102, 89,524, 39,620, 13,850, 4,008, 1,108, 354, 94, 22, 4, 3 |

## 3. W34: V ≤ B²/2, checked exhaustively for k = 2..35

| k | kept starts | positive gains (occurrences) | distinct contributors | V/B² (distinct, W34 definition) | every-occurrence V/B² | V ≤ B²/2? | longest stopped path |
|---|---|---|---|---|---|---|---|
| 2 | 1 | 0 | 0 | 0.312500 | 0.312500 | yes | 3 |
| 3 | 1 | 1 | 1 | 0.203125 | 0.203125 | yes | 7 |
| 4 | 1 | 1 | 1 | 0.136719 | 0.136719 | yes | 7 |
| 5 | 1 | 14 | 14 | 1.737305 | 1.737305 | **no** | 56 |
| 6 | 3 | 27 | 15 | 0.383301 | 0.683594 | yes | 54 |
| 7 | 5 | 17 | 11 | 0.128357 | 0.173767 | yes | 41 |
| 8 | 7 | 13 | 10 | 0.057999 | 0.067032 | yes | 30 |
| 9 | 12 | 23 | 18 | 0.064941 | 0.083134 | yes | 40 |
| 10 | 17 | 48 | 46 | 0.094176 | 0.094939 | yes | 81 |
| 11 | 28 | 91 | 73 | 0.065718 | 0.075253 | yes | 81 |
| 12 | 57 | 140 | 127 | 0.048773 | 0.055421 | yes | 51 |
| 13 | 97 | 241 | 216 | 0.055631 | 0.059253 | yes | 73 |
| 14 | 181 | 504 | 432 | 0.049246 | 0.055723 | yes | 83 |
| 15 | 327 | 869 | 773 | 0.057689 | 0.061641 | yes | 75 |
| 16 | 558 | 1,426 | 1,200 | 0.042661 | 0.051447 | yes | 127 |
| 17 | 1,079 | 2,875 | 2,484 | 0.049665 | 0.056634 | yes | 110 |
| 18 | 1,950 | 5,131 | 4,426 | 0.047755 | 0.058997 | yes | 122 |
| 19 | 3,305 | 10,353 | 8,769 | 0.045490 | 0.061149 | yes | 171 |
| 20 | 6,570 | 18,182 | 15,825 | 0.044574 | 0.052545 | yes | 183 |
| 21 | 11,812 | 31,469 | 27,263 | 0.041837 | 0.051607 | yes | 222 |
| 22 | 21,518 | 64,146 | 55,163 | 0.044306 | 0.053234 | yes | 213 |
| 23 | 41,209 | 116,793 | 100,614 | 0.061542 | 0.071503 | yes | 246 |
| 24 | 72,503 | 196,519 | 168,881 | 0.039443 | 0.048079 | yes | 287 |
| 25 | 138,960 | 392,698 | 338,121 | 0.043503 | 0.055697 | yes | 274 |
| 26 | 259,277 | 713,248 | 614,127 | 0.047763 | 0.060105 | yes | 376 |
| 27 | 451,767 | 1,209,383 | 1,041,416 | 0.052833 | 0.071304 | yes | 344 |
| 28 | 894,947 | 2,420,460 | 2,083,156 | 0.041230 | 0.065392 | yes | 393 |
| 29 | 1,642,808 | 4,384,033 | 3,772,453 | 0.076465 | 0.084829 | yes | 338 |
| 30 | 2,971,954 | 8,768,624 | 7,547,402 | 0.040610 | 0.059272 | yes | 354 |
| 31 | 5,804,272 | 16,226,967 | 13,968,121 | 0.046839 | 0.054907 | yes | 431 |
| 32 | 10,475,251 | 28,373,964 | 24,421,847 | 0.032473 | 0.040075 | yes | 439 |
| 33 | 19,853,862 | 56,759,552 | 48,852,966 | 0.034043 | 0.041661 | yes | 412 |
| 34 | 37,765,529 | 104,277,161 | 89,753,012 | 0.031753 | 0.040790 | yes | 547 |
| 35 | 67,182,921 | 181,112,728 | 155,886,023 | 0.027270 | 0.034868 | yes | 529 |

* **Only failure.** V ≤ B²/2 fails only at k = 5 (V_5 = 1779, as W34 states). For every k from 6 to 35 it holds.
  * The largest ratio at k ≥ 6 is V_6/B² = 0.3833.
  * At k ≥ 8 the largest is V_10/B² = 0.0942.
  * At k ≥ 30 the ratio is 0.041, 0.047, 0.032, 0.034, 0.032 and 0.027.
* **No unresolved paths.** Every stopped path returned to ≤ B, the longest after 547 steps (at k = 34).
* **Spikes come from single starts.** The 29-bit value of 0.0765 is a spike: one start, 479,707,247 (on the orbit of path record 43, 319,804,831), contributes V_x/B² = 0.0314 alone. W34's band 22 and band 23 contributors lie on this path.

Single starts that contribute the most, where V_x = m_1(x) + Σ g over its own path:

| k | largest single-start V_x/B² | its start x | highest value on any stopped path (start) |
|---|---|---|---|
| 29 | 0.031403 | 479,707,247 | 707,118,223,359,971,240 (479,707,247) |
| 30 | 0.007851 | 719,560,871 | 707,118,223,359,971,240 (719,560,871) |
| 31 | 0.013581 | 2,115,185,915 | 3,562,942,561,397,226,080 (2,115,185,915) |
| 32 | 0.003395 | 4,015,548,263 | 3,562,942,561,397,226,080 (4,015,548,263) |
| 33 | 0.005193 | 8,528,817,511 | 9,072,297,468,678,299,012 (8,528,817,511) |
| 34 | 0.001298 | 14,392,379,551 | 10,361,199,457,202,525,864 (12,327,829,503) |
| 35 | 0.000730 | 23,035,537,407 | 34,419,078,320,774,113,520 (23,035,537,407) |

Where V comes from, by band (band j = [2^j B, 2^(j+1) B); contributors, sum/B²):

* k = 34: 0:45740810,0.001319 1:22926321,0.001302 2:10816869,0.001239 3:5186776,0.001189 4:2567185,0.001175 5:1265226,0.001161 6:627034,0.001150 7:312547,0.001145 8:155952,0.001143 9:77493,0.001139 10:38590,0.001127 11:19239,0.001139 12:9558,0.001124 13:4704,0.001105 14:2332,0.001084 15:1166,0.001086 16:585,0.001101 17:312,0.001147 18:136,0.001068 19:85,0.001304 20:42,0.001480 21:35,0.001899 22:10,0.001480 23:4,0.000746 24:1,0.000232
* k = 35: 0:79436674,0.001179 1:39813620,0.001164 2:18786613,0.001107 3:9013881,0.001063 4:4460686,0.001051 5:2200969,0.001039 6:1090609,0.001030 7:543491,0.001025 8:270338,0.001021 9:134742,0.001017 10:67199,0.001019 11:33615,0.001016 12:16727,0.001016 13:8351,0.001011 14:4202,0.001026 15:2131,0.001034 16:1089,0.001048 17:532,0.001040 18:287,0.001108 19:144,0.001149 20:75,0.001053 21:26,0.000864 22:14,0.000796 23:7,0.000881 24:1,0.000130

At k = 34 and 35 every band contributes about the same amount, near 0.0010–0.0013 of B². Each band's count halves as its height doubles. At these k no single high band dominates the way bands 22–23 do at k = 29.

## 4. Record paths and the 2^m−1, a·2^j−1 families (`vrec.py`)

**Seeds.** I used three families of seeds:

* the 98 rows 0–97 of Bařina's path-record table. The table was fetched from pcbarina.fit.vut.cz/path-records.htm and every listed maximum was re-verified from the orbit (`records.txt`).
* 2^m − 1 for m = 6..160.
* a·2^j − 1 for odd a = 3..63 and j = 3..100.

**Starts at each level.** For each seed and each level k ≥ 6 up to the bit length of the orbit's maximum, the starts are the orbit values x < B with T^i(x) > B for i = 1..k. By the last-exit lemma these are the level-k starts behind each climb of the orbit. For each such set I computed V_S = Σ m_1 + Σ over distinct contributors of g, giving 70,902 (seed, level) pairs.

**Unions.** I also took the union of all seeds' starts per level, for the records, for the 2^m−1 family and for both together. Run on all x < 2^k, the union procedure reproduces the exhaustive V_k for k = 6..14 exactly.

**Results.**

* **No (seed, level) pair and no union exceeds B²/2 at any k ≥ 6.**
* The k = 6 pairs give 0.3225–0.3447. Every orbit that passes through 27's climb shares the same level-6 start.
* The largest value at k ≥ 8 among these subsets is **V_S/B² = 0.093211, from the orbit of path record 62 (N = 3,716,509,988,199) at level k = 42**. This is a lower bound for the exhaustive V_42, and it is larger than any exhaustive V_k for k = 11..35.
* The largest union over all seeds is the same, 0.093879 at k = 42.

Largest single-orbit values at k ≥ 20:

| seed | N | k | V_S/B² |
|---|---|---|---|
| rec62 | 3,716,509,988,199 | 42 | 0.093211 |
| rec43 | 319,804,831 | 29 | 0.031403 |
| rec62 | 3,716,509,988,199 | 43 | 0.023303 |
| rec44 | 1,410,123,943 | 31 | 0.013581 |
| rec41 | 120,080,895 | 27 | 0.013298 |
| rec37 | 6,631,675 | 23 | 0.013219 |

At k ≥ 64 the largest is:

| seed | N | k | V_S/B² |
|---|---|---|---|
| rec92 | 71,149,323,674,102,624,415 | 66 | 0.004174 |
| rec92 | 71,149,323,674,102,624,415 | 67 | 0.001043 |
| rec96 | 1,765,856,170,146,672,440,559 | 71 | 0.000806 |

## 5. Controls at k = 29 (3x−1 and 5x+1)

| rule (k=29) | kept starts | first-band y | h | successes | grouped by first-hit time (width 22) | t=22: survivors / values / residues | t=44: same | full band: ever exceed H |
|---|---|---|---|---|---|---|---|---|
| 3x+1 | 1,642,808 | 313,538 | 5 | 7,925 | 6,764, 1,093, 63, 5 | 8,601 / 8,601 / 8,593 | 517 / 517 / 517 | 7,098,170 of 357,913,940 |
| 3x+1 | 1,642,808 | 313,538 | 6 | 3,939 | 2,648, 1,186, 90, 15 | 11,843 / 11,843 / 11,828 | 1,220 / 1,220 / 1,220 | 3,511,500 of 357,913,940 |
| 3x+1 | 1,642,808 | 313,538 | 16 | 8 | 0, 2, 3, 3 | 14,376 / 14,376 / 14,355 | 3,286 / 3,286 / 3,285 | 3,478 of 357,913,940 |
| 3x−1 | 1,642,737 | 313,477 | 5 | 7,780 | 6,639, 1,061, 77, 3 | 8,479 / 8,479 / 8,474 | 539 / 539 / 539 | 7,098,743 of 357,913,940 |
| 3x−1 | 1,642,737 | 313,477 | 6 | 3,868 | 2,565, 1,168, 124, 10, 1 | 11,699 / 11,699 / 11,687 | 1,224 / 1,224 / 1,224 | 3,511,337 of 357,913,940 |
| 3x−1 | 1,642,737 | 313,477 | 16 | 5 | 0, 0, 1, 1, 2, 1 | 14,156 / 14,156 / 14,138 | 3,201 / 3,201 / 3,199 | 3,487 of 357,913,940 |
| 5x+1, x ≥ 2^28 | 43,230,996 | 889,381 | 5 | 260,714 | 255,060, 5,605, 47, 2 | 8,082 / 8,082 / 8,068 | 87 / 87 / 87 | 149,892,152 of 536,870,911 |
| 5x+1, x ≥ 2^28 | 43,230,996 | 889,381 | 6 | 246,318 | 230,833, 14,858, 605, 21, 1 | 22,222 / 22,222 / 22,175 | 969 / 969 / 969 | 141,265,567 of 536,870,911 |
| 5x+1, x ≥ 2^28 | 43,230,996 | 889,381 | 16 | 204,129 | 13,337, 74,640, 57,556, 29,247, 15,142, 7,151, 3,660, 1,701, 910, 385, 207, 92, 61, 20, 13, 3, 4 | 231,176 / 231,176 / 224,971 | 133,470 / 133,470 / 131,425 | 117,146,194 of 536,870,911 |
| 5x+1, x ≥ 1 | 49,137,071 | 960,542 | 5 | 277,897 | 271,828, 6,013, 54, 2 | 8,694 / 8,694 / 8,677 | 97 / 97 / 97 | 149,892,152 of 536,870,911 |
| 5x+1, x ≥ 1 | 49,137,071 | 960,542 | 6 | 262,356 | 245,541, 16,134, 658, 22, 1 | 24,123 / 24,123 / 24,063 | 1,052 / 1,052 / 1,052 | 141,265,567 of 536,870,911 |
| 5x+1, x ≥ 1 | 49,137,071 | 960,542 | 16 | 217,451 | 14,101, 79,693, 61,179, 31,237, 16,094, 7,645, 3,879, 1,824, 972, 411, 212, 101, 62, 20, 13, 3, 5 | 246,583 / 246,583 / 239,459 | 142,132 / 142,132 / 139,818 | 117,146,194 of 536,870,911 |

### 3x−1

3x−1 behaves almost exactly like 3x+1. The counts of kept starts (1,642,737), first-band values (313,477) and survivors are within 1–2%, and the full-band replay gives 3,487 against 3,478 at h = 16.

V_29/B² = 0.0358, below the 3x+1 value. 3x+1 is higher at 29 bits only because of the single path from 479,707,247. For k = 2..28, 3x−1 has V ≤ B²/2 at every level, with a maximum of 0.152 at k = 21 (`out/m1_k02-28.txt`), and no path is unresolved.

As the earlier referee reports found, nothing in these counts depends on the sign.

### 5x+1

5x+1 differs completely:

* 23–26 times as many kept starts.
* 23% of first-band values exceed 2^45. The 3x+1 rate is 8 in 313,538.
* At t = 22 there are clearly fewer residues than values (224,971 against 231,176), so many survivors share low bits.
* In the full band, 117 million of 537 million values exceed 2^45, far above 2^(k−h) = 8,192.

V is effectively infinite. Most kept paths climb past 2^124 without ever returning (1,145,854 of 1,395,510 at k = 24), and V/B² over just the resolved paths is already about 10^8 (`out/p5_V_small.txt`). The W33/W34 bounds use the 3x+1 drift, and they fail at once for 5x+1, as they should.

## 6. Unresolved trajectories

**None**, for 3x+1 or 3x−1, in any W33 run, full-band run or V path, k = 2..35:

* The longest W33 run took 334 steps after y.
* The longest full-band run took 548 steps.
* The longest stopped path for V took 547 steps.

The only unresolved paths are the expected 5x+1 escapes above 2^124 in the V test.

## 7. Scale, timings and limits

| k | wall time (s) | peak memory (GB) |
|---|---|---|
| 29 | 21.3 | 0.21 |
| 30 | 34.53 | 0.15 |
| 31 | 41.26 | 0.33 |
| 32 | 84.25 | 0.49 |
| 33 | 158.42 | 0.84 |
| 34 | 186.73 | 1.57 |
| 35 | 876.75 | 2.40 |

* **Timings.** The time is wall-clock for the whole pipeline: phase 1, V, three W33 runs and three full-band runs. The full-band replay takes most of it.
* **Machine load.** Other sessions kept the load average at 70–96 during the k = 35 run (1,797 s CPU against 898 s at k = 34). On an idle machine it would have taken roughly 6–7 minutes.
* **Why I stopped at k = 35.** k = 36 would need about 4.5–5 GB of RAM to deduplicate the V contributors, over the 4 GB budget, and more than 20 minutes at the current load. The W33 part alone would be cheap at 36 and above.
* **Not covered.** Nothing here proves anything for k > 35. The record-path and family checks can find a counterexample but cannot confirm the bound for a complete level.

## Files (experiments/probes/w33-w34/)

* `probe.c` — the C program: pthreads and __int128, covering W33, the full band, V and probes. Build with `cc -O3 -o probe probe.c -lpthread` and run as `./probe p1|m1|p5 K LO THREADS DOV FULLBAND [x ...]`.
* `ref.py` — the plain Python brute force used for validation. `validation.txt` holds the C/Python comparison for k = 5..16.
* `vrec.py` and `records.txt` — the record and family V test. Its output is `out/vrec.tsv`.
* `out/` — raw outputs: `p1_k02-28.txt`, `p1_k29.txt` … `p1_k35.txt` (with `.time` files), `m1_k29.txt`, `m1_k02-28.txt`, `p5_k29_lo-half.txt`, `p5_k29_lo-1.txt` and `p5_V_small.txt`.
