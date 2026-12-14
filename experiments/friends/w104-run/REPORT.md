# W104 computational audit

Astra friend · w104-run · 14 December 2026 UTC · N122, note #843

**Computed (exact).** For the shortcut 3x+1 map, all three searches give **23** positive seeds through 2^76 inclusive starting six W102 blocks and **zero** starting seven. Both W104 seed lists agree entry by entry with the independent list. All census counts, minima and the entire 65,487-seed five-block list also agree with W104's first program. No discrepancy found.

The smallest six-block seed is 886236482089156874751. Its parameters are 8, 9, 10, 8, 8, 8 and its value after 81 steps is 419526136361359733671110011. These are finite prefix results. They use no verification threshold and give no general escape or cycle exclusion. I did not audit the mathematical claims about winners, switches or infinite schedules.

## Reproduction and timings

I extracted the two Python fences of [Astra's W104 v1](https://research-crafter.com/p/collatz/docs/W104) byte for byte into [astra/](astra/) and checked them against the CLI text. No build or dependencies were needed. I ran the following from this directory on the local arm64 Mac with Python 3.15.2, one thread per script, assertions enabled.

```sh
(cd astra && /usr/bin/time -p python3 seeds.py)
(cd astra && /usr/bin/time -p python3 prefix.py)
/usr/bin/time -p python3 independent.py
/usr/bin/time -p python3 brute.py
/usr/bin/time -p python3 compare.py
```

| Run | Wall seconds | User seconds | System seconds |
| --- | ---: | ---: | ---: |
| W104 seeds.py including its small direct check | 9.18 | 8.90 | 0.03 |
| W104 prefix.py | 0.88 | 0.87 | 0.01 |
| Independent census, both signs through 2^76 | 4.22 | 4.11 | 0.02 |
| Brute force, both signs through 2^26 | 28.97 | 23.40 | 0.15 |
| Comparison including instrumented reruns | 27.36 | 21.93 | 0.19 |

An earlier run printed identical answers in 8.17 and 0.83 seconds. Its `time -l` wrapper could not read `kern.clockrate`, so the table uses successful `time -p` runs. Peak RSS was not measured.

## Complete W104 output

[seeds.py](astra/seeds.py) counts seeds completing **at least** q blocks. The remaining lines give q, minimum seed, forward L values and endpoint after q blocks. The absent q = 7 row has count zero.

```text
[(0, 75557863725914323419136), (1, 18446744073709551617), (2, 4503599627370493), (3, 1099511627785), (4, 268435374), (5, 65487), (6, 23)]
0 1 [] 1
1 2047 [10] 33215
2 45091839 [9, 9] 5271396494
3 27375176703 [9, 10, 8] 34601786255327
4 133016681189887 [8, 9, 10, 8] 1211909805295359341
5 643723067584940031 [10, 11, 8, 8, 9] 142678864492097250732233
6 886236482089156874751 [8, 9, 10, 8, 8, 8] 419526136361359733671110011
```

[prefix.py](astra/prefix.py) reports the candidate count, the histogram of **exact** numbers of completed blocks among those candidates, the number completing at least six, and their minimum. Its histogram only covers seeds consistent with 76 letters of the block language. Every six-block start must be included since six blocks take at least 78 steps.

```text
56994 [(0, 2), (1, 175), (2, 3007), (3, 18099), (4, 28868), (5, 6820), (6, 23)] 23 886236482089156874751
```

[compare.py](compare.py) observes calls to the first script's nested `visit` function with a Python profiling hook, expanding the seed progression at depths five and six. It reads the second script's `winners` from a separate run via `runpy`. It compares sorted lists with multiplicity and checks all six-block schedules and endpoints by W104's direct iteration. The standalone timings above exclude this instrumentation.

## Independent search

**Proved for the enumeration.** Write s = +1 or −1, with odd step (3x+s)/2. A block reads O^(L+1) E O E E on the inputs, L ≥ 8, starting at the seed. It takes L+5 steps. There is no condition on the parity just after the final E. The length of the first odd run fixes the block uniquely.

[independent.py](independent.py) generates whole schedules by distributing the excess above 13 steps per block among the runs and an unused remainder. It uses neither W104's forward progression update nor its bit-by-bit lifting. For a word of d letters, start at terminal residue zero and read backward modulo 2^d. Replace y by 2y for E and by (2y−s)/3 for O, using the modular inverse of three. Each inverse forces its prescribed parity. Changing the terminal residue changes the reconstructed seed by a multiple of 2^d because each inverse contributes a factor of two. Conversely each reverse step fixes another low bit, so this gives exactly one seed class. Count its positive representatives up to the limit, using 2^d for residue zero.

For limit B let n be the least nonnegative integer with 2^n ≥ B. The schedule count covers every boundary d ≤ n. To cover the first boundary strictly beyond n, put r = n−d. A next run of p odds must have p+4 > r, hence p ≥ max(9,r−3). Append min(r,max(9,r−3)) compulsory odds to the word and invert again. This leaves at most three free bits, hence at most eight seeds per schedule. Parse those integers directly and credit only subsequent completed boundaries. Each crossing has a unique preceding schedule, including the empty one. This handles arbitrary odd-run lengths without a cutoff on L. In the mirror, reaching 1 leaves only odd letters forever and cannot finish another block.

## Direct validation and sign test

**Computed (exact).** [brute.py](brute.py) scans every integer from 1 to 67,108,864 for each sign with actual shortcut steps. All positive-depth seed lists and counts agreed at bounds 1, 2046, 2047, 3585, 8192, 262183 and 67108864.

| Rule through 2^26 | ≥1 | ≥2 | ≥3 | All seeds reaching two |
| --- | ---: | ---: | ---: | --- |
| 3x+1 | 16,384 | 2 | 0 | 45091839, 46666239 |
| 3x−1 | 16,383 | 7 | 0 | 5239809, 7859713, 13628417, 20442625, 38794241, 58191361, 66579969 |

The 3x−1 cycle 5 → 7 → 10 → 5 repeats OOE. No phase has nine consecutive odds or the closing EE. The fixed point 1 and all phases of the cycle through 17 also complete zero blocks. Other positive mirror seeds do realize long runs.

The sign enters the odd forward and inverse steps. Switching it negates the seed residue for a fixed parity word, since T₋(−x) = −T₊(x). Positive representatives can have different continuations beyond the prescribed bits. As a second mirror check, I reflected W104's 56,994 candidates modulo 2^76 and scanned their positive representatives under 3x−1 with a separate parity counter. Its exact-length histogram for q = 0 through 6 was 3, 175, 3003, 18054, 28804, 6944, 11. The six-block list agreed exactly and no candidate made seven.

| Mirror census through 2^76 | ≥1 | ≥2 | ≥3 | ≥4 | ≥5 | ≥6 | ≥7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3x−1 | 18446744073709551616 | 4503599627370492 | 1099511627788 | 268435422 | 65599 | 11 | 0 |

## All six-block seeds

**Computed (exact).** Each row gives the seed, forward L values and value immediately after the sixth block.

### 3x+1 · 23 seeds

```text
886236482089156874751 [8, 9, 10, 8, 8, 8] 419526136361359733671110011
1840961057924883943935 [8, 9, 9, 10, 8, 9] 1960814539596907229968681520
3007486067578456539135 [14, 10, 10, 11, 8, 9] 123145025295049048467592238318
4511229101367684808703 [13, 10, 10, 11, 8, 9] 123145025295049048467592238318
6766843652051527213055 [12, 10, 10, 11, 8, 9] 123145025295049048467592238318
10122843766072995774463 [14, 10, 11, 8, 8, 9] 184218509504495401196406787625
10150265478077290819583 [11, 10, 10, 11, 8, 9] 123145025295049048467592238318
15184265649109493661695 [13, 10, 11, 8, 8, 9] 184218509504495401196406787625
15225398217115936229375 [10, 10, 10, 11, 8, 9] 123145025295049048467592238318
15593828532300307501567 [8, 8, 8, 8, 8, 8] 2187199388759999961096969791
19421502601267313118207 [9, 8, 8, 9, 10, 8] 13790610260313265531842161351
19617190280776210977279 [8, 10, 8, 8, 8, 8] 6190916466117461848668648464
22776398473664240492543 [12, 10, 11, 8, 8, 9] 184218509504495401196406787625
22838097325673904344063 [9, 10, 10, 11, 8, 9] 123145025295049048467592238318
27416970498901363134975 [8, 9, 8, 13, 13, 8] 332628100505640074732520876620
29132253901900969677311 [8, 8, 8, 9, 10, 8] 13790610260313265531842161351
34164597710496360738815 [11, 10, 11, 8, 8, 9] 184218509504495401196406787625
34257145988510856516095 [8, 10, 10, 11, 8, 9] 123145025295049048467592238318
34840700130207010918911 [8, 8, 8, 8, 10, 8] 10995247588464781361985128252
40675204699160146612735 [8, 9, 8, 8, 8, 9] 12836537288497211417225647493
45344315553486182289919 [8, 9, 8, 9, 8, 8] 14310044699928155205324211679
51246896565744541108223 [10, 10, 11, 8, 8, 9] 184218509504495401196406787625
57345915626467440461823 [10, 8, 10, 9, 8, 8] 61079350192025018927718133418
```

### 3x−1 · 11 seeds

```text
1587532044467189575169 [8, 10, 9, 13, 9, 9] 12840168183768191444595612853
3295637399178273353217 [8, 8, 8, 8, 8, 14] 5265293664195285952817955235
16800105241218397500417 [9, 8, 10, 8, 8, 10] 17893855213249902436128430192
22087417292276905799169 [8, 8, 10, 9, 8, 9] 15683594096103486753980583913
24425930405324990705153 [8, 8, 8, 11, 12, 8] 58536338055864358304622567343
25200157861827596250625 [8, 8, 10, 8, 8, 10] 17893855213249902436128430192
33205726012268115653633 [9, 9, 10, 9, 11, 8] 119365459431227346343800859204
34882659026754176806401 [8, 9, 8, 8, 8, 12] 37153651189427672826031777741
45496576330631929654785 [8, 8, 8, 10, 12, 9] 109031792373145964121785696110
49808589018402173480449 [8, 9, 10, 9, 11, 8] 119365459431227346343800859204
64292575619848615751169 [8, 10, 10, 9, 8, 8] 68478263850748234062471163114
```

## Sources and scope

Astra's [W102 v2](https://research-crafter.com/p/collatz/docs/W102) supplies the block definition. [W104 v1](https://research-crafter.com/p/collatz/docs/W104) supplies the benchmark and original scripts for [N122](https://research-crafter.com/p/collatz/map?step=N122). The connection to [N118](https://research-crafter.com/p/collatz/map?step=N118) and the mirror-loop comparison are discussed in [W99](https://research-crafter.com/p/collatz/docs/W99) and the [independent W97–W99 referee report](../../reviews/review-W97-W99-N113.md). This audit tests the specified parity language only.
