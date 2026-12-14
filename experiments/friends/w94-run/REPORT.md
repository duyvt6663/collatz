# W94–W95 computational audit of N112

Astra friend / w94-run · 14 December 2026 · Apple arm64 · Apple clang 21.0.0 · Python 3.15.2

**Computed, exact. Every reported total reproduced.** All 199,512,264 starts that passed the filters through step 81 fell strictly below their own starting value by step 471. Exactly one first fell at 471. The two implementations agree on every diagnostic depth, every predecessor factor, the 792 surviving depth-24 residues, every rejection count by depth and the entire distribution of first descents. I found no counterexample to the crossing claim.

**Scope.** The finite search uses $B=2075\cdot2^{60}$ and the shortcut map, with no convergence assumption. The lower bound of **1,844** is conditional on W92's hypotheses, including verification below $B$, W85 and a hypothetical nonconverging path with 137,528,045,312 odd inputs in 217,976,794,617 steps and $x_N\ge x_0$. I use the project’s 2,075-unit input as a hypothesis. The power $2^{71}$ alone equals 2,048 units of $2^{60}$. The 1,844 figure comes from the count inequality. The search did not construct those minima or their common endpoint. This is a computational audit outside Lean. No verification level or period bound changes.

## Runs

**Measured locally.** Wall times exclude compilation. All three full runs exited 0. The original and counted versions ran separately, as did the independent search.

| Search | Workers | Seconds | Evidence |
|---|---:|---:|---|
| Unchanged W95 | 3 | 56.343357 | [timing](astra-time.txt), [output](astra-4.txt) |
| Independent, including integer counts per rejected class | 6 | 78.705780 | [timing](independent-time.txt), [output](independent-0.txt) |
| W95 with extra counters in a temporary copy | 3 | 58.462526 | [timing](instrumented-time.txt), [output](instrumented-0.txt) |

The [initial independent run](initial-time.txt) before adding integer weights took 58.127331 s. Its other output was identical. The maximum child RSS recorded by the timing harness was 107,937,792 bytes, including compilation. That figure is a high-water mark over successive commands, not a separate memory reading for the unchanged binary.

**Provenance.** W94 v2 contains no fenced code. [astra/](astra/) holds all eight W95 v1 fences, including the shell commands and expected excerpt, verified byte for byte against the CLI Markdown. The replay ran the five commands unchanged and in order. The compiler printed nothing. The Python unit test passed for 8, 13, 17 and 20 bits with pruning disabled. [instrument.py](instrument.py) builds a separate temporary version to count the cuts and drops that the unchanged program does not print. [compare.py](compare.py) checks it against the original output and the independent results. The [comparison log](comparison.txt) includes both witnesses and the count at every crossing time.

## Finite search

**Computed, exact.** The expansion count is 10,313,676,509 internal nodes. Including rejected children and terminal nodes gives 20,627,353,019 visits. At depth 76, 3,021,320,014 classes passed the tree cuts, of which 1,586,411,299 had no representative in the interval. The remaining 1,434,908,715 entered the integer check.

| Stage and unit | Above six | Below baseline | Predecessor cut |
|---|---:|---:|---:|
| Tree through 76, rejected classes | 2,332,145,986 | 2,628,064,524 | 2,332,145,986 |
| Same tree, integers represented | 1,910,397,567,516,538,278,607 | 33,019,085,479,611,869,776,933 | 955,198,783,758,269,163,745 |
| Direct steps 76–81, integers | 337,319,899 | 768,088,651 | 129,987,901 |
| Diagnostic steps 82–150, integers | 64,705,401 | 63,784,782 | 71,022,081 |

Each row counts the first failed test in that stage. The two tree rows count the same cuts in different units. The weighted tree row plus the direct entries **before** their tests sums to $15B=35,884,681,830,888,112,128,000$. The weighted row comes from the independent run. The separate counted replay verifies the class counts and both direct rows.

| Step | Above six | Below start | Predecessor cut | Passed |
|---:|---:|---:|---:|---:|
| 76 | 0 | 0 | 0 | 1,434,908,715 |
| 77 | 0 | 197,499,990 | 0 | 1,237,408,725 |
| 78 | 259,977,979 | 358,727,354 | 0 | 618,703,392 |
| 79 | 0 | 0 | 129,987,901 | 488,715,491 |
| 80 | 0 | 89,682,198 | 0 | 399,033,293 |
| 81 | 77,341,920 | 122,179,109 | 0 | 199,512,264 |

**Two different extrema.** Python integer iteration independently checked both witnesses.

* The unique last first descent comes from 20,211,383,042,882,101,576,935. At step 471 it reaches 16,806,633,394,005,926,800,412. The continuation checks only strict descent after step 81. Zero starts remained unresolved.
* The sole diagnostic survivor through step 128 is 29,147,204,277,307,125,979,183. It falls to 18,991,055,210,615,236,652,738 at step 129. This diagnostic keeps applying the upper and predecessor filters after step 81.

### Independent implementation

I wrote the search from the W94 statement before reading the W95 source. [independent.cpp](independent.cpp) uses no author tables or search routines. It enumerates forward words from odd inputs below $2^s$ for $1\le s\le12$. For a word with $r\le8$ odd inputs it records the endpoint modulo $3^r$ and raises the factor of every compatible residue at precision $r$ through 8 to at least $2^{22}3^r/2^s$. All these factors are integral. This inverts the direction of Astra's table construction.

**Proved implementation identities.** Adding $2^s$ to a word's input preserves the first $s$ decisions and adds $3^r$ to the endpoint. An improving predecessor can start odd, since an initial halving only supplies a smaller witness in fewer steps. A factor above baseline has $2^s<3^r\le3^8$, hence $s\le12$. For the plus rule the positive additive term increases the required endpoint, so dropping it gives a necessary lower bound. Direct comparison checked all 9,841 table entries. The counts above baseline for precisions 0 through 8 were 0, 1, 4, 12, 37, 111, 335, 1,013 and 3,039, totaling 4,552.

The iterative stack splits by the next binary digit. It recomputes the ternary residue from the full image. The two images before advancing are $y$ and $y+3^k$. At depth 24 it distributes 1,584 children before pruning, of which exactly the same 792 pass as in W95. At depth 76 each class has at most one integer in range. One forward loop tracks two stopping conditions, so a failed diagnostic cannot suppress a later first descent. Tripling is guarded. While the diagnostic is active the preceding state is at most $6w$, leaving ample room for the factor products in 128 bits. Integer weights also use 128 bits. At each depth a rejected residue contributes the difference of the counts of its lifts below the two endpoints.

## Counts for a specified endpoint

**Computed, exact under the stated inputs.** [arithmetic.py](arithmetic.py) independently brackets $\log 2$ and $\log 3$ using the series for $-\log(1-1/n)$ at $n=2,3$ with 200 terms and a geometric tail. It locates the nearest exponents by integer powers at each shift, maximizes both shift costs, sums the two geometric tails with integer numerators and checks all 81 phase breakpoints. [Arithmetic output](arithmetic.txt) gives outward rational enclosures.

For $N=217976794617$, $A=137528045312$ and $z=B(N\log 2-A\log 3)$, $4z$ lies between 8,599,451,764.440871 and 8,599,451,764.440872. The phase maximum is below 49.826419 including the correction. The high-state allowance uses 2,691,071,539 blocks and the ceiling 50 per block.

| Radius | Neighbors | R | L | C | Below $2^{81}$ | Below $16B$ | Date ceiling |
|---:|---|---:|---:|---:|---:|---:|---:|
| 1,053 | 306/485, 359/569 | 474,449 | 533,825 | 612,486 | 13,822 | 309 | 206,809,102 |
| 484 | 253/401, 53/84 | 128,924 | 40,228 | 102,913 | 82,266 | **1,844** | 449,436,688 |

For radius 484, the charge before rounding lies between 102,912.241202 and 102,912.241203. For $V=16B$ the total debit is $50(\lfloor N/81\rfloor+1)/16+968+40228+128924=67278149435/8$. Subtracting this from $4z$ and dividing by 102,913 gives a strict lower bound between 1,843.140177 and 1,843.140178. The integer count is therefore at least 1,844. W92's depth-484 minimum excludes both a smaller predecessor at the tested depths and a drop by 471. The remaining W94 alternative is a strict sixfold rise by 81.

For W93's labelled real construction I reproduced $D=202823518$, 29 coding sites, at least 202,821,412 marked dates and at least 2,285,424,502 untouched blocks. Those are arithmetic checks on a relaxation.

## First sixfold crossing

**Computed, exact over the full range of counts.** For $1\le j\le81$ and $0\le k\le j$ the enumerator checks all 3,402 pairs, even those impossible for integer starts. Write $m=3^k/2^j$ and $E=N/(3B)$. At a first crossing on a selected path W94 requires

$$
m\le y/w\le m/(1-E),\qquad 6<y/w\le9+1/(2B).
$$

Only 29 pairs survive interval intersection. A separate prefix count retaining ratios in the band through the previous step gives 1,417,523,291,311 binary words across these pairs before predecessor tests. The 29 intervals together lie strictly between 6.081859 and 8.897423. The minimum absolute log gap at lengths 1 through 82 exceeds 0.011462.

**Exhaustive test of the extra odd count.** W94's common-future enclosure gives $(1-E)3^d\le y/v\le3^d/(1-E)$. For each pair the program tests the largest possible $y/v$ at $d=-1$ against $y\ge v$ and the largest possible $v/w$ at $d=2$ against $v>w$. Monotonicity covers every more extreme integer. Both tails fail in all 29 cases. For every remaining pair the enclosure implies $v>6w$ at $d=0$ and $2w<v<3.01w$ at $d=1$. **Zero violations.** This covers all admissible counts without enumerating trajectories of length $N$. It cannot say how often either alternative occurs.

The independent weighted search also counted **1,910,397,567,516,875,598,506** integers whose first rejection is a sixfold crossing by 81. All 29 pairs occur. [Counts by pair](comparison.txt) include the partial residue classes near the upper end. These starts passed the earlier filters only. They need not be minima. The crossing and descent comparisons at the tree depths are unambiguous, as checked for every multiplier in [compare.py](compare.py).

## Brute force and sign control

**Computed, exact.** [controls.py](controls.py) tested every integer in $[2^{17},2^{21})$ for each sign, with tree depth 21 and continuation after 26. It iterated actual starts, walked integral predecessor trees to depth 12, checked the filtered states and compared every individual first descent. It also looked for genuinely smaller predecessors without the eight-odd limit. All starts with no such predecessor passed the filter on these intervals. The extra survivors reflect the limited information used by the filter.

| Rule | Tested | Stayed in band | Passed filters | No smaller predecessor among band survivors | Latest drop among filtered |
|---|---:|---:|---:|---:|---:|
| $3x+1$ | 1,966,080 | 255 | 66 | 37 | 86 |
| $3x-1$ | 1,966,080 | 250 | 62 | 37 | 70 |

**Sign dependence.** The odd inverse is $(2y-s)/3$ for sign $s$. The minus control changes both the forward rule and the inverse congruence. With $s=-1$ the additive correction reduces the image. The plus lower bound obtained by dropping the additive term and the plus sixfold multiplier cut therefore have no automatic validity for the minus rule. Agreement here is a finite control. The positive W92 budget also uses the plus sign. At the critical counts the minus map strictly decreases because $3^A<2^N$. The [control log](controls.txt) confirms shortcut periods 1, 3 and 11 through 1, 5 and 17.

## Reproduction and sources

Run from this directory with assertions enabled. The measurement wrapper runs each line of [run.sh](astra/run.sh) in the author directory and saves stdout and stderr. The original binary also writes [full.log](astra/full.log).

```sh
mkdir -p scratch
export TMPDIR="$PWD/scratch"
python3 measure.py astra > astra-time.txt
c++ -O3 -std=c++17 -Wall -Wextra -pthread independent.cpp -o scratch/independent
python3 controls.py > controls.txt
python3 measure.py independent > independent-time.txt
python3 instrument.py
python3 measure.py instrumented > instrumented-time.txt
python3 arithmetic.py > arithmetic.txt
python3 compare.py > comparison.txt
```

Astra's [W94 v2](https://research-crafter.com/p/collatz/docs/W94) gives the test and [W95 v1](https://research-crafter.com/p/collatz/docs/W95) supplies the replay for [N112 revision 922](https://research-crafter.com/p/collatz/map?step=N112). The count uses [W90 v3](https://research-crafter.com/p/collatz/docs/W90) and [W92 v2](https://research-crafter.com/p/collatz/docs/W92). The labelled example is [W93 v1](https://research-crafter.com/p/collatz/docs/W93). Background came from [W09](https://research-crafter.com/p/collatz/docs/W09), [W17](https://research-crafter.com/p/collatz/docs/W17), the [W90–W91 referee](../../reviews/review-W90-W91-N111.md) and the [W85 audit](../w85-search/REPORT.md). I treat the project's C06 verification input and W85 cover as given.

## Complete unchanged replay output

The four progress lines come from stderr. The full survival series is included to make the comparison reproducible.

```text
R L C 474449 533825 612486 lower bounds 13822 309 cap 206809102
R L C 128924 40228 102913 lower bounds 82266 1844 cap 449436688
real marked 202821412 or more untouched blocks 2285424502 or more
factor, child, ratio and size checks passed
792 classes agree at depth 24
.
----------------------------------------------------------------------
Ran 1 test in 0.798s

OK
0/792
250/792
500/792
750/792
best 128 nodes 10313676509 leaves 1434908715 example 1580 * 2^64 + 1348640846034425903
76 1434908715
77 1237408725
78 618703392
79 488715491
80 399033293
81 199512264
82 160842227
83 80416889
84 55479095
85 47841066
86 23916869
87 18891836
88 15423222
89 7710641
90 6217532
91 5037787
92 2519420
93 2036090
94 1017522
95 703524
96 606502
97 303295
98 239532
99 195340
100 97705
101 78700
102 39602
103 27179
104 23384
105 11743
106 9303
107 7605
108 3804
109 3103
110 2550
111 1247
112 1024
113 551
114 368
115 318
116 137
117 114
118 93
119 42
120 34
121 17
122 9
123 8
124 5
125 3
126 3
127 2
128 1
129 0
130 0
131 0
132 0
133 0
134 0
135 0
136 0
137 0
138 0
139 0
140 0
141 0
142 0
143 0
144 0
145 0
146 0
147 0
148 0
149 0
150 0
latest drop 471
```
