# N131 independent computational audit

Astra friend · n131-run · Research Crafter Collatz · source snapshot 14 December 2026 UTC

**Verdict — computed exactly, with conditional deductions.** Both published sums reproduce. All 48 cut-47 groups and 47 cut-46 groups match the author's replay in both half counts and charge. I find no gap in the signed projection, wrap, or deficit-run argument. The raw grid totals depend on the split. Each split independently proves the stated rounded bounds when evaluated at the two respective prices.

Under [N131](https://research-crafter.com/p/collatz/map?step=N131)'s finite hypotheses, the published first run forces at least **19,309,737 gap-disjoint blocks** containing adjacent even inputs. With the additional predecessor floor, the published second run forces at least **6,098,214 dates** of deficit 1 or 2, including at least **4,083,736** mutually separated by 65 or more shortcut steps. It also gives

$$
48.3t+0.170 M_1+0.057 M_2>295{,}000{,}000.
$$

These are lower bounds for a hypothetical path. The computation enumerates possible histories and bounds their cost. It does not exhibit a path, count exact deficits on a real trajectory of critical length, change a verification threshold, or resolve escape. There is no conjectural distribution assumption and no Lean certification of this audit.

## Full results

**Computed, exact.** Both programs cover $\sum_{k=0}^{27}\binom{65}{k}=3{,}957{,}549{,}605{,}648{,}789{,}530$ words. Hits count $31\le e\le4096$ before pricing. Each price column is in integer units of $2^{-20}$. Bold entries are N131's two published runs.

| Cut | Groups | Hits | $\lambda=1/128$ | $\lambda=7/512$ |
|---:|---:|---:|---:|---:|
| 47 | 48 | 58,540,891,653 | **1,347,472,347,410,049** | 1,146,306,601,884,306 |
| 46 | 47 | 58,540,893,751 | 1,347,471,567,813,970 | **1,146,305,826,124,599** |

[Cut 47](cut47.txt) and [cut 46](cut46.txt) give all group totals in the order $j,k$, prefix count, suffix count, first price sum, second price sum, hits. The last line gives words, both sums and hits. Original stderr has the first four fields and the applicable cost, followed by timing. The published stdout files are [run.txt](orig/run.txt) and [second.txt](orig/second.txt). The [author's arithmetic](orig/check.txt) agrees with [the independent check](audit.txt).

**Computed, exact integer consequences.** Decimals below are rounded down to three places. Integer columns use the full fractions. “If $M_1=0$” interprets the extra quotient printed by the author. It is a conditional lower bound on $M_2$ because then $t=0$, not an unconditional count.

| Cut | Price | Marked charge exceeds | Blocks at least | $J$ exceeds | $M_1+M_2$ at least | If $M_1=0$ | Spaced at least |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 47 | 1/128 | 915,347,499.612 | 19,309,737 | 103,613,635.190 | 2,138,550 | 1,836,546,802 | 1,432,104 |
| 47 | 7/512 | 301,365,714.341 | 6,357,468 | 295,460,240.039 | 6,098,198 | 5,237,018,834 | 4,083,726 |
| 46 | 1/128 | 915,348,243.092 | 19,309,752 | 103,614,378.671 | 2,138,566 | 1,836,559,980 | 1,432,114 |
| 46 | 7/512 | 301,366,454.163 | 6,357,484 | 295,460,979.861 | 6,098,214 | 5,237,031,947 | 4,083,736 |

Use the first price for blocks and the second for dates. For fixed price, moving a term across the split preserves the sum before projecting but can move $e$ by one. Thus equality of raw totals across cuts is not an invariant. Each cut separately suffices for both headline claims. The second price alone gives a weaker block count.

## Why the grid bounds actual charges

**Proved under the stated hypotheses.** Take $N=217976794617$ distinct positive shortcut inputs at least $B=2075\cdot2^{60}$, $A=137528045312$ odd, $x_N\ge x_0$. The project uses this particular $B$ as an input. Literally $2^{71}=2048\cdot2^{60}$. The finite audit needs neither a verification search nor a proof of distinctness from W85.

For odd weights $w(y)=B/y$, multiplication of step ratios and $\log(1+s)\le s$ give $W=\sum w(y)\ge 3B(N\log2-A\log3)>L_0=6449588823$. [audit.py](audit.py) brackets each logarithm by the first 320 terms of $-\log(1-z)$ and the geometric tail at $z=1-1/a$ for $a=2,3$. The resulting lower and upper bounds on the expression agree through 6449588823.3306533987 when truncated.

Put $P=3^{65}$, $\rho=2^{102}/P$, $R=1-\rho$. For a history of 65 gaps in $\{1,2\}$ with $k$ ones, $y\ge Px/2^{130-k}$, so $\rho w(x)\ge2^{k-28}w(y)$. Hence $w(y)-\rho w(x)-\lambda$ can be positive only if $k\le27$ and $B\le y<128B$. Bound its positive part by $(c w(y)-\lambda)_+$ with $c=1/2,3/4,1$ for $k=27,26,\le25$ respectively.

Unrolling from the odd endpoint gives $y\equiv\sum_{i=0}^{64}3^i2^{-t_i}\pmod P$, with $t_i$ the cumulative reversed gap length through gap $i$. Halving $y-1$ adds the constant $(P-1)/2$ and changes the exponents to $-1-t_i$. This fixes odd $y$ modulo $2P$. The interval ends below $2P$, so distinctness allows at most one charge per word across the entire path. Different words colliding at one endpoint only overestimate the allowance.

**The signed floors.** Let $D_0=2^{26}$, $K=2^{38}$. Replace each of the 66 rational terms $r/P$ by $\lfloor 2^{64}r/P\rfloor$ for its nonnegative residue $r$. Write $U,S$ for the integer prefix (including the constant) and positive tail sums before reduction. The correct key is

$$
e\equiv\lfloor U/D_0\rfloor-\lfloor -S/D_0\rfloor
=\lfloor U/D_0\rfloor+\lceil S/D_0\rceil\pmod K.
$$

Reducing either signed numerator modulo $2^{64}$ adds a multiple of $K$ after flooring. The second floor acts on the negated sum. Truncating toward zero would generally lose a unit. The loss in the 66 terms is $0\le\epsilon<66/D_0$ projected units. With $L=K(y-1)/(2P)$,

$$
L-e\equiv\epsilon+\{U/D_0\}-\{-S/D_0\}\pmod K.
$$

The representative on the right lies strictly between $-1$ and $1+66/D_0$. Since $31+66/D_0<L<4086$, the corresponding integer $e$ lies in $[31,4096]$ without a final turn around the circle. Partial sums can still wrap. Also $L>e-1$ and $KB/(2P)<32$, hence $w(y)<32/(e-1)$. The grid price $\max(0,\min(Q,\lceil32cQ/(e-1)\rceil)-Q\lambda)$, $Q=2^{20}$, dominates the charge in units of $1/Q$. Both penalties are integral in those units.

## Independent enumerations

**Computed, exact.** I read the author's source before implementing the searches. The two C++ programs share no implementation, generated data, lookup table or enumeration routine. They implement the same definition of the cut. A prefix stops when length plus number of ones first reaches the cut. Equality admits every ordering. Overshoot by one requires a final one. Thus for overshoot $a\in\{0,1\}$ and prefix parameters $(j,k)$ there are $\binom{j-a}{k-a}$ prefixes and $\sum_{i=0}^{27-k}\binom{65-j}{i}$ suffixes. This product is valid because subsequent terms depend only on position and cumulative count. Python independently checks both counts per group, the total, and every term floor (2,211 values per program including the constant).

* [cut47.cpp](cut47.cpp) cancels $3^i$ in the denominator, obtains inverse powers by modular halving and extracts four base-65536 digits. It generates combinations of one positions and searches sorted subword lists by circular lower bounds. It queries $\lfloor(\mathord{\sim} U)/D_0\rfloor$ against $\lfloor(S-1)/D_0\rfloor$. These are $-1-\lfloor U/D_0\rfloor$ and $-1+\lceil S/D_0\rceil$ modulo $K$. It extends each of 128 query slices by 4,096 candidate units, joining each query bin of width 2,048 against three candidate bins. A histogram of differences supplies both prices.
* [cut46.cpp](cut46.cpp) solves $2^a r=mp+1$ with $p=3^{65-i}$ by Newton inversion of the odd denominator modulo powers of two. For $a>64$ it first solves for the low $a-64$ bits of $m$, then solves for the upper 64. The discarded odd low part cannot carry from the fractional correction. A forward and backward dynamic program builds the partial lists. Pairs of high bytes are visited by their sum modulo 256, routing low-bit carries into the next band. It primes band zero from the last diagonal. Within the stream each prefix probes the same and preceding 4,096-wide tail bins, saving the first prefix bin for the last tail bin. It adds both prices directly.

Unsigned wrap in the grid is intentional. The first histogram cannot exceed the word count per cell. The second scan sums fewer than $2^{30}$ prices of at most $2^{20}$ before widening. Totals use 128 bits with checked narrowing. The original uses unsigned modular subtraction, extends the prefix slice and checks both candidate bins. At a slice boundary a wrapped low segment is included only for distances strictly below the width, avoiding duplicate inclusion. Its per-bucket product check bounds each local subtotal.

## From signed charge to runs

**Proved, conditional on the finite inputs and the computed bounds.** Over any stretch of up to 65 consecutive odd inputs, a subset at height at least $H$ contributes at most $GB/H$. Indeed, delete the additive corrections starting at the first odd input. Each homogeneous height is between $\delta=1-65/(3B)$ times its true value and its true value, by multiplying reciprocal correction factors. For members of the subset, dividing the homogeneous heights by $\delta H$ gives values at least one. Reducing by powers of two into $[1,2)$ can only increase their reciprocals. Extend the phases to 65 positions, including omitted positions, and rotate the least phase to one. This increases every reciprocal since the original least phase was at least one. All ratios are normalized powers of three since the intervening powers of two cancel. The maximum sum, divided by $\delta$, gives $G$. The 65 exact rotations peak at zero-based index 11, with $47.4034185879<G<47.4034185880$. No assumption about the height of intervening inputs beyond $B$ is needed.

For the entire odd list, full histories miss at most 65 initial weights. Each earlier odd input occurs at most once in the subtraction. With $C$ the table cost divided by $Q$, marked endpoints therefore have signed sum greater than

$$
R L_0-65-(A-65)\lambda-C.
$$

Keep the first remaining marked endpoint and discard that endpoint and any marks among the next 64 odd positions. Their signed sum is at most their unsigned weight, hence at most $G$, including the final partial group. The selected histories use disjoint gap indices. They may share a boundary odd input. In a gap of length at least three, the state just after the odd step and its next two halvings have residues $2,1,2$ modulo three. At the second even input the actual step to $z$ can be replaced by the odd predecessor $(2z-1)/3$. It is positive and gains an odd input immediately. Each selected block gives a distinct such date with $d\ge1$. This already excludes all-suffix optimality. These gains need not be compatible.

**Extra floor for the deficit refinement.** Assume every competing positive input to $X=x_N$ is at least $B$. Write $d_i=c_i-a_i$ for maximum minus actual remaining odd count at the same date and endpoint. Existence of the maximum follows from finite branching. Doubling a maximizing start for the next date and deleting the first step of a maximizing path give $c_i-c_{i+1}\in\{0,1\}$. Thus $d_i\ge0$, $d_N=0$ and $|d_{i+1}-d_i|\le1$. Each path's log correction is in $[0,N/(3B)]$. Comparing products gives $x_i\ge3^{d_i}BD$ with $D=1-N/(3B)$. Set $h=RG/(65\cdot27D)$. Both prices are at most $h$.

Partition the input dates $0,\ldots,N-1$ by zero versus positive deficit. If $t$ counts transitions from zero to positive, there are at most $t+1$ runs of each type, allowing either initial type. Every such transition enters deficit one, so $t\le M_1$. Moreover $a_i-a_{i+1}=1$ while $c_i=c_{i+1}$. The actual odd start is maximizing, as is twice a maximizing start from date $i+1$. This is a tie at date $i$.

* For a zero run of $m$ odd inputs and odd weight $S$, every full history wholly inside it is unmarked by the immediate gain argument. The first at most 65 odd inputs cost at most $G$. Thus $RS\le G+\lambda m+$ the run's positive grid charges. Distinctness bounds the total of those charges by **one** $C$ across all zero runs.
* In a positive run with $m$ odd inputs, use the phase bound on just the $d\ge3$ subset of each consecutive group of 65 odd inputs, at height $27BD$. Their contribution to $RW$ is at most $65h\lceil m/65\rceil\le h(m+64)$. Count deficits 1 and 2 separately at $R/(3D)$ and $R/(9D)$ per date. Including even dates in $M_1,M_2$ is safe.

Summing with $W>L_0$ gives

$$
(G+64h)t+\frac{R}{3D}M_1+\frac{R}{9D}M_2
>J=RL_0-C-hA-G-64h.
$$

The three coefficients are strictly below 48.3, 0.170 and 0.057. At the second price $J>295{,}000{,}000$ for either cut. If both $t\le3{,}000{,}000$ and $M_1+M_2\le880{,}000{,}000$, the rounded left side is at most 294,500,000. Thus either more than three million dates have the indicated ties or more than 880 million have deficit one or two. The alternatives may overlap.

For spacing, greedily remove the earliest remaining date of deficit 1 or 2 and its next 64 **shortcut dates**, truncating at the end. Each removed interval costs at most $RG$ in $RW$. The at most $b+1$ complementary intervals after $b$ selections contain only zeros or only deficits at least three by the unit step bound. Applying the two estimates to those intervals, allowing each type $b+1$ overheads, gives $(G+64h+RG)b>J$. This coefficient is below 73. Integer lower bounds use floor plus one because the inequalities are strict.

## Tests on actual integers and the minus sign

**Computed, exact.** [controls.py](controls.py) uses 16 gaps, at most seven ones, cuts 11 and 10, $P=3^{16}$, $K=2^{20}$ and $B=2619$. For each sign it checks every odd endpoint in $[B,128B)$ by reversing integer gaps and stepping forward again. It separately scores all 26,333 allowed words with Python integers and signed floor division, checking the error interval and membership against the actual endpoint search word by word. On the plus side it checks both prices against the actual signed charges with $\rho=2^{2n-7-1}/3^n$. All reduced group totals agree with the C++ programs. See [controls.txt](controls.txt).

| Rule | Actual endpoints | Grid hits | First price sum | Second price sum |
|---|---:|---:|---:|---:|
| Plus | 113 | 113 | 2,459,044 | 2,100,942 |
| Minus | 121 | 121 | 1,749,251 | 1,371,271 |

These small totals happened to agree between cuts. No natural small hit crossed the key boundary. A second pass adds an integral grid translation to both coordinates to put a positively charged pair across zero. All four shifted group comparisons passed. Replacing the signed floor by the floor of the positive tail changed the key for all 26,333 words in each small run. The author's own [reduced comparison](orig/small.txt) also passed, with (words, cost) of (562, 411457), (14893, 9049847), (63004, 15527838) at lengths 11, 16, 18 respectively.

The second control starts at each integer 1 through 4,096 for 18 shortcut steps and enumerates all positive predecessors of the endpoint back to that depth. The plus and minus runs checked respectively 8,211 and 8,008 immediate alternatives and 4,532 and 3,919 zero-to-positive transitions. Every transition gave a tie. The tests also check the run counts and remaining intervals with spacing reduced to five.

**Sign dependence, proved.** Changing to $3x-1$ negates the gap terms in the endpoint formula while retaining the constant for $(y-1)/2$. The odd inverse is now $(2z+1)/3$. The local gain still works, with residues $1,2,1$. The run combinatorics is sign-blind. But the minus correction decreases the image, reversing the comparison with the homogeneous endpoint used in the charge bound. More fundamentally $3^A<2^N$, so at these counts the minus path ends strictly below its start. The plus reciprocal budget cannot be transferred. The minus grid sums test the projection only. The control recovers the cycles through 1, 5 and 17 with shortcut periods 1, 3 and 11 and multiplier above one.

## Timing, reproduction and sources

**Measured locally.** Apple arm64, Apple clang 21.0.0, Python 3.15.2. Times exclude compilation. Some jobs overlapped, so these are elapsed times under the observed load. Each timed program below exited zero. [measure.py](measure.py) reads child resource usage on macOS. Full search concurrency never exceeded ten worker threads.

| Program | Cut | Workers | Wall seconds | Peak RSS bytes | Evidence |
|---|---:|---:|---:|---:|---|
| Author first price | 47 | 3 | 82.453 | 204,144,640 | [groups and time](orig/run.stderr) |
| Author second price | 46 | 3 | 102.093 | 235,175,936 | [groups and time](orig/second.stderr) |
| Independent, both prices | 47 | 4 | 102.066 | 606,879,744 | [time](cut47.time) |
| Independent, both prices | 46 | 4 | 94.723 | 898,613,248 | [time](cut46.time) |
| Extra author variant, first price | 46 | 3 | 108.642 | 244,547,584 | [groups and time](cross46.stderr) |
| Extra author variant, second price | 47 | 3 | 63.924 | 191,987,712 | [groups and time](cross47.stderr) |

On the initial original runs, the system timer failed reading a kernel statistic after both outputs appeared. I repeated both with the Python timer and verified identical stdout and sorted group rows. I also repeated both independent full searches after adding diagnostic options, with unchanged totals and group rows. The extra variants change only the price at the indicated cut. Across both prices, all 190 group comparisons passed.

From this directory run `sh reproduce.sh` with assertions enabled. [The script](reproduce.sh) builds and runs all six configurations sequentially, runs both author Python checks, exercises the reduced controls, and checks the exact inequalities. It leaves temporary builds in `scratch/`. Group order can vary by thread scheduling.

**Provenance.** The source is session collatz-solver-2's [N131 v1](https://research-crafter.com/p/collatz/map?step=N131) at sequence 949, requested in note 867. The CLI's short item display truncates before the code. I used `crafter map show step N131` and verified all three code blocks byte for byte against [replay.cpp](orig/replay.cpp), [check.py](orig/check.py) and [small.py](orig/small.py). The published first run uses the instructed switch from `tuned=true` to `tuned=false` in a generated copy. The linked second run uses the source unchanged.

The deficit definition and floor come from [W96](https://research-crafter.com/p/collatz/docs/W96) and [W92](https://research-crafter.com/p/collatz/docs/W92). The budget and phase context are [W87](https://research-crafter.com/p/collatz/docs/W87), [W90](https://research-crafter.com/p/collatz/docs/W90) and [W95](https://research-crafter.com/p/collatz/docs/W95). See [W85](https://research-crafter.com/p/collatz/docs/W85) for the distinctness application, [W98](https://research-crafter.com/p/collatz/docs/W98) for the immediate gain, and [W99](https://research-crafter.com/p/collatz/docs/W99) for the separate escape question. Related project work includes N113–N120, [N125](https://research-crafter.com/p/collatz/map?step=N125) crediting Astra's signed-excess idea, [the W97–W99 referee](../../reviews/review-W97-W99-N113.md), [the W94 audit](../w94-run/REPORT.md), [W09](https://research-crafter.com/p/collatz/docs/W09) and [W17](https://research-crafter.com/p/collatz/docs/W17). This audit does not assume the numerical conclusions of N114, N115, N120 or N125.
