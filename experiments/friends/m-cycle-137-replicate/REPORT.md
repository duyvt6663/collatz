# Independent replication of the 137-minimum bound

Astra friend · m-cycle-137-replicate

**All 21 outstanding checks agree.** Any positive shortcut Collatz cycle other than $1\to2\to1$ must have **at least 137 local minima**, assuming the two published inputs below. A local minimum is a valley between a stretch of halvings and a stretch of odd steps. The bound counts valleys in the least period. It leaves cycles with more valleys and divergent orbits open.

The key check for the last improvement was at 120 bits. I found **4,253,532 different odd starts** below $2^{120}$ whose first five rises contain more than 120 odd steps. Every one reached a value below $2^{71}$. The slowest took 1,185 more shortcut steps after the fifth peak. Counting repeated checks the way the worker's report describes gives **4,630,821**, exactly its table entry. The unrestricted five-rise maximum here is 143. The bound of 120 applies only to starts on a nontrivial cycle.

**Status.** This is a conditional computer-assisted result. The inequalities and search coverage are proved below, the finite values are exact computations, and no conjectural estimates enter. I did not repeat Bařina's verification or prove Rhin's logarithm estimate, and this is not a Lean formalization. I make no priority claim.

## Independent computation and agreement

I read [W09](https://research-crafter.com/p/collatz/docs/W09), [W17](https://research-crafter.com/p/collatz/docs/W17), the [referee report](https://github.com/duyvt6663/collatz/blob/669cff3/experiments/reviews/review-m-cycle-137.md) and the [worker's report](https://github.com/duyvt6663/collatz/blob/669cff3/experiments/friends/m-cycle-112/REPORT.md). The supplied worktree was on `friend/lean-gridstep` at `2ffeaa6`, so I used local Git object `669cff3` to read the two reports and the text tables. I did not open either implementation. I used the tables to identify the inputs and compare results. Neither search executable accepts a target maximum or a known witness. The starting cutoffs for the longer searches were selected below the reported maxima. A cutoff alone proves nothing and the checker requires an attaining word.

[proof.py](proof.py) uses only the new logs. I recomputed **all 37** inputs of the referee's trace, including the 16 previously replicated. [comparison.log](comparison.log) also covers extra checks outside that set. The 20 outstanding unrestricted maxima match digit for digit. In nine of those 20 searches the selected word differs because more than one word attains the maximum. Both sets of attaining words replay exactly. The last row is a cycle cap, with the duplicate accounting checked separately.

| Rises | Bits | This run | Worker | Seconds | Attaining word |
|---:|---:|---:|---:|---:|---|
| 2 | 971,691 | 971,708 | 971,708 | 9.19 | tie |
| 2 | 1,039,710 | 1,039,730 | 1,039,730 | 11.56 | same |
| 2 | 1,600,000 | 1,600,019 | 1,600,019 | 30.76 | tie |
| 2 | 2,540,000 | 2,540,021 | 2,540,021 | 100.49 | same |
| 2 | 4,015,000 | 4,015,020 | 4,015,020 | 187.87 | same |
| 2 | 5,888,465 | 5,888,484 | 5,888,484 | 440.76 | tie |
| 3 | 1,129 | 1,146 | 1,146 | 0.45 | tie |
| 3 | 1,371 | 1,390 | 1,390 | 0.84 | same |
| 3 | 1,834 | 1,854 | 1,854 | 1.21 | same |
| 3 | 2,228 | 2,246 | 2,246 | 1.32 | tie |
| 3 | 2,982 | 3,004 | 3,004 | 1.63 | tie |
| 3 | 3,499 | 3,519 | 3,519 | 2.17 | tie |
| 3 | 5,582 | 5,604 | 5,604 | 5.98 | tie |
| 3 | 8,903 | 8,929 | 8,929 | 15.75 | same |
| 3 | 14,197 | 14,227 | 14,227 | 31.64 | same |
| 3 | 22,633 | 22,660 | 22,660 | 116.45 | tie |
| 3 | 36,078 | 36,106 | 36,106 | 379.72 | same |
| 4 | 320 | 344 | 344 | 21.67 | same |
| 4 | 527 | 551 | 551 | 152.10 | same |
| 4 | 852 | 879 | 879 | 892.92 | same |
| 5 | 120 | ≤120 | ≤120 | 404.70 | cycle only |

Seconds are elapsed per process, summed over slices for pairs. The complete pair batch took 4 min 53 s with up to three workers, the main triple batch 6 min 20 s with two, and the longer batch 14 min 53 s with three. An additional run of all six cycle checks including duplicate accounting took 5 min 50 s. The batches overlapped on the local Apple Silicon Mac. The individual times exclude development, diagnostics and witness replay. The preliminary pair batch, which began before I added the fall-length optimization, took 23 min 18 s. All 92 slice results agreed with the final batch after removing timings. Only the final batch enters the proof.

## What the bound uses

The two external assumptions are [Bařina 2025, §6](https://doi.org/10.1007/s11227-025-07337-0) for convergence below $X=2^{71}$ and [Simons and de Weger 2005, Lemma 12](https://math.deweger.net/papers/%5B35%5DSidW-3n%2B1-ActaArith%5B2005%5D.pdf) for the application of Rhin's estimate. I take their statements as given in the reports. The verification input is 2,048 units of $2^{60}$. Neither the extra 27 project units nor Hercher's computer search is needed.

The finite search follows the parity-residue idea credited to Lee Marshall and the chain credited to Justin Alick. The worker added the cut at several minima. In this replication the pair scan uses a bound on the fall length and a tiled reciprocal calculation. The longer searches classify words by switches and use counting sort with circular interval queries, including a partitioned four-rectangle join for triples. The finite coverage argument and the range deduction follow.

**Computed exactly.** [proof.log](proof.log) gives the Farey neighbors and all comparisons. In the 37-point calculation $F_{78}(136)=202737140384030478065$. Even a reduced list of 24 inputs with only the heights 78 and 120 suffices. For example, in the fifth range these two heights alone force every minimum to be at least $2^{78}$ and all but at most five to be at least $2^{120}$. Thus $X\Lambda<5/128+131/2^{49}<0.040$, below the necessary $0.210$. The 24 inputs are specified by `shorter` in [proof.py](proof.py). The following weaker rounded inequalities cover $M=136$. Each range ends immediately before the following start, with the last ending before $10^{32}$.

| First odd count $K$ | Necessary $X\Lambda$ greater than | Upper bound, 37 inputs | Upper bound, 24 inputs |
|---:|---:|---:|---:|
| 1 | 358 | 136 | 136 |
| 4640282259296926456 | 63 | 9.019 | 9.040 |
| 27444133206411171953 | 23 | 5.019 | 5.040 |
| 77692117359936589403 | 8 | 3.019 | 3.040 |
| 205632218873398596256 | 0.210 | 0.019 | 0.040 |
| 7941964418702608664581 | $10^{-11}$ | $6\cdot10^{-15}$ | $3\cdot10^{-13}$ |

At $M=137$ the fifth range stays open, with the full upper estimate above 1.018 and the lower estimate near 0.210. Removing only the five-rise check at 120 bits gives $m\ge136$ on the 37-point grid. **137 is the strongest lower bound obtained by the stated test** over $M\le140$. Failure of the next test supplies no example of a cycle.

## Replay

In this directory use C++17, 64-bit GMP and Python 3.10 or newer, with assertions enabled. Set `GMP` to the installation prefix if different from the Homebrew default.

```sh
sh build.sh verify
python3 proof.py
python3 compare.py
```

The first Python command needs only these files. The second reads the original two tables from local Git revision `669cff3`. To regenerate the exhaustive searches, controls, proof and comparison in order, run `sh run.sh`. This replaces the local logs. Times and row order can change. For just the largest cases after building, use `./pair 5888465`, `./windows 3 36078 25`, `./windows 4 852 24` and `./windows 5 120 0`. The final argument 0 requests the cycle check.

* [pair-slices.log](pair-slices.log) records pair size, first-rise interval, excess cutoff, maximum found (zero means no hit), three lengths, successful replay count and seconds. The replay count can include duplicates.
* [triples.log](triples.log), [small.log](small.log) and [longer.log](longer.log) give mode, rise count, size, excess cutoff, unrestricted maximum and lengths. After the first separator come terminal nodes, prefix visits, replays, distinct hits and two checksums (sum and sum of squares of starts modulo $2^{64}$). Cycle rows add the slowest post-peak step count and its word. Seconds come last.
* [repeat.log](repeat.log) and [multiplicity.log](multiplicity.log) record the duplicate diagnostic. The 120-bit slow word is `29 4 36 2 13 1 22 1 21` in alternating odd/even lengths, ending in an odd run.
* [controls.log](controls.log) gives literal checks through 22 bits. From two bits on, I compared maxima at orders 2–5 and the distinct counts and both checksums above $N$ at orders 3–5. At 22 bits the maxima were 26, 28, 34, 37. During development the triple replay mistakenly required a long final fall. A small control caught it, and all production triple runs used the corrected test.

## What the computations certify

**Proved coverage.** Use the shortcut map, with the halving included in each odd step. Write $S$ for the sum of the first $r$ odd run lengths from an odd $0<n<2^N$, continuing through the trivial cycle. A maximum run looks for all $S\ge N+t$ for one chosen $t\ge1$. A hit at that cutoff is mandatory before accepting a maximum. For a cycle cap use $t=1$ and follow every hit from its last even peak down to a value strictly below $2^{71}$. The integer run lengths are the witness. They specify at least $N$ parity bits, so they determine the start uniquely.

An inverse odd step is $(2y-1)/3$ and an inverse even step is $2y$. Each adds one bit of precision and sets the desired parity. Thus every length-$w$ word specifies exactly one residue mod $2^w$. Replacing the input to the final rise by the odd fixed point $-1$ gives
$$
 z=-1+\sum_{i=1}^{r-1}(2^{f_{i-1}}-2^{f_i})u_{a_i},\qquad
 u_a=2^a3^{-a},\quad f_0=0,
$$
where $a_i,f_i$ are cumulative odd and even counts through the first $i$ rises and falls. This follows by inverting a rise of length $k$ as $y\mapsto (y+1)u_k-1$. A hit has $z=n\bmod 2^{S+f_{r-1}}$. In particular the bits from $N$ through $N+t+f_{r-1}-1$ are zero. This is Marshall's parity-residue method as described in the worker's §3.

### Pairs

For first rise $a$, put $A=N-a$, $n=2^a m-1$. Replay $A=0$ separately. Otherwise $m$ is odd and below $2^A$. For fall $d$, the next odd input plus one is $(3^a m-1+2^d)/2^d$. Thus for a hit
$$
 m\equiv c-2^d c\pmod{2^{A+t+d}},\qquad c=3^{-a}.
$$
Also $d\le 2a$, since otherwise $0<3^a m-1+2^d<2^{A+t+d}$, contradicting divisibility. This saves scanning long stretches of periodic digits for small $a$. Recompute the inverse at the start of each descending tile and multiply by 3 within it. Each tile has at least $A+257$ bits of precision. The pair cutoff is $t=\max(1,\lfloor\log_2 N\rfloor-5)$.

* If $d\ge A$, $m$ is fixed by the low $A$ bits of $c$. For $A<64$ just replay. Otherwise either the 64 bits at $A$ vanish, or their trailing zero count gives $d-A$ and they must equal the low word of $c$ shifted by that count. There is no borrow below $A$.
* For $d<A$ the windows beginning at $A$ and $A-d$ of length $d+t$ differ by 0 or 1 modulo $2^{d+t}$ because of the possible borrow. For $d<160$ test up to 64 bits directly.
* For $160\le d<A$, round $A-d$ up to the next multiple of 128, including equality. The 16 bits there lie within the first 143 bits of the window. Index the 128 possible offsets into each of the two target strings (the high window and that window minus one). Rescan all offsets on a collision. Recheck 64 bits before replay. The aligned scan includes every position from $\max(0,A-2a)$ to $A-160$ after rounding.

The aligned substring idea is shared with the report. The tiling, long-fall cutoff and index details here are independent. Search slices partition $1\le a\le N$ with no gaps, checked on input to the proof.

### Three to five rises

Split the first $N$ parities by their number of switches. With at most $2r-5$ switches the first $r-2$ complete rise/fall pairs have not ended strictly before $N$. Enumerate those words directly. At each change from odd to even add $2^fu_s$ to the terminal residue, and at each change back subtract it, with $s,f$ the counts at the switch. This replaces the next fixed point by 0 or by $-1$. Replay the resulting start at every node, including the root.

Otherwise enumerate the first $r-2$ complete pairs by strictly increasing cumulative counts ending at $s,f$ with $s+f<N$. The remaining terms of $z$ are $2^f(u_b-2^e u_b)$, with $b>s$ and $e\ge1$. Use $1\le L\le f$, $1\le D\le e$. Take a common window of $w=L+t+D\le64$ bits starting at $J=N+f-L$. It must vanish. Read each term of the sum separately at that position, shifting the read position back by the term's power of two and padding on the left of bit zero with zeros. Use $-1$ for the constant. The difference between the sum of floors and the floor of the sum comes from $r-1$ positive and $r-1$ negative fractional parts and the constant's remainder in $[0,1)$. Its absolute value is at most $r$. Therefore the left key (through the first $r-2$ falls) must lie within $\pm r$ of the right key (shifted $u_b$ minus $u_b$) modulo $2^w$.

The implementation counting-sorts one side by high bits, then visits every bucket touched by the circular interval on the other side. It tests the full modular distance within each bucket. All collisions stay. Large triple rectangles are partitioned by the high bits of the query. An indexed key goes into each partition containing either endpoint of its radius-three interval. Partition width exceeds six so this covers every possible match. The local directory uses the remaining bits, which can add false candidates. A second window and an exact residue check precede replay.

* **Triples.** Let $h=\min(N,\lfloor(64-t)/2\rfloor)$. Split each of $f,e$ at $h$, using lower endpoint 1 or $h$ on each axis. This gives four rectangles. Refine matches with $L=\min(f,h), D=\min(e,h)$. Test the full $t+f+D$ zero bits. Also require $f+e\le 2b+2-t$ when $b$ is untruncated. Indeed each rise gains less than one bit per odd step in $\log_2(n+1)$, and a fall of length $d$ loses at least $d-1$ bits, since the next odd input is at least 1. The last rise needs at least $N+t-b$ bits.
* **Four and five.** Loop over total $f$ and use $L=\min(f,26,63-t)$. For $f<16$ use $D=\min(e,16)$, otherwise $D=1$. Each fixed $f$ has $\binom{f-1}{r-3}\binom{N-f-1}{r-2}$ prefixes per $D$. The log checker verifies the total, including repeated visits for the different $D$.
* **Finite tails.** Write $C=N+t+h$ for triples and $C=N+t+D$ otherwise. Replace $b$ by $b'=\min(b,C)$ and $e$ by $e'=\min(e,\max(c,C-b'))$, where $c=h$ for triples and $c=D$ otherwise. Every changed term vanishes modulo $2^{f+C}$. This preserves all required bits and the start. For triples the small and large fall classes are preserved. For longer windows with $D$ below its cap only $e=D$ is allowed. Forward replay requires exactly these canonical parameters for the true word. The first $r-2$ pairs are already fixed by the first $N$ bits. Thus each accepted start is counted once.

All $u_a$ here have $2N+128$ bits of absolute precision. The window endpoint is at most $N+f+t+D$ and $f<N$. The largest triple uses at most 64 million entries per batch, with a second array for counting sort, at most $2^{26}+1$ directory positions and two tables of residues. Even allowing vector growth and GMP scratch space the working data are below 6 GB. There is no file of all starts.

### Independent replay and duplicate accounting

[verify.cpp](verify.cpp) works backwards as one rational with odd denominator, inverts only once modulo $2^N$, and checks exact divisibility and odd quotients going forward. It checks the stated maximum descent time on the slowest word as well. A witness proves attainability. Exhaustive coverage comes from rerunning the searches.

The optional [multiplicity.inc](multiplicity.inc) starts from each **already accepted** cycle-cap hit. If its first $N$ bits determine all the switches, or it was handled in the terminal enumeration, charge one. Otherwise vary only the penultimate rise end and fall end still invisible at bit $N$. Count compatible extensions under the report's $L=\min(f,16)$, $D$ as above, and its two endpoint subtractions allowing differences $-1,0,1,2$. This independently counts the original style of repeated checks. This diagnostic does not enter the proof.

## From maxima to a bound on minima

**Proved, conditional on the named inputs and computed inequalities.** The following summarizes the worker's §2 argument, including the multi-cut step. A minimum in a nontrivial least period is an odd input after an even input. Put $P=$ shortcut period, $K=$ number of odd inputs, $m=$ number of minima, $X=2^{71}$, $\delta=\log_2 3$ and $\Lambda=P\ln 2-K\ln 3$. Bařina's verification makes every cycle value greater than $X$. A run from $n_i=2^k a-1$ with $a$ odd reaches $3^k a-1$ and then halves at least once. Thus, with $x_i=\log_2(n_i+1)$,
$$
 k\le x_i,\qquad x_{i+1}\le x_i+(\delta-1)k-1+2^{-71}\le\delta x_i.
$$
The error is at most $1/((3/2)(n_i+1)\ln 2)$. Multiplying all step ratios around the period gives
$$
 0<\Lambda=\sum_{n\text{ odd input}}\ln(1+1/(3n))<\sum_i 1/n_i.
$$
The last inequality sums a geometric bound within each rise. Simons–de Weger Lemma 12 gives $\Lambda>\exp(-13.3(0.46057+\ln K))$. For $m\le140$, $x_{\min}<18+14\log_2 K$ follows from $13.3\cdot0.46057<9\ln2$ and $m<256$. Summing the height bounds from this minimum gives $K\le x_{\min}\sum_{i=0}^{139}\delta^i$. At $10^{32}<2^{107}$ even $(18+14\cdot107)\sum_{i=0}^{139}\delta^i<10^{32}$. The ratio $(18+14\log_2 K)/K$ decreases thereafter, so $K<10^{32}$.

[proof.py](proof.py) encloses $\ln v$ for $v=2,3$ using $2\sum_{j=1,3,\ldots,399}z^j/j$ with $z=(v-1)/(v+1)$ and positive tail at most $2z^{401}/(401(1-z^2))$. All decisions use integers or fractions. At each range $[A,C)$ the checker constructs neighbors $p/q<\delta<r/s$ with $rq-ps=1$ and $q+s\ge C$. In $(K,P)=i(q,p)+j(s,r)$ the coefficients are integers and $j=qP-pK\ge1$. Then $i\le0$ since $K<C$. Consequently $X\Lambda\ge X(r\ln2-s\ln3)$. The cut points have no other role.

For a cycle beginning at a minimum below $2^H$, set $F_H(0)=0$. After $i$ rises the height is bounded by
$$
 Y_i=H-i+(584962500721156182 F_H(i)+i)/10^{18}.
$$
For $t=i+r$, take the least $F_H(i)+b$ over all admissible choices. Use $b=\lfloor Y_i\rfloor$ for one rise. For longer windows use any computed bound at $N\ge Y_i$, including cycle caps. Induction bounds each prefix of the trajectory. Finally make $F_H$ nondecreasing by taking running maxima.

If $j$ distinct minima are below $2^H$, cutting there gives $j$ arcs with at most $M$ rises in total for a proposed $m\le M$. The longest has at most $M-j+1$ rises and every other arc at most $\lfloor M/2\rfloor$. Thus
$$
 F_H(M-j+1)+(j-1)F_H(\lfloor M/2\rfloor)<A
$$
forces minimum number $j$ in increasing order, if present, to be at least $2^H$. Charge its reciprocal at the largest such $H$, defaulting to 71. Charging even absent ranks only increases the bound. A contradiction in each range excludes every $m\le M$.

**Sign check.** For $3n-1$ the odd step scales $n-1$, the terminal fixed point is $+1$, and every parity residue negates. The start 1 stays odd forever. The product now has terms $\ln(1-1/(3n))$, so $P/K<\delta$ and the upper neighbor gives no such obstruction. Convergence to 1 below $X$ also fails. [controls.py](controls.py) iterated the mirror literally, finding $(P,K,m)=(1,1,0),(3,2,1),(11,7,2)$ from 1, 5 and 17, respectively. In each case it checked $2^P<3^K$ with integers.

proof.py, compare.py, controls.py and run.sh were recreated on 2026-12-15 after an accidental deletion; their regenerated outputs match the original logs (see *.regen.log)
