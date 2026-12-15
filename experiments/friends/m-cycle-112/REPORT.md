# Can C07 be raised to 112 local minima?

**Yes.** A loop other than 1 → 2 → 1 would need at least 112 valleys. There is a short certificate for this specific question. It uses just 17 finite maxima, takes about three seconds to replay here after compilation, and needs no result from an unrefereed paper or software project. Longer runs give stronger bounds below.

The idea is to count how many odd steps a loop could fit between visits to small numbers. The arithmetic of a loop sometimes requires several such visits. Cutting at all of them leaves less room for a long climb. This lets us rule out whole ranges of odd counts at once.

**Status.** Proved inequalities plus exact local computation, conditional on the published verification and logarithm bound. This is an independent computer-assisted argument, with no claim of peer review, Lean verification or priority. It does not settle cycles with arbitrarily many valleys or divergent orbits.

**The largest certified lower bound in this run is $m\ge137$.** The requested two- and three-rise method alone gives **$m\ge129$** on the larger grid. The extra eight come from independently testing longer windows, including a descent check that applies only on a cycle. All six rows below use the same published inputs. The external tables serve as cross-checks. All finite rise bounds used in the proof were computed here.

| Recomputed bounds used with the rank argument | Excluded through | Required minima |
|---|---:|---:|
| Alick's 97 pair points | 103 | 104 |
| Marshall's full Lean grid, 105 pairs and six triples | 114 | 115 |
| Extended pairs and triples | 128 | 129 |
| Add unrestricted four-rise bounds | 133 | 134 |
| Add four-rise descent checks | 134 | 135 |
| Add five-rise descent checks | **136** | **137** |

[certificate.log](certificate.log) gives every comparison, including the next unresolved case for each row. These are the frontiers of the stated finite tests. No optimality over possible refinements is claimed. In the project's notation this supports `VerifiedBelow (2^71) → NoMCyclesUpTo 136` as a computer-assisted result. No Lean file or map item was changed.

**Where the longer calculations matter.** In row 5 of the range test below, at $M=128$ the pair and triple grid gives $F_{74}(128)=202737157568145387190$, below the required $205632218873398596256$. At $M=136$ the larger proof uses the five-rise caps at 78 and 120 bits, then four-rise bounds at 198, 320, 527 and 852 bits, eight triples, ten pairs and 66 single rises. It gives $F_{78}(136)=202737140384030478065$. For this same row the rank test gives the first two heights at least 78 bits, the next three at least 81 and the rest at least 120. Hence $X\Lambda<0.019$, where a cycle would need more than 0.210. All other ranges also close. At 137 the upper bound in this row rises above 1. The count pair $(K,P)=(205632218873398596256,325919355854421968365)$ fits the resulting gap test. It is a numerical candidate only.

## Inputs and conventions

* **Published computational input.** [D. Bařina, J. Supercomputing 81, 810 (2025), §6](https://doi.org/10.1007/s11227-025-07337-0) gives convergence below $X=2^{71}=2048\cdot2^{60}$. Equality at $X$ is trivial by halving. C06 explicitly identifies the extra 27 units in $2075\cdot2^{60}$ as live project data. I used 2048 throughout the proof and ran 2075 separately for comparison. The verification itself was not repeated.
* **Published analytic input.** [J. Simons and B. de Weger, Acta Arith. 117 (2005), pp. 55 and 61](https://math.deweger.net/papers/%5B35%5DSidW-3n%2B1-ActaArith%5B2005%5D.pdf). Lemma 12 applies G. Rhin, *Approximants de Padé et mesures effectives d’irrationalité*, Progr. Math. 71 (1987), pp. 155–164, proposition on p. 160. Corollary 13 bounds the least element. The verified minimum more than meets their size hypothesis. Theorem 3 is used for calibration and the optional shape list.
* **Calibration and attribution.** [C. Hercher, JIS 26 (2023), Article 23.3.5, v3](https://arxiv.org/pdf/2201.00406v3) and the [14 June 2026 corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf). The rise proof below needs none of Hercher's computer searches. The auxiliary calibration uses his published estimates as indicated.
* **Sources of ideas and comparison data.** [Justin Alick](https://github.com/justinalick/collatz-m-cycles-101-lean/tree/d18959450f9acb5c0fa8c54310bc799a636d7db4) introduced the pair bound and chain. [Lee Marshall, METHOD](https://github.com/LeeMarshall1113/collatz-m-cycles/blob/4c5dfafd793e408578ef41d1608aee876587e40d/METHOD.md) gives the triple and longer bounds, parity residues and joins. I used their ideas, wrote the programs here independently, and used my own cut-at-several-minima argument below. No external code is included. Project context came from W09, W17, C06, C07 and the two referee reports [W139/W140 §6](../../reviews/review-cycle-route-W139-W140.md) and [N189](../../reviews/review-cycle-N189.md).

Use the shortcut map $T$ of [Collatz/Statements.lean](../../../Collatz/Statements.lean) (called $T_1$ there). Every odd step $(3n+1)/2$ increases and every even step halves. Thus the project's strict local minima are exactly the odd terms immediately after an even term. Use a least period $P=K+L$, with $K$ odd and $L$ even inputs. There must be both kinds. Let $m$ be the number of minima, $n_i$ those minima in cyclic order, $k_i$ successive odd run lengths and $\ell_i$ successive even run lengths. They are positive and $\sum k_i=K$. All logarithms without a base are natural. Write $\delta=\log_2 3$, $g=\delta-1$, $x_i=\log_2(n_i+1)$ and $\Lambda=P\log 2-K\log 3$.

## 1. Calibration at 704 units — computed exactly

[calibration.py](calibration.py) implements Definition 4, Theorems 16, 21 and 23 and Lemma 22. The run log is [calibration.log](calibration.log). The last column is the exact first denominator in the resulting open interval for $P/K$. The displayed widths are rounded out for reading.

| $m_2$ | input lower bound for $K$ | certified width at most | first denominator |
|---:|---:|---:|---:|
|47|7e11|6.805e−32|5,267,319,278,509,397|
|67|5.2e15|5.067e−36|397,560,349,370,386,783|
|77|3.97e17|3.958e−38|4,640,282,259,296,456|
|82|4.64e18|2.237e−39|27,444,133,206,411,171,953|
|86|2.74e19|2.235e−40|77,692,117,359,936,589,403|
|88|7.76e19|5.147e−41|205,632,218,873,398,596,256|
|91|2.05e20|9.315e−44 with the shift below|7,941,964,418,702,608,664,581|

**All seven $K$ bounds match.** For $X_0=704\cdot2^{60}$ start from $K\ge1$ and apply $0<P/K-\delta<m/(X_0K\log2)$ twice with $m\le91$. This already gives $K\ge326267455807135$, so we may weaken to the printed seed. This avoids relying on Hercher's reference [12], a 2010 preprint. The published 2005 Theorem 3(b–d) handles the small cases and gives the needed upper ceiling $1.4784\cdot91\delta^{91}<2.2\cdot10^{20}$.

**Proved calibration rule.** Put $G_s=1+\delta+\cdots+\delta^{s-1}$ and $v=sK/(mG_s)$. For $s=m_2$ the premise is $v\ge\log_2(162X_0/97)$. Bound $P/K-\delta$ by the following expression divided by $3K\log2$.

$$
 A(m-s)+\frac{3}{2^v-1}+\frac{3(s-1)}{(2^v-1)^\delta},
 \qquad
 A(j)=\begin{cases}
 0&j=0,\\
 3/X_0&j=1,\\
 (97j+73)/(54X_0)&j\ge2.
 \end{cases}
$$

Here $A$ is the consecutive-block estimate from Theorem 14 and Remark 7. I use the 73 in the theorem statement. The original p. 14 inference about later minima has the inequality in the wrong direction. In the corrigendum argument, maximize the sum of **heights** of $s$ successive minima. It is at least $sK/m$ by cyclic averaging and $x_i\ge k_i$. Comparing the preceding window gives the wrap inequality $x_{\rm first}\le\delta x_{\rm last}$, using Lemma 20. Relax strict inequalities to weak ones. Scale down to sum exactly $sK/m$ to increase the decreasing reciprocal sum. On this compact slice with nonnegative coordinates and cyclic $x_{i+1}\le\delta x_i$, no coordinate can vanish. A vertex must have at least $s-1$ tight growth constraints. All $s$ cannot be tight. Thus the vertex coordinates are a rotation of $(v,\delta v,\ldots,\delta^{s-1}v)$. Convexity of $3/(2^x-1)$ gives the bound. For smaller $m$ use $s'=\min(s,m)$, which only increases $v$, shortens the tail and reduces the complement.

**One discrepancy in the printed width.** The unshifted last formula at $K=2.05\cdot10^{20}$ gives about $1.45\cdot10^{-43}$, exceeding the printed $1.11\cdot10^{-43}$. Even using the full preceding denominator, the first summand alone is too large. The script checks this by $v<75.6$ and $2^{-0.6}>0.659$. The conservative unshifted calculation still gives exactly the printed final denominator. To recover the printed width too, use $x_{i+1}-1\le\delta(x_i-1)$, immediate from the one-block estimate in §2 with the error enlarged to $2^{-69}$ at 704 units, since $1-2^{-69}>\delta-1$. For $s=m$ repeat the vertex argument with $x_i-1$, replacing $v$ by $1+(K-m)/G_m$. The next vertex height is at least $1+\delta(v-1)$ for this shifted $v$. With $h=\lfloor v\rfloor$, its denominator is at least $3^{h-1}$, exactly the conservative tail used in the script. This also works for the unshifted case. The shift is my repair, separate from the published corrigendum.

**Corollaries.** All ten finite rows and the all-$m$ row of Corollary 24 pass. For the broad ranges the code takes Corollary 19 as published and iterates the denominator step. For Corollary 29, $1536\cdot2^{60}=3\cdot2^{69}$ suffices by Hercher's published search, and the final analytic conversion at 3781 units gives $K\ge137528045312$. I did not reproduce the five-week search at 1536 or re-audit the Corollary 19 enumeration. Neither is a premise of the grouped exclusion.

**Arithmetic.** For $t=1/3,1/5$, sum $2\sum_{j=1,3,\ldots,253} t^j/j$ with remainder at most $2t^{255}/(255(1-t^2))$. These enclose $\log2$ and $\log(3/2)$. Outward rational rounding at scale $10^{110}$ encloses $\delta$ and upper-bounds $G_s$. For the first-denominator test, walk mediants between determinant-one neighbors of $\delta$. Any interior fraction has denominator at least the sum of the neighbors' denominators since its vector is a positive integral combination. Assert both interval comparisons at every ambiguous step. All decisions use integers or rationals. Floats only format diagnostics.

## 2. Rise and cycle inequalities — proved

Write $n_i+1=2^{k_i}a_i$ with $a_i$ odd. Repeated odd steps multiply the translated variable $n+1$ by $3/2$. The peak $3^{k_i}a_i-1=2^{\ell_i}n_{i+1}$ is even. This proves $k_i=v_2(n_i+1)\le x_i$ and
$$
 2(n_{i+1}+1)\le(3/2)^{k_i}(n_i+1)+1,
 \qquad x_{i+1}\le x_i+g k_i-1+2^{-71}.
$$
Indeed the logarithmic error is at most $1/((3/2)(n_i+1)\log 2)<2^{-71}$. This yields $x_{i+1}\le\delta x_i$.

Multiply the step ratios around the loop, then sum by runs as in Hercher Remark 7 and Theorem 16. Each successive odd input in a run exceeds $3/2$ times its predecessor. Consequently
$$
 0<\Lambda=\sum_{n\ \mathrm{odd\ input}}\log(1+1/(3n))
 <\sum_{i=1}^m\frac{1-(2/3)^{k_i}}{n_i}<\sum_{i=1}^m\frac1{n_i}\le m/X.
$$

**Rhin ceiling.** By Simons–de Weger Lemma 12, $\Lambda>\exp(-13.3(0.46057+\log K))$. Thus $n_{\min}<m\exp(13.3(0.46057+\log K))$ (Corollary 13). For $m\le140$ this gives $x_{\min}<18+14\log_2 K$ since $13.3\cdot0.46057<9\log 2$ and $140<256$. Starting at the least minimum,
$$
 K\le\sum_i x_i\le x_{\min}G_m.
$$
So $K<10^{32}$. Indeed $G_{140}(18+14\cdot107)<10^{32}<2^{107}$, and $(18+14\log_2 K)/K$ decreases on that ray. This deliberately loose ceiling avoids any numerical root-finding.

**Alick and Marshall's chain, in cumulative form.** Define $B_r(N)$ as the largest sum of the first $r$ odd run lengths starting from a positive odd $n<2^N$. Continue through the trivial cycle if reached. At a minimum with $x_i\le N$, $r$ runs consume at most $B_r(N)$ odd steps, and the height grows by at most $g B_r(N)-r+r2^{-71}$. For a given initial height cap $H$, let $F_H(t)$ bound the odd steps of the next $t$ runs. Start with $F_H(0)=0$. For each $i=t-r\ge0$ form
$$
 Y_i=H-i+\frac{584962500721156182 F_H(i)+i}{10^{18}}.
$$
This rounds the summed height inequality upward. For $r=1$ use $b=\lfloor Y_i\rfloor$. For each longer window take the least available bound $b$ at an integer $N\ge\lceil Y_i\rceil$, skipping it if none exists. Set $F_H(t)=\min_r(F_H(t-r)+b)$. Induction proves every candidate is an upper bound, regardless of overlap. Replace by running maxima at the end to cover all shorter lengths.

**Cutting at several minima.** Fix a proposed $m\le M$ and $K\ge A$. If $j$ distinct minima are below $2^H$, cut the cycle at them. Their $j$ positive arc lengths sum to $m$. The longest has at most $M-j+1$ runs, and every other length is at most $\lfloor M/2\rfloor$. Thus
$$
 F_H(M-j+1)+(j-1)F_H(\lfloor M/2\rfloor)<A
 \quad\Longrightarrow\quad n_{(j)}\ge2^H
$$
for the $j$th smallest minimum if present. Let $h_j$ be the largest certified $H$ or 71 by default. Absent ranks cost nothing, so $\Lambda<\sum_{j=1}^M2^{-h_j}$ even when $m<M$. This is why one computation covers every $m$ up to the target.

**All shapes in a range.** At the upper endpoint $B$ of an integer range $[A,B]$, take Farey neighbors $p/q<\delta<r/s$ with $rq-ps=1$ and $q+s>B$ and $q,s\le B$. For $K\le B$ and $P>K\delta$, write $(K,P)=i(q,p)+j(s,r)$. Then $j=qP-pK\ge1$, and $i\le0$ since otherwise $K\ge q+s$. Hence $\Lambda\ge(r-s\delta)\log 2$. This also covers non-reduced fractions. Compare this lower bound to the rank upper bound. No assumption about which shape is hardest is needed.

### The short certificate for 112 — computed exactly

[short.txt](short.txt) contains 13 pairs and 4 triples, selected by dropping redundant grid points. At $M=111$ the following conservative rational inequalities hold for every integer $K$ in each row. Here $q_a$ are just cut points, in order
$$
 1,\quad 4640282259296926456,\quad 27444133206411171953,\quad
 77692117359936589403,\quad 205632218873398596256,\quad
 7941964418702608664581,\quad 10^{32}.
$$

| Row | Half-open range | $X\Lambda$ greater than | $X\Lambda$ less than |
|---|---|---:|---:|
|1|$[q_1,q_2)$|358|111|
|2|$[q_2,q_3)$|63|8.133|
|3|$[q_3,q_4)$|23|4.133|
|4|$[q_4,q_5)$|8|2.133|
|5|$[q_5,q_6)$|0.210|0.133|
|6|$[q_6,q_7)$|1e−11|2e−43|

For example, row 5 gives $F_{74}(111)=163943734452010228399<q_5$. The first minimum by size must be at least $2^{74}$. The next two must be at least $2^{79}$ and all later ones at least $2^{120}$. Thus $X\Lambda<2^{-3}+2\cdot2^{-8}+108\cdot2^{-49}<0.133$. Every row is contradictory. This directly proves the requested implication from the published inputs, without having to assume C07, Corollary 29, a Lean theorem or any particular list of shapes.

### Explicit shape falsification — computed exactly

[shapes.py](shapes.py) also performs a separate enumeration through 111. Theorem 23 excludes 1 through 91. For each $m=92,\ldots,111$ I used the published Theorem 3(d) ceiling $C=\lfloor1.4784m\delta_{\rm hi}^m\rfloor$, which is tighter than the simple Rhin ceiling above. Enumerate **all** $0<K\le C$ and $0<P-K\delta<\epsilon=m/(X_0\log 2)$ in the same unimodular coordinates, now using neighbors at $79\cdot10^{20}$. With $e=P-K\delta$,
$$
 i=K(r-s\delta)-se,\qquad j=K(q\delta-p)+qe.
$$
These give outward integer ranges for both coordinates. Intersect with the exact $K$ range and check both strip edges using rational enclosures. Keep multiples. Apply the bootstrap floor and the Theorem 21 bound for all eligible integer height cutoffs through 150. Omitting larger cutoffs can only retain extra candidates. Apply the row proof to every remaining shape, here with the recomputed Lean grid. This list is specific to these filters and ceilings. Different valid filters can have different intermediate counts.

[shapes.log](shapes.log) gives units, $m$, strip count, count left by the Hercher filters, then counts in rows 1 through 6. [shapes.txt.gz](shapes.txt.gz) lists each remaining $(m,K,P)$ and its excluding row. At 2048 units 6,963 pass the filters across the 20 values of $m$. At 2075 units 6,874 do. **Zero survive the rise argument** in either case. The range proof separately covers the entire gap up to the looser Rhin ceiling.

## 3. Independent finite searches — proved coverage, exact computations

For a fixed parity prefix of length $w$ there is a unique starting residue mod $2^w$. To see this backwards, an even step sends the desired output residue $y$ to $2y$, an odd step to $(2y-1)/3$, losing no information since 3 is a unit. Each inverse adds one bit of precision and fixes the required parity. This proves uniqueness and existence by induction.

Let $u_a=2^a/3^a$ in the 2-adics. If the first $r-1$ rises end at cumulative odd counts $a_i$ and have falls $d_i$, write $D_i=\sum_{j<i}d_j$. Extend the final rise by infinitely many odd steps, i.e. start it at the 2-adic fixed point $-1$. Its starting residue, pulled back through the earlier runs, is
$$
 \nu=-1+\sum_{i=1}^{r-1}2^{D_i}(1-2^{d_i})u_{a_i}.
$$
This follows by inverting a rise via $y\mapsto u_k(y+1)-1$. For an actual word of total odd length $S$ through the last rise, the start equals $\nu$ modulo $2^{S+\sum d_i}$. In particular, to find **every** $S\ge N+t$, bits $[N,N+t+\sum d_i)$ of $\nu$ must vanish, and the only possible start is $\nu\bmod 2^N$. The programs test necessary conditions then replay actual positive integers. False positives are harmless. If no witness reaches the cutoff we lower it and retry. The start $2^N-1$ guarantees at least $N+r-1$ odd steps.

**Pairs, [two.cpp](two.cpp).** For first rise $a\le N$ put $A=N-a$, $c=3^{-a}$ mod $2^{N+64}$. At $A=0$ just replay $2^N-1$. Otherwise the odd factor $(n+1)/2^a<2^A$ equals $c-2^\ell c$ modulo $2^{A+t+\ell}$ for any hit. Subtracting the windows starting at bit $A$ of the two terms, truncated to $\min(64,t+\ell)$ bits, must give 0 or 1 modulo that width (possible borrow from below). For $\ell<64$ check directly. For $64\le\ell\le A$, the 64 bits at $A-\ell$ of $c$ must equal the word at $A$ or that word minus one. Scan aligned 16-bit fragments every 32 bits. Every valid match contains the fragment at the next such alignment, offset 0 through 31. Check every offset retained by its bit mask. For $\ell>A$ the factor is fixed by $c\bmod 2^A$. Check the next 63 shifts explicitly. A larger shift forces the word at $A$ to vanish, in which case that factor is replayed too. Descending in $a$ multiplies the inverse by 3.

**Triples, [three.cpp](three.cpp).** Write $a,s$ for cumulative rises one and two and $l,d$ for their falls. Recompute $s\le B_2(N)$ internally. If $a+l\ge N$, replay $(u_a-1)\bmod 2^N$ directly. Otherwise after dropping the bottom $l$ bits of $\nu$, the difference is
$$
 A-C=\lfloor(u_a-1)/2^l\rfloor-u_a-(2^d-1)u_s.
$$
Here right shifts use low-bit representatives at adequate precision. Partition by $L=\min(l,H)$ and $D=\min(d,H)$ with $H\le19$ and $2H+t\le64$. A hit has zeros throughout $[N-L,N+t+D)$. Make a left key from the first two terms by subtracting their windows and a right key from the windows of $2^du_s$ and $u_s$. Each subtraction ignores a borrow in $\{0,1\}$. The final subtraction can borrow once too. Thus the left key minus the right key, modulo the window width's power of two, must be in $\{-1,0,1,2\}$. Hash buckets group eight consecutive keys. Checking the two endpoint buckets covers all four possibilities, including wraparound. Collisions are retained. Pages rescan the opposite side. Once $d+s\ge N+t+H$, larger $d$ have the same relevant bits and start, so one representative suffices. Precision $2N+128$ covers the shifts. The final test reconstructs and simulates $\nu\bmod2^N$.

**Slower cross-check, [direct.cpp](direct.cpp).** For the short table, an independent second implementation uses $t=B+1-N$ and tries to disprove each upper bound. It lifts inverses by division by three, scans every internal fall position directly, and tests the final subtraction with a single borrow. If a prefix reaches $N$ bits its start is already fixed, so it simulates that integer. No join is used. [witnesses.cpp](witnesses.cpp) separately inverts the recorded runs backwards and checks all valuations forward to verify lower bounds.

**Longer windows, [four.cpp](four.cpp).** This optional extension uses the same identity with a split just before the penultimate rise. Fix $s=a_{r-2}$ and let $f$ be the cumulative falls through that block. Write the prefix sum through the positive term of block $r-2$ as $Z$. The remaining expression is
$$
 \nu=Z-2^fu_s+2^f(1-2^e)u_b,\qquad b=a_{r-1}>s,\quad e=d_{r-1}.
$$
The recursive routine `cross` tries each possible prefix up to $s+f\ge N$. Whenever a rise or fall first reaches $N$ prefix bits, subsequent terms are zero mod $2^N$, so it replays the resulting start once. For $s+f<N$, enumerate strictly increasing cumulative rise and fall positions through $s,f$. Use left windows of $(Z\mathbin{\mathrm{div}}2^f)-u_s$ against right windows of $(2^e-1)u_b$ as above. For $f<16$ use $L=f,D=\min(e,16)$, otherwise $L=16,D=1$. The start and key ignore terms beginning at or above $N+t+D$, so $b$ and $b+e$ can be capped there with one representative for the discarded tail. Always keep $e\ge D$. These loops cover four and five rises. There are fewer than $N$ total shifts on the left and the window ends below $N+64$.

**Cycle-only checks.** A negative argument requests four rises and an explicit positive sign requests five. Here we set $t=1$ and replay **every** candidate whose true total exceeds $N$. From the last peak the code follows the shortcut map literally until the value is below $2^{71}$. A timeout aborts the check. A successful run proves $S\le N$ for a minimum on a nontrivial cycle at that grid point. This is a different statement from the unrestricted maximum. [cycle.txt](cycle.txt) gives the order, $N$, number of successful descent checks including duplicates, and maximum shortcut steps after the last peak.

## 4. Controls and comparison with the 2026 claims

**Computed exactly.** [rises.txt](rises.txt) records $r,N,B_r(N)$ followed by one attaining word, alternating rises and falls and ending with a rise. Direct shortcut iteration over all positive odd starts below $2^{22}$ reproduces every maximum for $1\le N\le22$ and $r=2,3,4$. At $N=22$ they are 26, 28, 34. The referee seed stops upon reaching 1, while the full orbit here continues through 1 → 2 → 1 as in the source definition. This matters at tiny inputs. For example at $N=1$ the full-orbit pair and triple have lengths 2 and 3.

**Table falsification.** [lean.txt](lean.txt) lists the numerical comparison points. I checked Alick's `MCycleGridLo` and `MCycleGridHi` and Marshall's `MCycleGrid102/103/108/109/110/111` and `MCycleGrid3_105/107/111` under `Collatz/`. All 105 distinct pair values and all six triple values agree. In particular $B_2(74)=84$. The triple pairs $(N,B_3)$ are $(79,88),(122,135),(203,216),(325,340),(498,512),(522,539)$. The last two appear in the 111 source even though the method overview lists only the first four.

[computed.txt](computed.txt) records additional overlapping comparison values from Marshall's `computed/` files, principally the grids under `target7_threerise`, `target7b_push`, `target10_rrise`, `target11_fourrise`, and `target13_m128`. I tested sparse grid points, not every integer up to their maximum. In the separate `target1a/chain/grid_own.json`, 14 of 108 pair bounds exceed the actual maxima, for instance 100 versus 99 at $N=94$ and 109 versus 107 at $N=103$. None is too low. Those looser entries are distinct from the Lean values.

**What follows from refereed inputs.**

* [E. Benedict's comparison](https://github.com/egbenedict/collatz-research#readme) is consistent with this calibration. Using the unshifted bootstrap here at either 2048 or 2075 units, only $m\le91$ closes against the published ceiling. The floor is 205632218873398596256 for 92–100 and 77692117359936589403 for 101–111. At verification levels $2^{73}$ and $2^{74}$ the test for 92 changes from open to closed, and at $2^{76}$ and $2^{77}$ the same happens for 101. These are sensitivity checks for a particular method. They establish no necessity for a stronger verification input.
* Alick's $m\ge102$ and Marshall's $m\ge112$ both follow. The published inputs suffice using our independently checked finite inequalities. The chain with several cuts gives additional exclusions on the same grids. I did not audit their proof terms. The [Marshall README](https://github.com/LeeMarshall1113/collatz-m-cycles#readme) now reports a version without Rhin and computed exclusions up to 133, beyond the review's 127. My argument uses Rhin. It does not check his removal of that assumption. I make no inference about unrelated 2026 preprints.
* The group test uses no continued-fraction guess for the single worst shape. The first unresolved row at the next $M$ is a failure of the inequalities to exclude that range. It does not exhibit a cycle.

**Sign test — proved and computed.** For $3n-1$ the translated variable on odd steps is $n-1$, the terminal odd fixed point is $+1$, and the parity residue is $-\nu$ instead of $\nu$. Whether the least representative is below $2^N$ changes under negation. Start 1 stays odd forever, so the length bound for even the first run fails at every $N\ge1$. In addition the cycle product has $\log(1-1/(3n))$ terms and $P-K\delta<0$, the opposite side of the Farey test. The verification premise also fails for the mirror. Literal iteration gives the following checks.

| Mirror orbit in shortcut order | $(P,K,m)$ |
|---|---|
|1|$(1,1,0)$|
|5, 7, 10|$(3,2,1)$|
|17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34|$(11,7,2)$|

## 5. Reproduction

Run inside this directory, using Python 3.10 or later, a C++17 compiler and GMP with 64-bit limbs. Keep assertions enabled. The executables use a single thread each. No network or external repository is required.

```sh
sh build.sh
python3 replay.py short
./direct < short.txt | diff -u short.txt -
./witnesses < rises.txt
python3 audit.py
python3 certificate.py
python3 calibration.py
python3 shapes.py local-shapes.txt
gzip -dc shapes.txt.gz | diff -u local-shapes.txt -
```

`replay.py short` runs the calibration first, regenerates the 17 maxima from the bit sizes alone, compares them and checks all six ranges. The second independent upper check via `direct` took 139.6 seconds. The initial auxiliary check stopped at an assertion because a lifted quotient needed reduction modulo the working precision. After that correction it matched all 17 entries. The witness replay by itself only proves attainability. The analytic script `certificate.py` uses the saved upper bounds. To regenerate every Lean grid entry use `python3 replay.py lean`. To regenerate every saved maximum and every cycle-only check sequentially use `python3 replay.py full`. The latter is much slower. For example `./three 522` computes a single unrestricted maximum and `./four -78` checks the four-rise cycle cap at 78 bits.

**Measured here.** Calibration plus the two verification levels and power-of-two sensitivity tests took 1.2 s. The 17-point replay including calibration took 2.65–3.60 s and the full Lean grid replay 41.4 s. The separate shape enumeration took 27.0 s. The largest pair, triple and four-rise inputs were 5,888,465, 36,078 and 852 bits with exact maxima 5,888,484, 36,106 and 879. They took 26 min 27 s, 98 min 24 s (58 min CPU) and 12 min 57 s wall time respectively. The two five-rise descent checks took 10 min 17 s together. Jobs overlapped. The research run took about 1 h 58 min in total.

**Resources and checks.** The programs used local CPU only, with at most eight arithmetic workers at once. The largest join allocates at most $2^{26}$ entries of 24 bytes, $2^{26}$ 32-bit bucket heads, and two arrays of roughly 36,100 integers of at most 72,284 bits each, well within the per-process budget. Working files stayed below 10 MB. I checked free space first. I skipped the optional external Lean build because the Mathlib cache exceeds the write budget and Marshall reports large module memory requirements. I report no independent axiom audit.

**Final cross-check.** All 314 recorded maxima (195 pairs, 74 triples, 45 four-rise values) have replayed witnesses. All 111 Lean-grid values and 74 additional comparison points in the supplied text files match. No rise exceeded a published bound at a checked point. The six separate descent certificates are upper bounds on cycle starts only. The strongest result relies on the large searches and those descent checks. The 112 conclusion has its own two implementations of the small search.
