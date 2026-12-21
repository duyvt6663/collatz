# A strict power saving for the moving interval

**Written proof for review.** Use the [partial map](README.md) with rows A on odd inputs, B on multiples of eight. Let $\lambda^3=\lambda^2+1$, $\lambda>1$, and $\delta=\log_2\lambda\approx0.55146$. We prove that for absolute constants $\epsilon>0$ and $1<c_0<2$, among
$$
 a+st,\qquad 0\le t<X,\quad t\in\mathbb Z,
$$
with $s$ odd and $X\ge2$, at most $O(X^{\delta-\epsilon})$ positive starts complete $\lceil c_0\log_2 X\rceil$ ordinary rows. The bound is uniform in the integers $a,s$.

Consequently, for the [N4364 count](Bands.md) and $X=\lceil K^{8/5}\rceil$, taking $a=s=1$ gives
$$
 C_{8/5}(K,\lceil c_0\log_2 X\rceil)
   \ll K^{(8/5)(\delta-\epsilon)}.
$$
This beats the elementary binary prefix exponent. The saving obtained here is extremely small. A bound by a fixed constant along some unbounded sequence of $K$ remains open.

## The binary prefix count and the Fourier test

Write $D$ for binary cost (A costs one bit and B costs three), and $E$ for the exponent of three (A adds one and B adds two). The inverse branches
$$
 S_A(z)=(2z+1)/3,\qquad S_B(z)=8z/9
$$
are interpreted modulo powers of two, with odd denominators inverted. In word order take $S_{AB}=S_A\circ S_B$, etc. A word $v$ of cost $d$ requires the input to equal $S_v(0)\bmod 2^d$ and hence
$$
 t\equiv t_v=s^{-1}(S_v(0)-a)\pmod {2^d}.
$$
Indeed $S_v$ has slope $2^d/3^{E(v)}$. Choose independent rows with probabilities $p=\lambda^{-1}$ on A and $q=\lambda^{-3}$ on B, so every fixed prefix of cost $d$ has probability $\lambda^{-d}$. The probability of hitting cost $d$ is at most one. Thus at most $\lambda^d$ words have cost $d$. Stopping when cost first reaches or passes $\lceil\log_2 X\rceil$ would give $O(X^\delta)$ by counting all words at that cost and at the two possible overshoots.

Instead fix $T=2^m$ and use $d$ satisfying $2^d\ge2TX$. Set $e(u)=\exp(2\pi i u)$ and
$$
 P_d(h)=\sum_{D(v)=d}\lambda^{-d}e(h t_v/2^d).
$$
We will prove
$$
 \sum_{1\le h<T}|P_d(h)|\ll T^{1/8}
 \quad\text{if }d\ge32^Jm,\qquad m\ge1024J, \tag{1}
$$
for a fixed large $J$. There is no assumption that every path hits cost $d$.

The kernel $T^{-1}|\sum_{k=0}^{T-1} e(ku)|^2$ has Fourier coefficients $1-|h|/T$ for $|h|<T$, zero elsewhere. It is at least $4T/\pi^2$ on $|u|\le1/(2T)$ by the sine formula. Each word permits at most one $t$ in our range. Summing the kernel over all words with the above weights thus bounds the number of starts hitting cost $d$ by
$$
 O\left(\lambda^d T^{-1}\Big(1+\sum_{1\le h<T}|P_d(h)|\Big)\right)
 =O(\lambda^d T^{-7/8}).
$$

## Exchange adjacent rows

Read the independent rows in disjoint pairs. Before pair $i$, let $D_i,E_i$ be the exponents consumed and $r_i=d-D_i$. Write $w_i=2^{D_{i+1}-D_i}$ and $f_i=3^{E_{i+1}-E_i}$. Stop at the first $r_i\le m$. The last pair consumes at most six bits, so the scan always ends before cost $d$. For each $1\le h<T$ define $\theta_i$ as the centred representative in $[-1/2,1/2)$ of
$$
 \frac{h(s3^{E_i+3})^{-1}\bmod 2^{r_i}}{2^{r_i}} .
$$
Define it at the final stopping boundary too.

Condition on the unordered types AA, mixed, BB through this scan and all subsequent rows. Cost $d$ is hit or missed independently of the orientations of the mixed pairs. Each mixed pair is independently AB or BA with equal probability. Since
$$
 S_{AB}(z)-S_{BA}(z)=1/27 ,
$$
exchanging its orientation changes $t_v$ by $2^{D_i}(s3^{E_i+3})^{-1}\bmod 2^d$, up to sign, independently of all other orientations. Thus
$$
 |P_d(h)|\le\mathbb E Q(h),\qquad
 Q(h)=\prod_{i\text{ mixed in the scan}}|\cos(\pi\theta_i)|.
$$

Call a scanned pair index active when $|\theta_i|\ge1/146$ and let $N(h)$ count such indices, excluding the final boundary. Activity is known before exposing that pair. With
$$
 b=-\log\big(1-2pq(1-\cos(\pi/146))\big)>0
$$
the conditional expected next factor in $Q$ is at most $e^{-b}$ at an active index and at most one otherwise. Consequently
$$
 \mathbb E\big[\exp(bN(h))Q(h)\big]\le1. \tag{2}
$$
This follows by successive conditional expectations, taking factors one after stopping. The number of indices is bounded by $d$.

## Reconstruct the same frequency on disjoint blocks

Now freeze any scan of pair types. Consecutive phases satisfy
$$
 k_i=f_i\theta_{i+1}-w_i\theta_i\in\mathbb Z .
$$
This follows by reducing the inverse formula modulo $2^{r_{i+1}}$. We have $|k_i|\le73$, and $k_i=0$ if neither endpoint is active, since $f_i+w_i\le81+64=145$.

For each $1\le j\le J$, take the block from the first index $u$ with $r_u\le32^jm$ up to but excluding the first index $v$ with $r_v\le32^{j-1}m$. These disjoint blocks fit in the scan. Here $r_u\ge32^jm-5$ and $r_v\le r_u/27$. Each pair adds at least two thirds as many ternary as binary exponent units, so
$$
 \prod_{i=u}^{v-1}f_i\ge3^{(2/3)(r_u-r_v)}\ge2^{r_u}.
$$
For the last inequality use $3^{52}>2^{81}$.

Within **each** such block the vector $(k_i)_{u\le i<v}$ determines $h$. Indeed two frequencies with the same vector give differences $\Delta\theta_v=(\prod w_i/\prod f_i)\Delta\theta_u$. Writing $\Delta\theta_l=b_l/2^{r_l}$ yields $b_u=(\prod f_i)b_v$. Since $|b_u|<2^{r_u}$, $b_u=0$. The multiplier in the phase at $u$ is a unit, so the frequencies agree modulo $2^{r_u}$ and hence agree as integers.

If the block contains fewer than $m/(1024j)$ active indices, it has at most $L=3m/(1024j)$ nonzero increments, including a possible final one due to the endpoint $v$. Pad the vector by zeros to length $R=32^jm$. There are at most
$$
 \sum_{k\le L}\binom Rk146^k
 \le (146\,\mathrm e R/L)^L\le 2^{m/8}
$$
such vectors. The first inequality follows by weighting the binomial sum by $(L/(146R))^k$ and the second from $\log_2(146\,\mathrm e\cdot1024/3)<18$ and $18+5j+\log_2 j\le24j$.

Choose $J$ once so that $b\sum_{j=1}^J1/j\ge1024\log 2$. On **every** frozen scan, at most $JT^{1/8}$ frequencies fall short in at least one block. For all other frequencies $bN(h)\ge\log T$. Hence
$$
 \sum_{1\le h<T} Q(h)
 \le JT^{1/8}+T^{-1}\sum_{1\le h<T}\exp(bN(h))Q(h).
$$
Taking expectation and using (2) proves (1). No independence across frequencies is required.

## Finish

Put $R_0=32^J$, $c_0=1+5/(4R_0)$, $D_*=\lceil c_0\log_2 X\rceil$ and $m=\lfloor D_*/R_0\rfloor$. For sufficiently large $X$, $m\ge1024J$ and $2^{D_*}\ge2TX$. Every start completing $D_*$ rows hits one of $d=D_*,D_*+1,D_*+2$. The bound above gives
$$
 O(X^{c_0(\delta-7/(8R_0))}).
$$
Since $\lambda<3/2$ and $(3/2)^5<2^3$, $\delta<3/5$ and the displayed exponent is less than $\delta-1/(8R_0)$. This proves the claim with $\epsilon=1/(8R_0)$ after absorbing the bounded range of smaller $X$ into the constant. The huge $J$ makes this an asymptotic improvement only.

## What the checks cover

[Phases.lean](Relaunch/Phases.lean) verifies existence of the integer increments from compatible lifts, the zero increment between two inactive boundaries, the telescoping identity and the reconstruction step. [Exact arithmetic tests](check_fourier.py) cover 1,212 prefix calculations including negative progression steps, 1,620 adjacent exchanges and 5,760 frequency records. These local tests work with modest individual blocks. The large number of blocks, entropy estimate and Fourier argument above are on paper.

The independence of the mixed orientations is essential to the proof. For instance, in a model allowing only A, the input one survives indefinitely. Every record can still be reconstructed in a long enough block, but the contraction parameter $b$ is then zero and (2) cannot give a saving. Likewise, a fixed single path cannot be treated as if its mixed orientations were independent. The argument averages the whole family of prefixes and leaves open an exceptional set that can grow as a power of $X$.

A stronger control preserves both row slopes. Replacing the subtraction of one on A by a subtraction of nine multiplies every inverse constant by nine. Multiplication by nine permutes residues modulo powers of two, so the same proof gives the power saving also in this model (use the extra factor nine in every phase numerator). Yet nine is then an odd fixed point. This illustrates why the estimate alone cannot exclude a single persistent path.
