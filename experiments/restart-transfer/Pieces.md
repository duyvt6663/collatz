# Forcing late jumps with gaps between repeated stretches

**Written proof for review.** The [one-match test](Beyond.md) is formalized in Lean. This extension uses the several-place Subspace Theorem and has no effective starting threshold. It gives a condition on a single finite row word, with no integer-realization hypothesis.

## Consequence for the two-date question

Fix a positive integer $r$ and any $0<\eta<1-\theta$, where
$$
 \theta=2-2\log_3 2=0.73814049\ldots .
$$
There are $\rho,c>0$ such that the following holds for every sufficiently large $d$. Take **any** word of $2d$ rows. In $[d,2d)$ suppose at most $r$ disjoint intervals cover at least $(\theta+\eta)d$ rows, each interval having its own period of at most $\rho d$ rows. Holes between them can contain arbitrary rows.

* The original reading has a jump at some edge $j<2d$ with $W_j\ge 2^{cd}$.
* If $d$ is a restart with multiplier $m_d=P_d/27$, that reading has a jump at some physical edge $t\in[d,2d)$ with $W_t/m_d\ge2^{cd}$. For any fixed starting height this eventually exceeds the [upper cutoff](Window.md), even allowing both candidate dates.

Consequently a **single** permanent survivor would have to avoid this coverage at every sufficiently large $d$. In particular, for any fixed number of intervals with periods $o(d)$, at least $(2\log_3 2-1-o(1))d$ rows must be left out. The quantified result concerns a fixed number of intervals. There is no claim that every row word supplies such coverage.

[Research Crafter N404](https://research-crafter.com/p/collatz/map?step=N404) and [W148](https://research-crafter.com/p/collatz/docs/W148) motivate the coverage question and the use of rational periodic centers. N404 works on almost all dyadic scales with a growing interval count for ordinary paths. Here the count is fixed and the output is a forced jump on a symbolic lift for **every sufficiently large offset**, including a moving restart. The argument below is independent of the proof of W148.

## A bound for the last jump of a finite word

For a word of length $n$ read from $(13,27)$, write $V_i,M_i$ for the cumulative width and scale multiplier before edge $i$. Put $V=V_n$ and $M=M_n$. Thus $V_i$ is a power of two, $M_i$ is a power of three, and $R_i=V_i/M_i\le(8/9)^i$. Let $J$ be the last jump of size at least $1/24$ in the word. Both possible first edges jump.

Partition the word into at most $s$ nonempty pieces. A piece on $[a,b)$ has affine map
$$
 x\longmapsto (m x-C)/v,\qquad m=M_b/M_a,\quad v=V_b/V_a .
$$
Here $0\le C\le m-v$, by composition of the two row maps. Choose either treatment for each piece.

* Keep the integer correction $C$ directly. For a fixed finite set $S$ of primes containing 2 and 3, charge $H_S(C)$, the absolute value after removing all prime factors in $S$. Set $H_S(0)=1$.
* Specify rational entry and exit values $\alpha,\beta\in[0,1]$ satisfying $m\alpha-C=v\beta$. Let $D$ be the least common multiple of all denominators used this way, or one if there are none. A periodic interval admits these values from the fixed point $C_0/(m_0-v_0)$ of its period and the fixed point of the rotated period at exit. The row maps carry each such point to the next by conjugation. A partial final repetition is allowed. Both denominators divide $m_0-v_0$.

Let $H$ be the product of the charges for the first treatment. For each fixed $s,S$ and $\epsilon>0$, uniformly for all sufficiently large $n$,
$$
 \boxed{\qquad V^{1-\epsilon}\le V_J D^{2s+1} H .\qquad} \tag{1}
$$
All choices of rows, partition, and rational pairs may depend on $n$. Only the number of pieces, set of primes and tolerance are fixed.

## Proof of (1)

If $J=n-1$, then $V\le8V_J$ and the claim follows for large $n$. Otherwise apply [the signed construction](Beyond.md#why-a-quiet-ending-gives-a-small-signed-integer) at $k=J+1$. It supplies an integer $z=z_0\equiv10\bmod27$ with $|z|+7\le1512V_J$ and a signed trajectory integral through edge $n-1$.

Let $\delta$ be the whole-word correction divided by $M$. In particular $\delta\in[0,1]$. From affine composition,
$$
 \delta=\sum_{[a,b)} R_a\,C/m,\qquad
 M(z-7\delta)=V z_n .
$$
A piece with a rational pair contributes $R_a\alpha-R_b\beta$ to $\delta$.

Suppose (1) fails along words with $n\to\infty$. Pass to a fixed number and order of the two types of pieces. Split $DM(z-7\delta)$ into integer coordinates as follows, taking $\tau=0$ if $z$ is odd and $\tau=7$ otherwise.

* Use $DM(z-\tau)$ and $DM\tau$.
* For a direct correction use $-7D V_a(M/M_b) C$.
* For a rational pair use $-7D\alpha V_a(M/M_a)$ and $7D\beta V_b(M/M_b)$. Omit the latter term if $b=n$.

There are at most $2s+1$ coordinates. If the last piece uses a pair, one term was omitted. Otherwise at least one piece contributes just one term. Write $L$ for the sum retained. The omitted term is a multiple of $V$ of size at most $7DV$. Therefore
$$
 V\mid L,\qquad |L|\ge3DM-7DV\ge 2DM
$$
for large $n$, since $|z-7\delta|\ge3$. The maximum coordinate size is polynomial in $V$, using $M\le V^2$, $|z|\le1512V$, and $D^{2s+1}\le V$ under failure.

Choose a rational linear subspace of least dimension containing infinitely many of these vectors. On this subsequence take coordinate projections forming a basis of its dual. Call their values $y_1,\ldots,y_h$. The sum $L=\sum_i \lambda_i y_i$ has fixed rational coefficients. Some index $p$ with $\lambda_p\ne0$ has $|y_p|\gg DM$, and we fix that index on a further subsequence. All implied constants below may depend on the fixed subspace.

Use coordinate forms at the real place and the primes of $S$, except at two where the $p$-th form is replaced by $L$. This remains a linearly independent family. The product over the places of the absolute values of any untouched coordinate is its $S$-free part. Each pair coordinate contributes at most $7D$, a direct coordinate at most $7D H_S(C)$, and the first two coordinates together at most a constant times $D^2 V_J$. Zero coordinates can be left out when choosing the projections.

For the replaced coordinate we have $|L|_2\le1/V$. Its other place factors satisfy the same estimates as before, up to a constant. Here it matters that the coordinate was chosen large in the real absolute value.

1. For the first two coordinates $z-\tau$ is odd and a nonzero $\tau$ is seven. Dropping the factor at two costs at most the powers of two already allowed in $D$.
2. For a pair coordinate indexed by $i=a$ or $b$, largeness requires $R_i\gg1$, so $i$ and $V_i$ are bounded. After cancelling $M/M_i$ at three, the remaining product is $O(D)$.
3. For a direct coordinate, $R_a C/m\gg1$. This bounds $a$ and the number $\ell$ of initial B rows in the piece, since $C/m\le(8/9)^\ell$. The piece contains an A because $C\ne0$. Its first A contributes $8^\ell$ times an odd integer to $C$, and every later A contributes a multiple of $2\cdot8^\ell$. Thus $\nu_2(C)=3\ell$ is bounded. The other factors give $O(D H_S(C))$.

The full product of absolute values of forms is consequently
$$
 \ll D^{2s+1} V_J H/V < V^{-\epsilon}.
$$
In dimension one this violates the product formula for a nonzero integer multiplied locally by fixed nonzero coefficients. Otherwise the polynomial height bound lets us apply [Schlickewei's Subspace Theorem, Bilu, Theorem 2.3](https://smf.emath.fr/sites/default/files/2025-03/AST317__sample.pdf#page=5) to the integer vector of projections. The vectors lie in finitely many proper rational subspaces. Pulling back a subspace containing infinitely many of them contradicts minimality and proves (1).

## From the bound to physical dates

Take the periodic intervals in the opening statement as pieces with rational pairs and take the gaps as direct pieces. Let $K$ be the number of covered rows. Each period has scale multiplier at most $9^{\rho d}$, so $D\le9^{r\rho d}$. Use $s=2r+2$ to allow all gaps and, on the original reading, the first $d$ rows as one more direct piece.

For the reading starting at $d$, apply (1) to its next $d$ rows and multiply by $W_d/m_d$. Each covered row contributes at least two to the width. For a gap, $H_S(C)\le m$ so the gap contributes at least $(2/3)^{\text{length}}$ to width divided by charge. The prefix contributes $W_d/m_d\ge(2/3)^d$. Consequently the physical date $t$ of its last jump in this interval satisfies
$$
 \frac{W_t}{m_d}\ \ge\
 \frac{2^K(2/3)^{2d-K}}{8^{2\epsilon d}\,9^{(2s+1)r\rho d}}
 =\frac{3^K(4/9)^d}{8^{2\epsilon d}\,9^{(2s+1)r\rho d}}.
$$
For the original reading apply (1) to all $2d$ rows, including the prefix in the gap charge. Its last jump width $W_j$ has the same lower bound. Since $3^\theta=9/4$, choose $\epsilon,\rho$ sufficiently small that the displayed bound grows at least as $2^{cd}$ for some $c>0$.

This proves the claimed jump obstruction. It gives no lower bound on the coverage that an arbitrary integer itinerary must supply.

[check_pieces.py](check_pieces.py) verifies the integer expansion, centers, divisibility and size estimates on 2,000 partitions. It does not test the ineffective asymptotic threshold in (1).
