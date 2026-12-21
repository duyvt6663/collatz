# What the lower fifth costs on one path

**Written argument for review.** Use the [one-fifth test](Irregular.md), with $n$ rows including the initial B. Write $B_*$ for the cap and $\lambda_i=M_i/W_i$. The recovered coordinates are $X_i=z_i/3$, with
$$
 X_1=y\in3\mathbb N_{>0},\qquad X_0=8y/9.
$$
Call the start ordinary if $9\mid y$ and fractional otherwise. The later sites are ordinary integers. A passing choice has $0<\sum c_iX_i\le H$. Thus $c_0\in\{0,3\}$ for a fractional start. Conversely all these positive scores up to $H$ count simultaneously for some modulus. Choose $T$ sufficiently large and prime to three, and take $r_i=z_i/3$ modulo $4T$ using the modular inverse. So the minimum eligible $H$ on this path is the least integer covering $5^n$ positive scores, counted with multiplicity.

## Finite bounds

For every passing test with $n\ge40$,
$$
\boxed{\ B_*>\tfrac89\cdot4.30304\,(y-1)\ \text{if ordinary},\qquad
B_*>5(y-1)\ \text{if fractional}.\ } \tag{1}
$$
In fact $L_i=(X_i-1)/\lambda_i$ starts at $L_1=8(y-1)/9$ after the first B. Each A preserves it and each B adds $1/(9\lambda_i)$. Hence
$$
 X_{n-j}/\lambda_n\ge L_1(2/3)^j+1/\lambda_n\qquad(0\le j<n).
$$

For the ordinary case retain the last 40 digits. Under uniform independent choices, the lower fifth of $\sum_{j=0}^{39}c_{n-j}(2/3)^j$ is at least $4.30304$. Every positive score adds a strictly positive amount to the corresponding lower bound, so $H/\lambda_n>4.30304 L_1$. For a fractional start there are $2\cdot5^n$ possible choices including zero. Reflection $c_0\mapsto3-c_0$, $c_i\mapsto4-c_i$ for $i>0$ shows that $H\ge3X_0/2+2\sum_{i=1}^n X_i$. Below this midpoint at most half count even including zero. Thus $H/\lambda_n>6L_1(1-(2/3)^n)>5(y-1)$.

**Certificate.** Start from $v=0$ and apply $v\mapsto50000c+\lfloor2v/3\rfloor$ forty times for $c=0,\ldots,4$, counting multiplicities. At $v=215152$ the counts strictly below and through this value lie on opposite sides of $5^{39}$. The rounded number underestimates the scaled sum by less than two, by summing the rounding errors of at most $2/3$. Adding the infinite tail of at most $12(2/3)^{40}$ brackets the infinite lower fifth $q$ by
$$
4.30304\le q<4.303082.
$$
[check_quantile.py](check_quantile.py) uses only integers and exact fractions.

**Transfer from any finite check.** If all $y=3,6,\ldots,Y$ with $Y\ge 24$ a multiple of three stop after at most $R$ allowed rows, no test passes for
$$
 n\ge\max(40,R+2),\qquad B_*\le
 \left\lfloor\tfrac89\cdot4.30304\,(9(\lfloor Y/9\rfloor+1)-1)\right\rfloor.
$$
Indeed the next possible ordinary $y$ is the next multiple of nine. The displayed cap is below $5Y$ for such $Y$. There are $n-1$ rows left from $y$. This calculation assumes the finite check separately.

## An even fractional start can be discarded at a smaller cap

Suppose $y$ is even in a passing fractional test of $n\ge40$ rows. Then the suffix starting at $y$ begins with B. Put $S=\sum_{i=1}^n X_i$. More than a fifth of its $5^n$ choices have score in $[1,7S/4]$. Consequently the suffix passes at height $\lfloor7S/4\rfloor$ and cap $\lceil63B_*/64\rceil$, since $H\ge2S$ and the suffix multiplier-to-width ratio is $8\lambda_n/9$. This strictly lowers any cap of at least 64.

To prove the count, fix all but the final six digits. For $j=0,\ldots,5$ write $u_j=9^5\lambda_{n-j}/\lambda_n$, starting at $9^5$ and successively multiplying by $2/3$ or $8/9$. Then
$$
0\le X_{n-j}-u_jX_n/9^5\le1,
\qquad S\le UX_n/9^5+14,\qquad U=\sum_{j<5}u_j+9u_5.
$$
The first inequality follows by iterating the inverse rows, the second by $\sum_{i\le n-5,\,i\ge1}X_i\le9X_{n-5}$. Let $D$ be the smallest span of $3\cdot5^5$ entries of the sorted list of $5^6$ sums $\sum c_{n-j}u_j$. The script checks all 32 row orders and finds $2D-U\ge15683$, with equality on BBBBB. Thus no interval of length $S/2$ contains that many actual sums. Otherwise $DX_n/9^5\le S/2+20$, implying $15683X_n\le54\cdot9^5$, impossible since $X_n\ge3(9/8)^{39}>204$.

Hence the closed middle interval $[7S/4,9S/4]$ contains at most $(3\cdot5^5-1)5^{n-6}$ scores. Reflection about $2S$ splits the remainder equally. Deleting zero still leaves more than $5^{n-1}$ scores below the interval. In particular, if a least integer cap supports arbitrarily deep tests, it cannot do so through even fractional starts. For caps below 64, (1) leaves only $y\le13$ in that case, and the even multiples of three there are already forbidden.

## The limit for a fixed surviving path

Let $h_n$ be the minimum eligible $H$ at depth $n$ for this start. Put $L=\lim L_i=\lim X_i/\lambda_i$, which exists by the increment formula and $\lambda_i\ge(9/8)^i$. Take any subsequence along which the reversed final rows converge, meaning each fixed number of terminal rows eventually agrees with the corresponding prefix of $v=v_1v_2\ldots$. Define
$$
 p_0=1,\quad p_j=\prod_{l=1}^j (w/f)(v_l),\qquad
 S_v=\sum_{j\ge0}d_jp_j
$$
with independent uniform digits $d_j=0,\ldots,4$. Then along this subsequence
$$
 h_n/\lambda_n\longrightarrow L Q(v),
$$
where $Q(v)$ is the lower fifth of $S_v$ for an ordinary start and the median $2\sum p_j$ for a fractional one.

Indeed the normalized weights converge at every fixed distance from the end, with a uniform geometric tail bound from $X_{i+1}\ge9X_i/8$. The contribution of $c_0$ vanishes. The limiting law has no atoms. In the first $k$ digits, clear denominators by the product of their powers of three. Reduction modulo three leaves at most two choices for the last digit. Strip it and repeat, bounding any mass by $(2/5)^k$, even after conditioning on the independent tail. The support is a full interval since the remaining digits after each site span at least one spacing of that site, and every finite prefix has positive probability. Thus the target quantile is unique. Removing the zero vector changes the cumulative probability by a vanishing amount, so convergence of the scores implies convergence of these quantiles.

The liminf is $L$ times the minimum $Q(v)$ over reverse limits, by subsequence extraction. A cap strictly above that liminf works infinitely often, one strictly below eventually fails. Equality requires a separate argument. The least possible $Q(v)$ occurs only for the all-A limit, giving $q$ or 6 respectively. Indeed a first B at position $k$ raises every weight from there by at least a factor $4/3$ over the all-A weights. At the all-A quantile $q_0$ choose $k$ initial digits leaving residual $r=(q_0-\sum_{j<k}d_j(2/3)^j)/(2/3)^k\in[3,9]$. This is possible since the five images $d+(2/3)[3,9]$ cover $[3,9]$. An all-A tail between $0.8r$ and $0.9r$ has positive probability and crosses the quantile after the increase. Thus the least possible value in the liminf occurs exactly for unbounded A runs. With eventual A runs of length at most $a$, each reverse limit has at least $\lfloor j/(a+1)\rfloor$ Bs in every prefix of length $j$, giving the stronger lower bound $Q((\mathrm A^a\mathrm B)^\infty)$.

### Equality at the all-A bound

In fact $h_n/\lambda_n>Lq_0$ for every sufficiently large $n$ on a fixed survivor. Let the first B looking backwards be at position $k$, so the terminal A run has length $k-1$. Then $2^{k-1}\mid X_{n-k+1}-1$ and $X_{n-k+1}\le X_0(3/2)^{n-k+1}$. The run starts at an ordinary site because the first row is B. Hence $k\le(1-\log_3 2)n+O(1)<0.37n$ eventually.

Couple the final $n$ digits with the all-A sum, ignoring the nonnegative initial site. Since $X_i/\lambda_i$ decreases to $L$, each weight divided by $L\lambda_n$ dominates $(2/3)^j$ and gains at least a factor $4/3$ for $k\le j<n$. One nonzero digit in $[k,n-9]$ more than offsets the omitted all-A tail of at most $12(2/3)^n$, since $(3/2)^9>36$. Thus the probability of crossing down through $q_0$ is at most $5^{-(n-k-8)}$. The residual construction above gives an upward crossing with probability at least $c5^{-k}$ for some $c>0$. The tail event has uniformly positive probability by continuity and full support for $3\le r\le9$, and truncation at $n$ loses at most $12(2/3)^{n-k}$ in its units. The upward probability eventually dominates. This proves strictness at this endpoint only. No bound here rules out all fixed caps.
