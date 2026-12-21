# A finite bound on the number of scales with few returns

**Written proof for review.** The [moving interval test](Bands.md) allows a fixed number of exceptions. We can let that number grow, provided we have upper bounds on enough separated intervals. The estimate counts exceptional **scales**. It gives no effective upper bound on the location of the last exception.

Take the rows of the [partial map](README.md). Let $K_j=2^{2^j}$, $j\ge0$. Call index $j$ exceptional at level $D\ge0$ if for **some** integer $K\in[K_j,K_{j+1})$ a finite path starts at $K<x\le3K/2$, crosses $K^{8/5}$, and visits at most $D$ states congruent to $9\bmod18$ before that first crossing. Take $K\ge2^{256}$ to avoid small-height qualifications. Both $D$ and $j$ are integers. Starting points and paths may be different at every index.

The number of exceptional indices is at most
$$
 \boxed{B(D)=2^{82+30(2D+3)}(2D+3)^{17}.} \tag{1}
$$

**Consequences for one survivor.** Suppose a survivor starts below $K$. Take its first state above $K$ as $x$. Every visited return then contributes to the count $C_{8/5}(K,n)$ of [Bands](Bands.md) for **all** finite depths $n$. For any $D$, among more than $B(D)$ distinct indices with $K$ above that start, at least one count must exceed $D$. This also yields the following sufficient tests.

* Given $D$ growing arbitrarily large, it suffices to have more than $B(D)$ distinct indices, each with some $K$ and some depth giving count at most $D$, with the minimum $K$ in those batches tending to infinity.
* Take any sequence $K^{(i)}\to\infty$ with distinct indices $j$. For any one survivor, all sufficiently large $J$ have at most $O(\sqrt J)$ values $1\le i\le J$ where even one depth gives count at most $\lfloor(\log_2 J)/128\rfloor$. Indeed $B(\lfloor(\log_2 J)/128\rfloor)=O(J^{60/128}(1+\log J)^{17})=O(\sqrt J)$. The finitely many small starts do not change the order.
* Thus if heights are measured up to $X$, one survivor yields $\gg\log\log X\cdot\log\log\log X$ permanent return-class starts. Use $K=K_j$ and sum over disjoint intervals with $K_{j+1}\le X$.

[W148](https://research-crafter.com/p/collatz/docs/W148) and [N404](https://research-crafter.com/p/collatz/map?step=N404) already give related bounds via periodic coverage and a comparable cumulative growth rate for letter changes on a fixed orbit. Here we use a direct congruence test for finite crossings. It also bounds short arithmetic representations unrelated to decompositions of the path into runs.

## Congruence from a crossing

Stop at the first $y>K^{8/5}$. Write $W_i,M_i$ for the products of row denominators and numerators up to date $i$, and $W,M$ for the final ones. Put $U_i=W_i/M_i$. A maximal A run $[a,b)$ contributes $U_a-U_b$ to $R$ in $x=R+(W/M)y$. Each A run after the first must start immediately after B and therefore contributes a return-class state. Hence
$$
 x-\sum_{i=1}^t r_i\equiv0\pmod W,
 \qquad r_i=\pm 2^{b_i}/3^{a_i},\qquad t\le 2D+2.
$$
Here the terms are the signed $U$ values of the successive endpoints. Denominators are odd. Both lists of nonnegative integer exponents are strictly increasing and $0<|r_i|\le1$. The parameters satisfy
$$
 W\ge xK^{1/100},\qquad M\le K^{13}. \tag{2}
$$
Indeed $x\le K^{257/256}$ and $M\le W^{317/200}$ since $3^{200}<2^{317}$. From $K^{8/5}<y\le xW^{117/200}$ we obtain the first inequality by $(8/5)-(317/200)(257/256)>(117/200)/100$. Both possible multipliers $f$ satisfy $f\le(f/w)^{20}$, where $w$ is the row denominator. Also $M/W\le y/(x-1)$ by the inverse equation and $0\le R\le1$. Hence $M\le(3K^{3/5})^{20}\le K^{13}$. There must be at least one A run since $W>x$.

## Counting solutions of the congruence across scales

We need only $W$ a power of two, the first inequality of (2), $3^{a_i}\le K^{13}$, and the displayed congruence with $K<x\le3K/2$. Initially suppose the two exponent lists are nondecreasing and no nonempty subset of
$$
 Z=(x,-r_1,\ldots,-r_t)
$$
sums to zero. The actual endpoints satisfy the subset condition. Among any of their signed terms the least 2-adic valuation is unique. A sum involving $x$ cannot vanish because $\sum|r_i|\le\sum_{m\ge0}(8/9)^m=9$.

Write $d=t+1\ge2$ and $S=\{\infty,2,3\}$. Use the standard absolute values, the maximum norm at each place, and the projective height $H=\prod_{v\in S}\|Z\|_v$. All outside norms equal one. We have
$$
 K<H\le K^{15}.
$$
Indeed the real maximum is $x$, and the product of the two finite norms is at least $1/|r_1|$ and at most $K^{13}$. At infinity and three use the coordinate forms. At two replace the first form by the sum of all coordinates. Let
$$
 u_{iv}=-\log_H\left(|L_{iv}(Z)|_v/\|Z\|_v\right).
$$
These numbers are nonnegative. For each term coordinate $i>1$, their sum over the three places is one by the product formula. For the first coordinate the real exponent is zero. Its finite exponents sum to at least $1+1/1536$, since the product of the unnormalized absolute values of its forms is at most $x/W\le K^{-1/100}\le H^{-1/1536}$.

### A grid with only exponentially many choices

For the first coordinate use **clipped** exponents $u'_{1v}=\min(u_{1v},1+1/1536)$ at the two finite places. Their sum is still at least $1+1/1536$ even for general signed representations. All other exponents are unchanged. Put $m=4096d$. Round both finite exponents in each coordinate down to multiples of $1/m$. For $i>1$ use the real lower bound obtained by subtracting both rounded exponents and $2/m$ from one, or zero if larger. This is a valid lower bound for the real exponent. The total loss from the required sums is at most $2d/m$. We thus have lower bounds summing to at least $d+1/6144$. Rescale them all by the same factor at most one to sum to exactly $d+\epsilon$, $\epsilon=1/8192$.

For each finite place the rounded term exponents form an ordered list, since the original $b_i$ and $a_i$ are ordered. Such a list can be chosen in at most
$$
 {m+d-1\choose d-1}\le{m+d\choose d}\le(e\cdot4097)^d < 2^{14d}
$$
ways. Each first coordinate has fewer than $2^{13}d$ choices. Thus there are at most $2^{26+28d}d^2$ patterns.

### The quantitative theorem

Use [Evertse and Ferretti, Corollary 1.3, pp. 516–517](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=5) over the rationals. The forms at each place are independent and belong to the coordinate forms together with their sum. Negate the rescaled lower bounds to obtain the exponents in their system (1.2). They are nonpositive with sum $-d-\epsilon$. Their exceptional proper subspace is defined by vanishing subset sums as in (1.7), so it contains none of our vectors. For each pattern the allowed heights are below $d^{d/\epsilon}$ or in at most
$$
 10^6 2^{2d}d^{12}\epsilon^{-2}\log(6d/\epsilon)
$$
intervals $[Y,Y^\omega)$ with $\omega=2d\epsilon^{-1}\log(6d)$. Here and in the theorem $\log$ means natural logarithm. The number of intervals is at most $2^{50+2d}d^{13}$ and $\omega\le2^{16}d^2$.

For one such interval, $2^j<\log_2 H\le30\cdot2^j$ bounds the number of possible indices by $1+\log_2(30\omega)\le 32d$. The initial heights below $d^{d/\epsilon}$ also give at most $32d$ indices. Multiplying by the number of patterns and summing over $d$ proves the estimate below.

* At one fixed dimension $d$ there are at most $2^{82+30d}d^{16}$ indices. Summing through $d=2D+3$ gives (1).
* More generally, for any congruence of the indicated size with at most $T\le K$ terms, the same bound (1) with $2D+3$ replaced by $T+1$ holds if the exponents are ordered. Delete nonempty zero subsums first. The argument cannot delete every term, since $W>x$, and no subsum involving $x$ can vanish since $x>K\ge T$. The entire congruence proof thus applies to arbitrary signed terms satisfying the bounds, even when their values cannot come from a sequence of rows.
* Without requiring the two exponent lists to increase together, sort by $b_i$ and allow an extra factor $T!$ for the ordering at three. For example the number of exceptional indices with any such representation using at most $T$ terms is $\exp(O(T\log(2+T)))$. This applies in particular to an unrelated shorter representation of the same residue as the actual inverse correction.

[Integer checks](check_quantitative.py) verify the inequalities behind the mesh, sample crossing identities, and the necessity of excluding vanishing subsums. They do not locate the exceptional heights. No argument here establishes the needed small count at an unbounded family of scales.
