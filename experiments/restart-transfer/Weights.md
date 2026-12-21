# Returns on a single path cannot all cluster in one short range

**Written proof for review.** Keep the [moving interval](Bands.md) and put
$$
 \beta=\log_2 3,\quad c>\beta,\quad \delta=(c-\beta)/\beta .
$$
Write $E(K,n)$ for the positive integers $K<x\le K^c$, $x\equiv9\bmod18$ completing $n$ ordinary rows. All lower bounds below hold simultaneously for every $n$ if there exists even one permanent survivor above one. We use only returns on that same path.

**Example at $c=8/5$.** For each $K$ ignore any one interval of the form $[R,RK^{3/320}]$, anywhere in the band. It suffices to prove that the number of remaining starts in $E(K,n)$ is bounded along unbounded $K$, at one depth chosen for each $K$. There is no restriction on how many starts are in the ignored interval. Indeed $\delta>3/320$ follows from $3^{323}<2^{512}$. This is exactly one bin in a partition into 64 equal logarithmic bins. Even the second most populous bin must have count tending to infinity on a permanent path.

## A weighted test allowing exceptions

More generally let $J$ be the union of at most $m$ intervals $[u_j,v_j]$ of positive reals with $\sum_j\log(v_j/u_j)\le h\log K$ for fixed $0\le h<\delta$. Allow any additional set $D$ of at most $d$ integers. The constants $m,d$ are fixed. Everything else including $J,D$ may vary with $K,n$. Define two local weights
$$
 a(x)=\nu_2(x-1),\quad b(x)=\lfloor\nu_3(x)/2\rfloor,\qquad
 g(x)=a(x)\log(3/2)+b(x)\log(9/8),\quad w(x)=a(x)+b(x).
$$
Then a permanent path forces
$$
 \sum_{x\in E(K,n)\setminus(J\cup D)} g(x)
      \ \ge\ (\delta-h-o(1))\log K. \tag{1}
$$
For every fixed $0<\theta<1$ it also forces
$$
 \inf_{n,J}\ \frac{\sum_{x\in E(K,n)\setminus J}w(x)^\theta}
 {(\log K)^\theta}\ \longrightarrow\infty . \tag{2}
$$
For instance an $O(\sqrt{\log K})$ bound on the sum of the square roots of $w(x)$ off the ignored interval, along an unbounded sequence of $K$, suffices to exclude even one survivor. This allows an unbounded number of small-weight exceptions. A bound of that size on the **unweighted** count alone would not establish (2)'s failure.

## Proof on one increasing chain

Start a segment at the first state $X>K$ and end it at the first $Y>K^c$. As in [Bands](Bands.md), $X\le3K/2$, $Y\le3K^c/2$ and there are $O(\log K)$ rows. Partition the segment at every AB transition. Apart from an initial run of A and a final run of B, possibly empty, this gives consecutive pairs of runs $B^b A^a$ with both exponents positive. Their central states $x$, the A inputs following B, are distinct members of $E(K,n)$ for every $n$. Each B output is divisible by nine. Each A output is $1\bmod3$. Hence $b\le b(x)$ with equality if the preceding A lies in the segment. Since $2^a$ divides $x-1$, we also have $a\le a(x)$. Thus each log slope is at most $g(x)$.

Discard the endpoint runs and **any bounded number** of these pairs. Call the others retained. Let $M,W$ denote the numerator and denominator products over all rows, and $M_*,W_*$ the corresponding products over the retained ones. We claim
$$
 W\ \le\ X M_* \, K^{o(1)} . \tag{3}
$$
There are boundedly many contiguous retained segments. Write the inverse equation in order
$$
 X=\sum_j r_j+(W/M)Y.
$$
For each discarded A run $[s,t)$ use two terms $1/\lambda_s,-1/\lambda_t$, where $\lambda_i$ is the cumulative slope before row $i$. Discarded B runs contribute zero. For each retained segment beginning at $s$ with numerator product $m_j$, use the one term $C_j/(\lambda_s m_j)$ given by its inverse constant, with $0\le C_j\le m_j$. All terms have magnitude at most one, denominators supported on two and three and polynomial height in $K$. The product of a nonzero term's absolute values at infinity, two and three is one for the discarded terms and at most $C_j$ for a retained term.

If (3) fails by a fixed power of $K$ infinitely often, fix the term types and number on a subsequence. As in the [sparse representation argument](Bands.md), omit zero terms and eliminate fixed rational dependencies by passing to further infinite subsequences until a sublist remains independent on every infinite subsequence. The sum is now a fixed rational linear form $R$ on the remaining terms. Including $X$ preserves independence because the terms are bounded. If the list is empty $W$ divides $X$. Otherwise apply [Schlickewei's Subspace Theorem, Bilu Theorem 2.3](https://smf.emath.fr/sites/default/files/2025-03/AST317__sample.pdf#page=5) to this vector with the coordinate forms except at two, where $X$ is replaced by $X-R$. Since $Y$ is integral, this form has 2-adic absolute value at most $1/W$. The product over the three places is at most $X M_*/W$. Clearing powers of two and three preserves this product and keeps polynomial height. Failure of (3) gives a fixed rational dependence on an infinite subsequence, a contradiction.

Let $H=\log(M_*/W_*)$. From (3), $\log(W/W_*)\le\log K+H+o(\log K)$. Each omitted row has numerator at most its denominator raised to $\beta$. Consequently
$$
 (c-1)\log K-O(1)\le\log(Y/X)\le H+(\beta-1)\log(W/W_*)
 \le \beta H+(\beta-1)\log K+o(\log K).
$$
This proves $H\ge(\delta-o(1))\log K$ after any bounded number of deletions.

Discard the pairs whose centre is in $D$ and those whose open range from initial to final state contains an endpoint of any interval of $J$. There are at most $d+2m$ such pairs, by disjointness of the open ranges. A remaining pair centred in $J$ has its whole range inside $J$. For these pairs the sum of logarithms of actual growth factors is at most $h\log K$. Replacing actual growth by slope changes this sum by $O((\log K)/K)$ since each row contributes error at most $\log(3K/(3K-1))$. This proves (1).

Finally suppose the ratio in (2) stays bounded by a constant $B$ along some sequence of $K,n,J$. Delete the $d$ largest normalized weights $t_x=w(x)/\log K$ off $J$, or all if fewer. Each remaining $t_x$ satisfies $t_x^\theta\le B/(d+1)$, giving
$$
 \sum_{\rm remaining} t_x\le B\big(B/(d+1)\big)^{(1-\theta)/\theta}.
$$
For a sufficiently large **fixed** $d$ this contradicts (1) since $g(x)\le w(x)\log(3/2)$. The argument is uniform in the choice of all exceptional sets of the specified sizes.

## All witnesses fit one list of possible predecessors

For an integer $K$ and $y\in E(K,n)$ form the finite list
$$
 \mathcal L_K(y)=
 \left\{\left\lceil\frac y\lambda\right\rceil:
 \lambda=(3/2)^i(9/8)^j\le (y-1)/K,\quad i,j\in\mathbb N_0\right\}.
$$
This list has $O_c((\log K)^2)$ entries because each ratio is at least $9/8$ per row and $y\le K^c$. It uses only the two row counts, with no search through their order.

For a permanent path there is one such $y$ at every large $K$ that works simultaneously at every depth and for all allowed deletions. Both (1) and (2) hold with $E(K,n)$ replaced by $E(K,n)\cap\mathcal L_K(y)$. To see this, (1) on the path ensures at least one return in the band. Take the last such return $y$ on the path. All earlier returns $x$ used in the proof reach $y$ by a finite segment. Its inverse equation $x=R+y/\lambda$ has $0\le R\le1-1/\lambda<1$, by composing the two inverse rows which preserve $[0,1]$. Thus
$$
 x=\lceil y/\lambda\rceil=1+\lfloor(y-1)/\lambda\rfloor,\qquad
 K\le x-1\le(y-1)/\lambda .
$$
Here the second rounding formula uses the stronger bound $R\le1-1/\lambda$. This also covers $x=y$ via the empty segment. [Packet.anchor](Relaunch/Anchor.lean) verifies both rounding identities and the multiplier bound. The argument applies to segments truncated at either end, regardless of the positions within runs. Overcounting by the list is harmless.

In particular an upper bound as in the example for **every** candidate $y\in E(K,n)$ along one unbounded sequence of $K$ is sufficient even with no bound on the total size of $E(K,n)$. The ignored interval can depend on $y$. A list entry need not follow a legal segment to $y$.

[Exact checks](check_weights.py) verify the finite decompositions, local weights, products and the two rounding identities on all subsegments. The Subspace Theorem step is ineffective. The upper bound along unbounded $K$ is still missing.
