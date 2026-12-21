# Whole intervals covered by earlier or later copies

**Written proof for independent review.** This gives a jump test on a single finite word. The threshold is ineffective. The proof uses the translated monomials and the integration of ranks in [N196](https://research-crafter.com/p/collatz/map?step=N196), which credits [N171](https://research-crafter.com/p/collatz/map?step=N171) and [W140](https://research-crafter.com/p/collatz/docs/W140). N196 counts distinct factors of a parity word on high trajectories. Here we count the **union of the full copied intervals** in a row word, allow a bounded number of disagreements per copy and bound the last jump even for a symbolic word. The argument below gives the needed rank comparison explicitly.

## Test on a word

Read $N$ rows from $(13,27)$. A has width 2 and multiplier 3, B has width 8 and multiplier 9. Write $W_j=2^{D_j}$ and $3^{E_j}$ for the products of widths and multipliers before edge $j$. Write $e_i=E_{i+1}-E_i$, so $e_i=1$ on A and 2 on B, and put $E(U)=\sum_{i\in U} e_i$. Let $\alpha=\log_2 3$. A jump is an absolute change of at least $1/24$ in the ratio of the lifted base to its scale. Let $J$ be its last occurrence. Either first row gives a jump since the initial ratio $13/27$ changes to $19/81$ on A and $45/243$ on B.

Fix $0<\theta\le1$ and an integer $h\ge0$. Choose any $\theta N\le k\le N$. For each $0\le a<b\le N-k$ whose length-$k$ row words differ in at most $h$ positions, take the interval $[b,b+k)$. Write $R$ for the union of **all** these intervals, with each row counted once. Overlap of any kind is allowed. One can instead use all the earlier intervals $[a,a+k)$, taking that convention throughout. Both choices satisfy
$$
\boxed{\quad D_J\ \ge\ D_N-\alpha E([0,N)\setminus R)-o(N).\quad} \tag{1}
$$
Here and below the error divided by $N$ tends to zero uniformly over the words and choices of $k$ for fixed $\theta,h$. Equivalently, one may subtract $\epsilon N$ for every fixed $\epsilon>0$ once $N$ is sufficiently large. Taking intervals of **all** lengths at least $k$ gives the same union since one may restrict each match to overlapping subintervals of length $k$.

For an ordinary survivor with fixed $X=F(u)$, the [two-date bound](Window.md) bounds $D_J$ on its original reading independently of $N$. So a positive linear lower bound from (1) forces a jump beyond both dates. For a reading restarted at physical offset $d$, add $\log_2(W_d^{\rm orig}/m_d)$ to the right of (1) to bound $\log_2(W_{d+J}^{\rm orig}/m_d)$, where $m_d=3^{E_d^{\rm orig}}$. A lower bound that grows linearly with $N$ here also contradicts survival from the fixed $X$.

## How many windows must stand alone?

Let $A,B$ now denote the numbers of the two rows in the prefix. Define
$$
T=E_N-D_N/\alpha=(1-1/\alpha)A+(2-3/\alpha)B.
$$
On a single ordinary survivor (1) implies $E(R)\le T+o(N)$ for each direction. Since $e_i\ge1$, at least
$$
 N-2T-o(N)\ \ge\ (2\log_3 2-1)N-o(N)
$$
rows lie in **no** length-$k$ interval with a copy differing in at most $h$ places anywhere else in the prefix. The right-hand fraction is about $26.19\%$. Each additional B increases the lower bound $N-2T$ by $4/\alpha-2$ compared with an A.

In fact at least
$$
N-k+1-2\max(0,T-k+1)-o(N) \tag{2}
$$
length-$k$ windows differ in more than $h$ places from every other length-$k$ window. For either direction, if $S$ is the nonempty set of starts included in its union, then $|R|\ge |S|+k-1$ by including the $k-1$ rows after the last start. Subtract both sets of starts to get (2). If $k>T$ by a positive linear margin then every window stands alone for large $N$.

For instance at $k=\lfloor N/4\rfloor$, even in the worst mix of rows, at least $(2\log_3 2-3/4)N-o(N)$ windows stand alone. These are restrictions on one path at every sufficiently large scale. They leave open whether an integer can produce words avoiding all these matches.

## A signed trajectory from the last jump

Put $K=J+1$. The [quiet-tail construction](Beyond.md#why-a-quiet-ending-gives-a-small-signed-integer) gives integers $z_0,\ldots,z_N$ with
$$
 2z_{i+1}=3z_i-7\quad(\mathrm A),\qquad
 8z_{i+1}=9z_i\quad(\mathrm B),\qquad
 z_0\equiv10\pmod{27},\qquad |z_0|+7\le1512 W_J. \tag{3}
$$
For clarity, write $b_i,P_i$ for the lift's base and scale, $w_i,f_i$ for the width and multiplier, and $d_i$ for its digit, $0\le d_i<w_i$. The lift obeys $P_{i+1}=f_i P_i$ and $w_i b_{i+1}=f_i(b_i+P_i d_i)-\mathbf1_{\mathrm A}$. On quiet edges from $K$ onward there is a common $c\in\{0,\ldots,7\}$ with $7d_i=(w_i-1)c$. Indeed for $r_i=b_i/P_i$ and $c_i=7d_i/(w_i-1)$, a quiet edge has $|r_i-c_i/7|<2/21$ and $|r_{i+1}-c_i/7|<1/21$ by the lift equations and $P_i\ge81$. Consecutive centers must agree by the strict inequalities. If $K=N$ just use $c=0$.

Set $t_N=-c$ and $t_i=7d_i+w_i t_{i+1}$. Then $t_K=-c$, $-7W_K\le t_0\le7W_K-7$, and $z_i=7b_i+P_i t_i$ gives (3) using $W_K\le8W_J$.

## Counting a reused word only once

Here is the arithmetic lemma used in (1). Consider any sequence of partitions into a bounded number of pieces of these two kinds.

* An occurrence of one of a bounded list of ordinary words, called slots. The list can change with $N$, but occurrences of the same slot within one partition have identical row words.
* A word having a period of length $o(N)$, including a possible partial last repetition.

For slot $j$ let $E(j)$ be its multiplier exponent. For integers satisfying (3),
$$
 D_N\le \log_2 |z_0|+\alpha\sum_j E(j)+o(N), \tag{4}
$$
with each slot counted only once. The lemma does not assume exponential initial height.

### A finite sum

For any word of multiplier $m$ and width $v$ the signed map is $z\mapsto(mz-7C)/v$, where $0\le C\le m-v$ by composition. Put $U_i=2^{D_i}/3^{E_i}$, so $U_i\le(8/9)^i$. An ordinary occurrence on $[a,b)$ subtracts $7U_a C/m$ from $U_a z_a$ to give $U_b z_b$. For a periodic piece use the center $s=7C_0/(m_0-v_0)\in[0,7]$ of a period and its rotated center $s'$ at the exit. Cyclic rotation carries the center to the next center by the affine equations. Thus the increment is $-U_a s+U_b s'$. Use the unreduced denominator $m_0-v_0$ at both ends since rotation preserves multiplier and width. The product $\Delta$ of these denominators over the bounded number of periodic pieces is odd and $2^{o(N)}$, using 1 for an empty product.

This gives a sum
$$
 Z=\Delta U_N z_N=\sum_i M_i \gamma_{r(i)}. \tag{5}
$$
The initial term is $\Delta z_0$ with $M_i=1$. For an ordinary piece on $[a,b)$ use $M_i=-2^{D_a}/3^{E_b}$. For the two centers use $-U_a$ and $U_b$. The nonzero integer coefficients $\gamma_j$ consist of $\Delta z_0$, one $7\Delta C$ for each slot with $C\ne0$, and the cleared centers for the periodic pieces, omitting zeros. Thus
$$
 \sum_j\log_2|\gamma_j|\le \log_2|z_0|+\alpha\sum_j E(j)+o(N). \tag{6}
$$
The binary exponent of $M_i$ is $D_a$ for an ordinary piece, $D_a$ or $D_b$ for a center, and zero initially. Each term other than the initial one has size at most $7\Delta U_l$ at its corresponding edge index $l$. Also $|Z|\ge3\Delta$ because $U_N z_N=z_0-7C/3^{E_N}$ for the full correction and $z_0\equiv10\pmod{27}$. Consequently, keeping just the terms before any cut at a positive fraction of $N$ in binary exponent gives $Z(1+O(2^{-cN}))$ for some $c>0$ depending on the cut. In fact $D_l\le3l$, and the number of terms is bounded. Comparing with the **final** value gives this approximation even when the signed start is small.

### The only external theorem

We use [Schlickewei's Subspace Theorem, Bilu Theorem 2.3](https://smf.emath.fr/sites/default/files/2025-03/AST317__sample.pdf#page=5) at infinity, two and three. For an integer vector, a fixed system of independent rational forms at each place and a product of their absolute values below a fixed negative power of the maximum coordinate norm, the solutions lie in finitely many proper rational subspaces. We use $|p|_p=p^{-1}$. Multiplying a vector by a common power product of two and three leaves this product of forms unchanged. In dimension one the product formula gives the needed lower bound directly.

Work by contradiction on a sequence violating (4) by a positive multiple of $N$. Pass to subsequences where the piece pattern and zero terms are fixed, all exponents divided by $N$ converge and $N^{-1}\sum\log_2|\gamma_j|\to S$. Put $t=\lim D_N/N>S$. By a diagonal subsequence, each rational linear relation among the sequences of monomials generated by the $M_i$, and their products with any $\gamma_j$ or $Z$, either holds eventually or fails eventually. There are countably many such relations. We use vector spaces of these sequences over $\mathbb Q$ modulo eventual equality.

Modulo eventually constant rational factors the monomials generate a finitely generated free abelian group. Indeed their exponent pairs are integer sequences modulo eventually constant pairs, a torsion-free group. Choose positive representative monomials $G_1,\ldots,G_g$ of a basis and write $G^l=\prod_j G_j^{l_j}$. Each $M_i$ is a fixed nonzero rational times one such monomial. Write $u(l)=\lim \nu_2(G^l)/N$.

For any fixed finite collection of distinct $l$ and fixed nonzero rational coefficients $c_l$, the sum $\sum_l c_l G^l$ cannot be exponentially small compared with $\max_l G^l$ along an infinite subsequence. Here are details.

1. First the monomials are independent as sequences. Otherwise take a minimal relation among $m$ of them. Two would have constant ratio, so $m\ge3$. Normalize all $m$ by a common power product of two and three to primitive integer coordinates of maximum $H$. Then $H\to\infty$, since a bounded subsequence gives fixed ratios on an infinite subsequence, excluded by extraction. At each of the three places omit a largest coordinate in local absolute value. The other $m-1$ coordinates are independent forms in any fixed $m-1$ of the coordinates, by the relation with all coefficients nonzero. Fix these choices on a subsequence. The product of their values over the places is $1/H$, since each individual coordinate has product one and the local maxima at two and three are one. The Subspace Theorem supplies a relation on a proper subset on an infinite subsequence, a contradiction.
2. For exponential smallness, keep all coordinates at two and three. At infinity replace a largest one by the sum, fixing its index on a subsequence. The product is exponentially small, while ordinary sizes after clearing denominators by powers of two and three are $2^{O(N)}$. The theorem would give a dependence, already excluded.

### Comparing ranks across cuts

Take the box $[-H,H]^g\cap\mathbb Z^g$ with $L$ elements, keeping $H$ fixed while $N$ grows. Call $l$ interior if every shift in (5) added to $l$ stays in the box. The number $I$ of interior points satisfies $I/L\to1$ as $H\to\infty$. Make the finite list
$$
 \gamma_j G^l\ \text{ of date }u(l)\quad(l\text{ in the box}),\qquad
 ZG^l\ \text{ of date }u(l)+t\quad(l\text{ interior}).
$$
These dates are normalized binary exponents used for ordering, without the valuations of the integer coefficients. The second group lies in the span of the first by (5), using only vectors of no greater date. All vectors have binary valuation at least their date times $N$ up to $o(N)$, using integrality of $z_N$ for the second group.

Let $d_-$ and $d_+$ be minimum and maximum sums of dates of bases selected from this list. Greedy selection in increasing order, preferring the first group in ties, gives a minimizing basis entirely in the first group. Use it as forms both at infinity and three. For each such vector the product at these two places is at most $|\gamma_j|2^{\nu_2(G^l)}$. At two use a maximizing basis. Express all forms in any fixed basis of the list, so the coefficients are fixed rational numbers and each system is independent. The binary log of the product over the three places is at most
$$
 N(LS+d_{-}-d_{+})+o(N).
$$
Indeed each coefficient is counted at most $L$ times. After clearing the input vector's denominators by powers of two and three its norm is $2^{O_H(N)}$, and the product is unchanged. A strictly negative coefficient of $N$ would make the product smaller than a fixed negative power of this norm. In dimension at least two the Subspace Theorem then places infinitely many input vectors in one proper rational subspace. Its nonzero defining equation gives a fixed dependence among the original basis sequences on a subsequence, since clearing denominators used a common factor. Diagonal extraction makes this an eventual dependence, contradicting the choice of basis. Dimension one is excluded by the product formula. Hence $d_+-d_-\le LS$.

For a real cut $q$ away from all dates, write $A_q,B_q$ for the spans strictly below and above $q$. The difference in counts above $q$ between a descending greedy basis and an ascending one is $\dim B_q-(\operatorname{rank}-\dim A_q)=\dim(A_q\cap B_q)$. Integrating these counts gives
$$
 d_+-d_-=\int_{\mathbb R}\dim(A_q\cap B_q)\,dq.
$$
Every interior $l$ with $u(l)<q<u(l)+t$ contributes a vector to this intersection. Take (5) multiplied by $G^l$, keeping the right-side terms below $q$. It also belongs to $B_q$ by subtracting the other terms from $ZG^l$. Since $q-u(l)>0$, its value is $G^l Z(1+O(2^{-cN}))$ by the cut estimate. Here the fixed cut avoids the limiting dates. Each omitted term therefore has original binary exponent at least $(q-u(l))N/2$ for large $N$. For each fixed cut the finitely many crossing vectors are independent. A relation, divided by the common nonzero $Z$, would make a sum of the distinct $G^l$ exponentially small, as excluded above. Each interior point crosses an interval of length $t$. Thus $It\le LS$, giving $t\le S$ as $H\to\infty$. This contradiction proves (4).

## From all copies to a bounded list of slots

Assume (1) fails by a linear margin along some sequence. Choose a minimal subfamily of the length-$k$ intervals covering $R$. There is no triple overlap, since in any such triple the outer intervals cover the middle one. Hence there are at most $2N/k$ selected intervals. Split $R$ into a bounded number of disjoint pieces at their endpoints and assign to each piece a containing selected interval and its matched source. Isolate the mismatch rows as singleton exceptions. There are boundedly many such rows, charged as ordinary slots of total exponent $O(1)$. The other pieces have exact translated sources, all toward the same direction.

After passing to a subsequence fix the number of pieces and take limits of the absolute translation distances divided by $N$. A piece with translation distance $o(N)$ has that distance as a period whenever the piece is longer than that distance, by overlap. Otherwise the piece itself is short. Either way this is a periodic piece of period $o(N)$. All remaining translations have distance at least $cN$ for a fixed $c>0$.

Trace those remaining pieces to their sources, splitting at each boundary of the original partition that the translated interval crosses. A trace follows one direction and moves at least $cN$ each time. Each original row can undergo at most $1/c$ such moves before leaving $[0,N)$, and each split uses at most the number of pieces in the original partition. Thus the recursion has bounded depth and bounded branching, even for overlapping copies. Every final source is a subword of the complement of $R$, an exceptional row or a short-period piece. Subwords of short-period pieces still admit periods $o(N)$, using their own length if shorter. Refine each complementary interval at all final source endpoints within it. Use each resulting subinterval as one ordinary slot, spelling copied occurrences with the same slots. This gives a bounded number of pieces, and the sum of ordinary slot exponents is at most $E([0,N)\setminus R)+O(1)$.

Apply (4) and $\log_2 |z_0|\le D_J+\log_2 1512$ from (3). This contradicts the assumed margin and proves (1). The bounded-list argument is why the error is uniform for fixed $\theta,h$. It gives no uniform estimate when $k/N$ goes to zero or when $h$ grows.
