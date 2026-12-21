# What one infinite path would force at several primes

**Written proof for review.** By [N4337](https://research-crafter.com/p/collatz/map?step=N4337), failure of the all-budget assertion would give one fixed positive integer $x_0>1$ with every step allowed. We derive restrictions on that single path. They do not rule it out. Whether the limiting scale below is algebraic remains open. The argument uses the same several-place Subspace Theorem as [Copies](Copies.md), applied directly to ordinary states.

## One real scale

Write $x_{i+1}=(f_i x_i-d_i)/w_i$, with $(f,w,d)=(3,2,1)$ on A and $(9,8,0)$ on B. Put
$$
 \lambda_i=M_i/W_i=\prod_{j<i} f_j/w_j,\qquad h_i=\log\lambda_i.
$$
Logs without a base are natural. The quantities $x_i/\lambda_i$ decrease weakly and $(x_i-1)/\lambda_i$ increase weakly. Their difference tends to zero. Thus for a single $L\in[x_0-1,x_0]$,
$$
 x_i=L\lambda_i+\delta_i,\quad 0\le\delta_i\le1,\qquad
 \delta_i=(w_i\delta_{i+1}+d_i)/f_i.
$$
In particular $\delta_i\ge1/3$ at A and $\delta_i\le8/9$ at B. This is the same limit as in [Quantile](Quantile.md).

One elementary consequence holds regardless of the row frequencies. If $B_i$ counts the B rows before $i$, then
$$
 \log_{4/3} x_i=\log_{4/3} L+i\log_{4/3}(3/2)-B_i+O((8/9)^i).
$$
The rotation angle is irrational by unique factorization. The fractional parts are uniformly distributed even along every fixed arithmetic progression, by the irrational rotation theorem. For example the base-$4/3$ significand is at most $t\in[1,4/3]$ with limiting frequency $\log_{4/3}t$.

## An unconditional bound summed across sites

Fix any finite set of primes $S$ containing 2 and 3. Put $P(m)=\prod_{p\in S}p^{\nu_p(m)}$ for nonzero integers $m$. Fix an integer $k\ge1$ and $\eta>0$. At dates
$$
 \eta N\le i_1<\cdots<i_k\le N,\qquad i_{j+1}-i_j\ge\eta N,
$$
choose rational numbers $r_j=v_j/u_j$ with $u_j\ge1$ and $\max(u_j,|v_j|)=\exp(o(N))$. Suppose $r_j\notin[0,1]$. Also allow $r_j=0$ at A sites or $r_j=1$ at B sites. Then
$$
 \boxed{\quad\sum_{j=1}^k\log P(u_j x_{i_j}-v_j)\le h_{i_k}+o(N).\quad} \tag{1}
$$
The statement concerns any such sequence of selections as $N\to\infty$. The prime factors at all these sites together are bounded by one final height, up to the subexponential error.

For instance a nonzero repeated block of $\ell=o(N)$ low base-$p$ digits, repeated to fill the first $m$ digits, implies
$$
 p^m\mid (p^\ell-1)x_i+a,
$$
where $0<a<p^\ell$ represents the block starting with the units digit. This follows by summing a geometric progression modulo $p^m$, and allows a partial final block. Thus (1) bounds the sum of the lengths of such repetitions weighted by $\log p$, even with a different prime from $S$ at each selected date.

**Proof.** We use [Schlickewei's Subspace Theorem, Bilu Theorem 2.3](https://smf.emath.fr/sites/default/files/2025-03/AST317__sample.pdf#page=5). At infinity and the listed primes use a fixed system of independent linear forms per place, algebraic at infinity and rational at the finite places. For integer inputs of norm $\le\exp(O(N))$, a product of all their local absolute values $\le\exp(-cN)$, $c>0$ fixed, gives a fixed nontrivial rational dependence along an infinite subsequence. In dimension one the product formula suffices. Common scaling by powers of two or three preserves this product.

Use the coordinates
$$
 Y_j=(x_{i_j}-r_j)/\lambda_{i_j}
     =L+(\delta_{i_j}-r_j)/\lambda_{i_j}.
$$
Each error has magnitude $\exp(-h_{i_j}+o(N))$, since $|\delta_{i_j}-r_j|$ is at least $1/u_j$ outside the unit interval and at least $1/9$ in the allowed endpoint cases. Consequently there is no fixed nonzero rational relation on any infinite subsequence. Taking limits in a relation makes its coefficients sum to zero. Among the remaining errors the earliest nonzero coefficient dominates, since consecutive $h$ values increase by at least $\eta N\log(9/8)$.

At infinity take $Y_k$ and the successive differences $Y_j-Y_{j+1}$. Their product in absolute value is at most $\exp(-\sum_{j<k}h_{i_j}+o(N))$. At every finite place take the coordinates. The product of the finite factors on $Y_j$ is
$$
 \lambda_{i_j}P(u_j)/P(u_jx_{i_j}-v_j).
$$
Multiplying all coordinates by $\prod u_j$ costs at most $\exp(o(N))$ and the remaining denominators are powers of three. After clearing them the input norm is at most $\exp(O(N))$. Failure of (1) by a fixed positive multiple of $N$ would give the excluded dependence.

### A frequency bound for returns near any fixed integer

For a prime $p$, a fixed integer $r\notin[0,1]$ and $0<\rho<1$, count dates $i\le N$ with $x_i\ne r$ and
$$
 p^{\nu_p(x_i-r)}\ge\lambda_i^\rho .
$$
Their number is at most
$$
 \left(\frac{1}{-\log(1-\rho)}+o(1)\right)\log N. \tag{2}
$$
In particular take $p=2$ and $r=x_0$. A copy of the initial rows starting at $i>0$ with width at least $\lambda_i^\rho$ gives such a date, by subtracting the two affine recursions.

To see the spacing first, a block from one hit $a$ to a later hit $b$ has map $(mx-C)/v$ with $0\le C\le m-v$, $m>v$. Then $(m-v)r-C$ is nonzero, divisible by at least the smaller of the two powers of $p$, and has magnitude at most $(|r|+1)9^{b-a}$. Hence $b-a$ is at least a fixed positive fraction of $a$ eventually.

Assume infinitely many hits, with $H_j=h_{i_j}$ in chronological order. For every fixed $m\ge2$, (1) yields
$$
 \rho(H_j+H_{j-1}+\cdots+H_{j-m+1})\le H_j+o(H_j).
$$
Indeed on a violating subsequence take limits of the last $m$ dates divided by $i_j$, discard those tending to zero, and apply the spacing estimate to the rest. Now choose $1<R<1/(1-\rho)$. There are $m$ and $0<c<\rho/(1-\rho)$ with $c\sum_{l=1}^{m-1}R^{-l}>1$. Eventually $H_j\ge c\sum_{l=1}^{m-1}H_{j-l}$, giving $H_j\ge c'R^j$ by induction for some $c'>0$. Since $H_j\le i_j\log(3/2)$, letting $R$ increase proves (2).

## If the real scale is algebraic

There are stronger restrictions under this additional hypothesis. In the following, a lower bound $\exp(-o(b))$ means at least $\exp(-\epsilon b)$ for each fixed $\epsilon>0$ eventually.

* For any integers $u\ge1,v$ of size $\exp(o(b))$, with **no restriction** on $v/u$,
$$
 \frac{|u\delta_b-v|}{P(u x_b-v)}\ge\exp(-o(b)).
 \tag{3}
$$
* Uniformly for $0\le a<b$,
$$
 \frac{|\delta_b-\delta_a|}{P(x_b-x_a)}\ge\exp(-o(b)).
 \tag{4}
$$

In particular infinitely many events of (2) would force $L$ transcendental. So would even one pair at each of infinitely many scales $b$ sharing $\epsilon b$ future rows or $\epsilon b$ past rows. A common future gives a divisor of $x_b-x_a$ equal to the width of the shared segment. A common past gives a divisor equal to its multiplier. Both follow by subtracting the affine maps and cancelling coprime factors. Likewise (3) excludes base-$p$ repetitions filling a positive fraction of $b$ low digits with preperiod and period both $o(b)$. For a preperiod of length $j$, write $x_b=c+p^j y$ and apply the earlier geometric sum to $y$, using $u=p^\ell-1$ and $v=uc-p^j a$.

**Proof of (3).** Take coordinates $u x_b-v,u\lambda_b$ with the coordinate forms at finite places. At infinity replace the first form by the first minus $L$ times the second. The product equals the left side of (3) times $u/P(u)$, which costs $\exp(o(b))$. The first coordinate is eventually positive. Clear powers of two to obtain integer inputs of norm $\exp(O(b))$. An infinite exceptional subsequence gives a rational relation $u x_b-v=C u\lambda_b$ for fixed nonzero rational $C$. This is impossible since $\nu_2(Cu\lambda_b)\le\nu_2(C)+o(b)-b$.

**Proof of (4).** Take coordinates $x_b-x_a,\lambda_b,\lambda_a$. Again use coordinates at finite places. At infinity replace the first form by the first minus $L$ times the difference of the last two. Their product over the places equals the left side of (4). If $b-a\to\infty$, no rational relation is possible. One containing $\lambda_b$ with nonzero coefficient has a unique lowest binary valuation, since $W_b/W_a\ge2^{b-a}$. Without that term a relation would contradict $(x_b-x_a)/\lambda_a\to\infty$. This includes bounded $a$. If instead $b-a$ stays bounded on a subsequence, fix the ratio $c=\lambda_b/\lambda_a>1$ there. Use just $x_b-x_a,\lambda_a$ and the coefficient $L(c-1)$ at infinity. The product is unchanged, but a rational relation would equate a nonzero integer to a fixed rational multiple of $\lambda_a$, impossible since $a\to\infty$. These cases exhaust any putative violating sequence after extraction.

### Sparse weighted sums

Still assuming $L$ algebraic, take a **fixed** number of sites $0\le i_j\le N$ and arbitrary integer coefficients $|c_j|\le\exp(o(N))$. If $D=\sum_j c_jx_{i_j}\ne0$, then
$$
 \log P(D)=o(N). \tag{5}
$$
Thus for fixed $p$ and $\epsilon>0$, two such scores congruent modulo $p^{\lceil\epsilon N\rceil}$ must eventually be equal as integers. [N4337](https://research-crafter.com/p/collatz/map?step=N4337) also uses scores that can involve every site. The fixed number of sites is essential to this proof.

Suppose instead $P(D)\ge\exp(cN)$ along a sequence, for some $c>0$. Pass to limits of all $i_j/N$. Group equal limits and write each group's slope sum as $U_g\lambda_{b_g}$, where $b_g$ is its earliest date. The rational $U_g=\sum_{j\in g} c_j\lambda_{i_j}/\lambda_{b_g}$ has numerator and denominator of size $\exp(o(N))$ because all spans within groups are $o(N)$. Keep only groups with positive limiting date and nonzero $U_g$, fixing this list on a subsequence. Then
$$
 D=L\sum_g U_g\lambda_{b_g}+O(\exp(o(N))).
$$
At least one group remains since $|D|\ge P(D)$. Use $D$ and the retained group slopes as coordinates. At infinity replace $D$ by the displayed error, using coordinate forms elsewhere. The product is at most $\exp(o(N))/P(D)$ since every group slope has product over all listed places at most the absolute numerator of $U_g$. Clear the small denominators and powers of two as before. In any fixed rational dependence involving a group, the latest such group has uniquely lowest binary valuation for large $N$. Indeed $\nu_2(U_g)=o(N)$, the retained dates are linearly separated and $D$ is integral. This again contradicts the Subspace Theorem.

### Repeated digits anywhere, even across different states

Fix an integer base $g\ge2$. Still assuming $L$ algebraic, write down the ordinary base-$g$ digits of all $x_0,\ldots,x_N$, with no leading zero padding. The longest equal block at **two distinct positions** in this entire list has length $o(N)$. A position specifies its state and its digit offset, and the blocks must stay within their respective states. Overlap is allowed. Thus one linear-size match at infinitely many scales, even far above the units digit, would force $L$ transcendental.

Suppose instead blocks of length $m\ge\epsilon N$ agree at offsets $s\le t$ from the units digit of $x_i,x_j$ respectively. Put
$$
 d=g^{t-s},\qquad A=d x_i,\quad B=x_j,\quad U=d\lambda_i,\quad V=\lambda_j .
$$
Then $A,B\ge g^{t+m-1}$. Subtracting their low $t$ digits gives
$$
 B-A-v\equiv0\pmod{g^{t+m}},\qquad
 v=(B\bmod g^t)-(A\bmod g^t),\qquad |v|<g^t .
$$
Enlarge $S$ by the primes dividing $g$. All coordinates have sizes and denominators $\exp(O(N))$, and $U,V$ are positive rationals supported on $S$.

First suppose $U/V$ takes pairwise distinct values after extraction. We use an elementary consequence of the same Subspace Theorem. At either infinity or two, for fixed nonzero coefficients $a,b$ (algebraic at infinity, rational at two),
$$
 |aU+bV|_p\ge\exp(-o(N))\max(|U|_p,|V|_p).
$$
Indeed the product over the places of both coordinates is one. Replace a locally largest coordinate by the form, fixing the choice on a subsequence. Exponential saving would force a constant rational ratio after clearing denominators, a contradiction.

Now $A,B,U,V$ can satisfy no fixed nontrivial rational relation infinitely often.

* The coefficient of $V$ must vanish since $|V|_2=W_j$ grows exponentially ($j$ is at least linear in $N$), $A,B$ are integers, and any cancellation with $U$ at two is bounded as above.
* In $aA+bB+cU=0$ the main real terms are $(aL+c)U+bLV$, with error $O(d)$. Both $U/d$ and $V/d$ grow exponentially since $x_i\ge g^{s+m-1}$ and $x_j/d\ge g^{s+m-1}$. Noncancellation at infinity forces $b=aL+c=0$. Then $ad\delta_i=0$, and $\delta_i>0$ since an infinite tail of B would require the positive integer $x_i$ to be divisible by every power of eight.

Include $v$ as one more coordinate unless it is a fixed rational combination of the four on a subsequence. In that case use the combination in the forms instead, omitting the coordinate. Thus the input has no fixed rational dependence on an infinite subsequence. At infinity replace $A,B$ by $A-LU,B-LV$. At each prime dividing $g$ replace $B$ by $B-A-v$, leaving other forms as coordinates. These systems are independent. In the omitted-coordinate case the preceding argument for a relation also works with right side $v$ since $v$ is integral and $|v|=o(\min(U,V))$ exponentially. Hence the combination for $v$ has zero coefficient on $B$.

The product at infinity is at most $dUVg^t$. The finite product is at most $(UV)^{-1}d^{-1}g^{-t-m}$, using $d\mid A$. Their product is at most $g^{-m}$. Clearing powers of two preserves the product. This contradicts the Subspace Theorem.

Finally if $U/V=c$ is fixed, the date gap and $d$ are bounded. For $j\ge i$ the binary valuation of $c$ bounds $j-i$, and for $i>j$ use $c\ge d(9/8)^{i-j}$. Also $c\ne1$ since the positions are distinct. Use just $B-A,V$ and, if nonzero, $v$. At infinity replace $B-A$ by $B-A-L(1-c)V=O(1)$, at primes dividing $g$ by $B-A-v$. The product is $O(g^{-m})$. Independence follows from the binary denominator of $V$ and $|v|=o(|B-A|)$ since $B-A\sim L(1-c)V$. This completes the proof.

[check_algebraic.py](check_algebraic.py) checks the finite identities and contrasting examples. The asymptotic arguments here are ineffective. They give no reason every survivor must exhibit any one of the prohibited repetitions.
