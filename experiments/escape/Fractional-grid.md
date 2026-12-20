# Fractional grids and a partial cubic row raise the even-input coefficient above .04446

**Written argument for independent review.** [N2997](https://research-crafter.com/p/collatz/map?step=N2997) raised the fixed-start coefficient from $.02208\ldots$ to $.04400877\ldots$ by rounding translated pieces separately. Here the polynomial argument of [N2800](https://research-crafter.com/p/collatz/map?step=N2800) works on a fractional grid. The loss from multiplying up to four rounded powers is at most three positions. This removes the square-root restriction on the grid size. Using only the last part of the cubic row allows 53 bins while keeping the size bound small. The window test retains the cut with a rational suffix from [W643](https://research-crafter.com/p/collatz/docs/W643) and [N2776](https://research-crafter.com/p/collatz/map?step=N2776).

Use $T(x)=x/2$ on evens and $(3x+1)/2$ on odds. All logarithms are binary. Write $E_N(x)$ for the number of even inputs at dates $0,\ldots,N-1$. Put $U=\log N$, $b=\log(x+1)$ and $v=\log b$. Uniformly over positive integer starts as $N/b\to\infty$,

$$
 E_N(x)\ge c(U^2-v^2)-O\big(U+(U-v+1)\log U\big),
 \qquad c=\frac{1}{2\log53\,\log(3.8989)}=0.0444670040496\ldots .\tag{1}
$$

The same lower bound holds for the number of intervals in any cover of all even dates by intervals of integer dates of total cardinality at most $U^3$. The argument allows repeated states.

## 1. A tradeoff at any cut

Let $s$ be a sufficiently large positive integer, $L=\lfloor2.8989s\rfloor$, and suppose

$$
 .58495s\le\log y\le.58501s,\qquad y=w+1
$$

for a positive integer $w$. At an integer cut $0\le p\le L$, cover the even dates in $[0,p)$ by $k$ intervals of total cardinality $M$. Take integers $a,d$ with $d>0$ odd and $dT^p w\equiv a\bmod 2^{L-p}$. Put $H=\max(1,|a|,d)$. Then

$$
 \boxed{\quad 1+M+\log H > \frac{s}{10^{15}\,53^{k+1}}.\quad}\tag{2}
$$

For $p=L$ take $a=0,d=1$. When the total cover length is bounded by a fixed power of $\log s$, (2) forces at least $\log_{53}s-O(\log\log s)$ separate intervals. At smaller $p$ the height of a rational suffix is charged explicitly.

Suppose (2) fails. Clip the intervals to $[0,p)$ and discard any empty ones. Use their left endpoints and $p$ as at most $k+1$ coordinates $t$. Among the vectors with entries $\{10^6jt/s\}$, $0\le j\le53^{k+1}$, two lie in the same box after dividing each coordinate into 53 equal parts. Their positive index difference times $10^6$ gives

$$
10^6\mid K,\quad 10^6\le K\le10^6\,53^{k+1},\quad
|Kt/s-l_t|<1/53,\quad l_t\in\mathbb Z_{\ge0}.
$$

Set $h=s/K$ **without rounding**, so $h\ge10^9(1+M+\log H)$. Give each even date before $p$ the index of a covering left endpoint. For each such date and for $p$ we have

$$
t=\lfloor l_t h\rfloor+e_t,\qquad
 |e_t|\le h/53+M+1,\qquad |e_t|\le E=\lfloor(1/53+10^{-6})h\rfloor.
$$

List the $m\le M$ even dates before the cut as $t_i$ starting at index zero. The shifted state $u=x+1$ changes to $3u/2$ on odds and $(u+1)/2$ on evens. Dividing out the slopes gives

$$
y+\sum_{i<m}3^i(2/3)^{t_i}-
 3^m(2/3)^p(a+d)/d
=2^p3^{m-p}(T^p w-a/d)\equiv0\pmod{2^L}.
$$

Congruences are in rationals with odd denominator. Put $z_j=(2/3)^{\lfloor jh\rfloor}$, $C=d6^E$, $Y=Cy$. Replace $(2/3)^t$ in the two terms after $y$ by $(2/3)^{e_t}z_{l_t}$ and multiply by $C$. Collecting equal indices gives $A=\sum_j A_j z_j$ with integral coefficients. Then

$$
 Y+A\equiv0\pmod{2^L},\qquad
 \max(C,\sum_j|A_j|)\le(m+2)H3^m9^E\le 2^{\delta h},\qquad \delta=.05982.
$$

Indeed $6^E(2/3)^e$ is integral and at most $9^E$ for $|e|\le E$. The log bound follows from $\log(m+2)\le m+1$ and $3.17(1/53+10^{-6})+4\cdot10^{-9}<\delta$.

## 2. Exact products on a fractional grid

Let $D=.9999K$, $R=2.8989K$ and $u=.58494$. Choose three rows. For $j=1,2$ take $P_j=\sum_{i=0}^D p_{ji}z_i$. For $j=3$ take only indices $F=.7539K$ through $D$ inclusive. In row $j$ use digits from zero through $\lfloor2^{(u-(j-1)\delta)h}\rfloor$. In $8(-AP_1+A^2P_2-A^3P_3)$ group a product by the **sum** of its indices. For $q=2,3,4$ the rule is

$$
8\prod_{\nu=1}^q z_{i_\nu}
 =8(3/2)^e z_{\sum i_\nu},\quad
 e=\left\lfloor h\sum i_\nu\right\rfloor-\sum\lfloor h i_\nu\rfloor
 \in\{0,\ldots,q-1\}.
$$

Thus the multipliers are just $8,12,18,27$. The coefficient at index $r$ is prescribed by this grouping, regardless of any other rational representations. Denote it by $G_r$. It is integral and $|G_r|\le81\cdot2^{(u+\delta)h}$ since for fixed indices from $A$ there is at most one row digit in that sum.

Record $G_r$ only at $D<r<R$. The log of the number of records is at most $(R-D-1)((u+\delta)h+8)$. The log of the number of choices is at least $[(D+1)(2u-\delta)+(D-F+1)(u-2\delta)]h$. The surplus is positive because

$$
 .9999(2u-\delta)+.246(u-2\delta)-(2.8989-.9999)(u+\delta)=.000013554,\qquad
 .000013554h>8(2.8989-.9999).
$$

Subtract two choices with the same record and keep the notation for their differences. At least one upper digit is nonzero. The bounds on absolute digits and $|G_r|$ still hold by applying the same product estimate directly to the differences.

Fill in $P_0=-\sum_{r=0}^D G_r z_r$. Then

$$
 J=3^{\lfloor Dh\rfloor}\big(P_0+8P_1Y+8P_2Y^2+8P_3Y^3\big)
$$

is an integer. Substitute $-A$ for $Y$ modulo $2^L$. Only indices $r\ge R$ survive, so $2^L\mid J$ since $\lfloor Rh\rfloor=L$. This last substitution is an equality modulo $2^L$ of rational numbers with odd denominators. No formal substitution of a rounded variable into a polynomial is assumed.

## 3. Nonvanishing and size

The bare upper monomials $z_iY^j$ in the same row are separated in log by at least $.58496(h-1)$. Across rows their log separation is at least

$$
\log Y-\lfloor Dh\rfloor\log(3/2)
 \ge (.58495-.9999\cdot.585)s\ge8.5h.
$$

Every upper monomial is itself at least $Yz_D\ge2^{8.5h}$. In decreasing order, the sum of all smaller upper terms, relative to the largest bare monomial present and omitting the common factor 8, is at most

$$
 \frac{2^{uh}}{2^{.58496(h-1)}-1}<1/2.
$$

The digit multiplying the chosen monomial has absolute value at least one. Since $\sum_i z_i<2$, $|P_0|\le162\cdot2^{(u+\delta)h}$. This rules out cancellation of the upper rows. These geometric sums avoid any need for $\log K=o(h)$.

For $j=1,2$ we have $|P_j|\le2\cdot2^{(u-(j-1)\delta)h}$. The partial cubic starts late, so

$$
 |P_3|\le2\cdot2^{(u-2\delta)h}\,2^{-.58496(.7539s-1)}.
$$

Indeed the successive terms $z_i$ decrease at least geometrically and $\lfloor Fh\rfloor\ge.7539s-1$. Using $Y\le2^{.58501s+\delta h}$, the cubic gives the largest of the three upper estimates. Consequently

$$
 \log|J|\le(1.585\cdot.9999+3\cdot.58501-.58496\cdot.7539)s
 +(u+\delta)h+10<2.8989s-1\le L.
$$

Here the coefficient of $s$ is $2.898870156$, and $h\le s/10^6$.
This contradicts the divisibility of the nonzero integer and proves (2).

## 4. Disjoint windows

If the total cover length is at most $U^3$, then $E_N(x)\le U^3$. At date $s$, the log of the shifted state lies between

$$
 b+s\log(3/2)-E_N(x)\log3
 \quad\text{and}\quad b+s\log(3/2).
$$

Start at $s_0=\lceil10^6(b+U^8)\rceil=o(N)$ and use successive windows $s_{j+1}=s_j+\lfloor2.8989s_j\rfloor$ while $s_{j+1}\le N$. Each entry satisfies the hypothesis of §1 for large $N$ since $.58496<\log(3/2)<.58497$. Apply (2) at the full cut. The number of cover pieces in that window is at least $(\log s_j-3\log U-O(1))/\log53$.

Rounding changes $\log s_j$ from $\log s_0+j\log(3.8989)$ by $O(1/s_0)$ uniformly, by geometric summation. The number of windows is $O(U-v+1)$ and the sum of their starting logs is

$$
 \frac{U^2-v^2}{2\log(3.8989)}+O(U).
$$

Indeed the last unused start is within a bounded log distance of $U$. Also $\log s_0=v+O(1)$ for $b\ge U^8$, and otherwise both $\log s_0$ and $v$ are $O(\log U)$. Merge overlapping intervals before clipping them. Each boundary adds at most one piece. This gives the cover estimate. Apply it to singletons for (1) if $E_N(x)\le U^3$, and otherwise (1) holds immediately.

This constrains the fastest possible growth. It still permits a vanishing fraction of even inputs and therefore does not exclude escape.
