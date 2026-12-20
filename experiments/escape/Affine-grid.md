# Allowing larger rounding errors later in a window raises the even-input coefficient above .045908

**Written argument for independent review.** This extends the [fractional-grid argument](Fractional-grid.md) and its antecedents [N2800](https://research-crafter.com/p/collatz/map?step=N2800) and [N2997](https://research-crafter.com/p/collatz/map?step=N2997). We let the approximation tolerance grow linearly with the date. An input digit supplies only the part of the denominator that cannot be cleared at its output index. Sliding the windows then charges each even date an integral of the local cost.

Write $T(x)=x/2$ on even inputs and $T(x)=(3x+1)/2$ on odd inputs. Let $E_N(x)$ count even inputs at dates $0,\ldots,N-1$. Logs are binary except for $\ln$. Set $U=\log N$, $b=\log(x+1)$, $v=\log b$ and

$$
 R=3.128,\quad a=.00848,\qquad
 W(t)=\log \frac1{a(1+2t)},\quad
 I=\int_0^R\frac{W(t)}{1+t}\,dt.
$$

Uniformly for positive integer starts as $N/b\to\infty$,

$$
 \boxed{E_N(x)\ge c(U^2-v^2)-O\big(U+(U-v+1)\log U\big),
 \qquad c=\frac{\ln 2}{2I}>.045908.} \tag{1}
$$

The same lower bound applies to the number of intervals of integer dates in a cover of the even dates of total cardinality at most $U^3$. Repeated states are allowed.

## 1. A weighted window estimate

Put $f_- =.584962$, $f_+=.584963$, so $f_-<\log(3/2)< f_+$. Let $s$ be a large positive integer and $L=\lfloor Rs\rfloor$. Assume

$$
 f_-s\le\log y\le f_+s,\qquad y=w+1
$$

for a positive integer $w$. At an integer cut $0\le p\le L$, cover the even dates in $[0,p)$ by intervals of total cardinality $M$. Clip to $[0,p)$, discard empty pieces, and let $\mathcal T$ list their left endpoints together with $p$. Suppose $dT^p w\equiv A_*\pmod{2^{L-p}}$ for integers $d>0$ odd and $A_*$. Put $H=\max(1,d,|A_*|)$. Then

$$
 \boxed{\sum_{t\in\mathcal T}W(t/s)>
 \log\frac{s}{10^{17}(1+M+\log H)}.} \tag{2}
$$

For a full window one can take $p=L$, $A_*=0$, $d=1$.

Assume (2) fails. Set $K_0=10^8$, $\lambda_t=a(1+2t/s)$, $B=\prod_{t\in\mathcal T}\lambda_t^{-1}$. In the unit torus place boxes of side lengths $\lambda_t$, translated by the vectors with coordinates $K_0jt/s$ for $0\le j\le\lfloor B\rfloor$. Their total volume exceeds one, so two overlap. Taking $K$ to be $K_0$ times the positive index difference gives

$$
 K_0\mid K,\quad K_0\le K\le K_0B,\quad
 |Kt/s-l_t|<\lambda_t,\qquad
 h=s/K\ge10^9(1+M+\log H)
$$

for nonnegative integers $l_t$. Assign every covered even date the index $l_t$ of a covering left endpoint. For these dates and the cut, writing $t'$ for a date and $l$ for its assigned index,

$$
 t'=\lfloor lh\rfloor+e,\quad
 |e|\le\lambda_t h+M+1
 \le h\,\varepsilon(1+2l/K),\qquad \varepsilon=.008481. \tag{3}
$$

Indeed $|t/s-l/K|<.062/K$ and $(M+1)/h\le10^{-9}$. Also $l\le RK+1$.

List the $m\le M$ even dates before $p$ as $t_0,\ldots,t_{m-1}$ in order. The shifted state changes to $3y/2$ on odds and $(y+1)/2$ on evens. Dividing out the slopes and multiplying by $d$ gives

$$
 Y+A=d y+\sum_{i<m} d3^i(2/3)^{t_i}
 -(A_*+d)3^m(2/3)^p
 =2^p3^{m-p}(dT^p w-A_*)\equiv0\pmod{2^L},
$$

where $Y=dy$ and $A$ is the rest of the left side. Congruences here use rationals with odd denominator. Put $z_l=(2/3)^{\lfloor lh\rfloor}$. Write each summand of $A$ as $b_\nu(2/3)^{e_\nu}z_{l_\nu}$ using (3). The integral prefactors satisfy

$$
 \sum_\nu |b_\nu|\le(m+2)H3^m\le 2^{4\cdot10^{-9}h}.
$$

## 2. Clearing denominators according to the output index

Use $D=.99999$, $F=.3623$ and $u=.58496$. All of $DK,FK,RK$ are integers. For $j=1,2$ take the row $0\le i\le DK$, and for $j=3$ take $FK\le i\le DK$. Define

$$
 c_j(t)=\varepsilon(j-2t)_+,\quad g(t)=2\varepsilon t,\quad
 C_{ji}=\lceil hc_j(i/K)\rceil,\quad q_r=\lceil hg(r/K)\rceil .
$$

Form $P_j=\sum_i 6^{C_{ji}}p_{ji}z_i$, with digits $p_{ji}$ independently ranging from zero to $\lfloor2^{(u-3.17c_j(i/K))h}\rfloor$. The digit exponents are positive. Expand $8\sum_{j=1}^3P_j(-A)^j$ and group by $r=i+l_1+\cdots+l_j$, giving $\sum_rG_r z_r$. The factor from grouping $8z_i z_{l_1}\cdots z_{l_j}$ is one of $8,12,18,27$, since the floor of the sum exceeds the sum of floors by at most $j$.

The critical inequality holds separately for every product,

$$
 \sum_{\nu=1}^j |e_\nu|
 \le h\varepsilon\big(j+2(r-i)/K\big)\le C_{ji}+q_r .
$$

Thus $6^{q_r}G_r$ is integral. In fact the factor $6^{C_{ji}+q_r}(2/3)^{\sum e_\nu}$ is integral and at most $9^{C_{ji}+q_r}$. Since $\log 9<3.17$, the cost of $C_{ji}$ cancels against the reduction in the digit exponent. For fixed $r$ and an ordered list of summands of $A$, the digit index $i$ is determined. Consequently

$$
 |6^{q_r}G_r|\le 3\cdot27\cdot9^2\,
 2^{(u+3.17g(r/K)+12\cdot10^{-9})h}.
$$

The same estimate holds for differences of digit vectors by applying it directly to signed differences. In particular each scaled coefficient has at most $2^{(u+3.17g(r/K)+10^{-6})h}$ possible values.

Record the scaled coefficients only for $DK<r<RK$. After division by $Kh$, the log of the number of digit vectors minus the log of the maximum number of records is at least

$$
\begin{aligned}
 &u(4D-F-R)-10^{-6}(R-D)\\
 &\qquad -3.17\varepsilon\big(\tfrac14+2D-D^2
               +3(D-F)-D^2+F^2+R^2-D^2\big)
 >.00027 .
\end{aligned}
$$

Indeed each digit exponent is nondecreasing in its index, so the sum including endpoints bounds the integral from above. Each record exponent is increasing, so the sum excluding endpoints lies below its integral. The bracket integrates $c_1,c_2,c_3$ over their row intervals and $g$ over $[D,R]$, divided by $\varepsilon$.

Subtract two distinct choices with the same record and keep the notation for their differences. Then some upper digit is nonzero and all $G_r$ with $DK<r<RK$ vanish.

## 3. A nonzero integer of insufficient size

Set $P_0=-\sum_{r\le DK}G_r z_r$ and $Q=q_{DK+3(RK+1)}<.18h$. Then

$$
 J=6^Q3^{\lfloor Ds\rfloor}\left(P_0+8\sum_{j=1}^3 P_jY^j\right)
$$

is an integer. Replacing $Y$ by $-A$ modulo $2^L$ leaves only the terms at $r\ge RK$. Their denominators from the coefficients divide $6^Q$ and $\lfloor rh\rfloor\ge L$. Thus $2^L\mid J$.

Each upper coefficient $6^{C_{ji}}p_{ji}$ has absolute value at most $6\cdot2^{uh}$, since $\log6<3.17$. Within a row the bare monomials $z_iY^j$ are separated in log by at least $f_-(h-1)$. Across rows the gap is at least

$$
 \log Y-\lfloor Ds\rfloor\log(3/2)\ge(f_- -Df_+)s>400h.
$$

Every upper monomial is itself at least $2^{400h}$. Relative to the largest bare upper monomial with a nonzero coefficient, the sum of smaller upper terms in absolute value is at most $6\cdot2^{uh}/(2^{f_-(h-1)}-1)<1/2$. Also $|P_0|<2^h$ by the scaled coefficient estimate and $\sum_i z_i<2$. This proves $J\ne0$.

The cubic row begins at $FK$. Thus $|P_3|\le12\cdot2^{uh}2^{-f_-(Fs-1)}$, while $|P_1|,|P_2|\le12\cdot2^{uh}$. Since $\log Y\le f_+s+10^{-9}h$ and $3f_+-f_- F>2f_+$, the size estimate gives

$$
 \log|J|\le\big((1+f_+)D+3f_+-f_- F\big)s+3h
 <Rs-1\le L .
$$

The gap between $R$ and the displayed coefficient is $.00009558223$ and $h\le s/10^8$. The contradiction proves (2).

## 4. Sliding windows

Suppose the even dates up to $N-1$ are covered with total cardinality at most $U^3$. Merge overlapping intervals, leaving $k$ intervals with left endpoints $z$. For every integer

$$
 S=\lceil10^8(b+U^8)\rceil\le s\le T_*=\lfloor N/(1+R)\rfloor,
$$

use the full window starting at date $s$. The shifted starting height has log between $b+s\log(3/2)-U^3\log 3$ and $b+s\log(3/2)$. It satisfies the assumed bounds for large $N$ since $f_-+2\cdot10^{-8}<\log(3/2)<f_+-2\cdot10^{-8}$.

The cut contributes at most $W(0)<7$. At most one merged interval crosses the left boundary, so clipping costs at most another 7. Thus (2) implies

$$
 \sum_{s\le z\le (1+R)s} W(z/s-1)
 \ge\log s-3\log U-O(1).
$$

Weight this by $1/s$ and sum over $S\le s\le T_*$. Each endpoint $z$ that occurs contributes at most

$$
 \sum_{z/(1+R)\le s\le z}\frac{W(z/s-1)}s
 =\int_{1/(1+R)}^1 W(1/v-1)\,\frac{dv}{v}+O(1/z)
 =I+O(1/S).
$$

This is a Riemann sum with mesh $1/z$ for a fixed continuously differentiable function on a compact interval. The total error is $O(U^3/S)$. The lower bound sums to

$$
 \frac{\ln2}{2}(U^2-v^2)-O\big(U+(U-v+1)\log U\big).
$$

Here $\log T_*=U+O(1)$ and $\log S=v+O(1)$ when $b\ge U^8$. Otherwise $\log S$ and $v$ are $O(\log U)$. This proves the asserted estimate for $k$. For (1), take singleton intervals if $E_N(x)\le U^3$. If there are more even inputs the bound is immediate.

The integrand defining $I$ is convex, as a product of two positive decreasing convex functions. The trapezoid sum on 128 equal subintervals gives $I<7.54918$. The companion `check_affine.py` bounds the logarithms by rational series with geometric remainders and checks the tighter $c>.045908$ as well as the counting and size margins. Its finite product tests check the rounding and denominators separately.

By the [escape-mass transfer](Escape-mass.md), $\log_2(3)c>.07276$ allows the cutoff $(3/2)^n2^{-.0727(\log n)^2}$. The mass above it through $3^n$ is smaller than every fixed inverse power of $n$ eventually. The mass below it is still uncontrolled, and (1) allows a vanishing fraction of even inputs.
