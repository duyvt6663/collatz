# Subtracting two counts to isolate the effect of finite delays

**Conditional proof for independent review.** Use [StrictCount](StrictCount.md) under its restricted inverse estimates. The identification with first cancellation in [N5673](https://research-crafter.com/p/collatz/map?step=N5673) additionally uses the signs in [MeetingLaw](MeetingLaw.md). This gives finite-scale comparisons between the odd row at 4 in [W2777](https://research-crafter.com/p/collatz/docs/W2777) and the adjacent dates of [N5672](https://research-crafter.com/p/collatz/map?step=N5672). The two shortfalls have a common unknown term from permanent failures. A bound on their **difference alone** cannot be interpreted as a bound on that term.

## 1. Compare the observations at the peak

Use even $n$, $\alpha=\log_2 3,\ \mu=1-\alpha/2,\ a_*=\alpha/(2\mu)$, and $\Delta=\mu\ln2$. Use exactly the quadratic spline $\psi$ and weights $\lambda_n$ of MeetingLaw §1. Write $H_j=(P^{n+j}\lambda_n)(4)$, the true total at 4. Put
$$
 B(N,A)=\sum_{k\in\mathbb Z}\psi(A-k)\,2^{-N}\binom Nk
$$
with zero for impossible binomial entries or negative $N$. Choose any integer $m=a_*\sqrt n+O(1)$ with fixed rounding allowance. For example take the largest $m$ with $4^m\le3^{m+\lfloor\sqrt n\rfloor}$. Calibrate by the **finite** quantity
$$
 b_j=B(n+j,n/2+j/\alpha),\qquad
 c_*=b_{m-1}-b_m,\qquad J_n=(H_{m-1}-H_m)/c_* .
$$
Here $c_*\sim \sqrt{2/\pi}\exp(-1/2)/(a_* n)>0$. This normalization removes a term of relative order $n^{-1/2}$. The chosen observation time makes the leading term stationary under bounded time shifts. Both features are used below. By MeetingLaw (4), eventually $H_{m-1}-H_m$ is exactly the new cancellation at 2 in original weight units.

Take $C_n$ of StrictCount, keeping the same index $n$ in the **odd** row with $n$ odd departures in $2n$ steps. Write $D_n=\Delta-C_n$ and $A_n=\Delta-J_n$. On the stated inputs
$$
 \boxed{\quad
  D_n-O(1/n)\ \le\ A_n\ \le\ 4.579\,D_n+O(1/n),\qquad
  J_n\le C_{\lfloor rn\rfloor}+O_r(1/n)\quad(r>1/4\text{ fixed}).\quad} \tag{1}
$$
The last assertion uses the odd row also at odd indices. The constants may depend on the rounding allowance. The error here is additive. In particular these are not inequalities at every small index.

Define $\mathcal S=\mathcal A\setminus\mathcal F$ using the strict unit labels of StrictCount, and recall their positive coefficients $z_y$. On a successful label let $s=\tau(y)$, $i=K_s(y)$, $d_y=2i-s$ and $x_y=d_y/\sqrt n$. Define
$$
 K(x)=e^{-x^2/4}-(1-x)e^{x-x^2/2},\qquad
 M_n=\sum_{y\in\mathcal S}\frac{z_y}y K(x_y).
$$
The more informative comparison is
$$
 \boxed{ C_n-J_n=M_n+O(1/n+\sqrt{M_n/n}),\qquad
 K(x)\asymp e^{-x^2/4}\min(x^2,1)\quad(x\ge0).}                       \tag{2}
$$
Thus the error is small relative to $M_n$ whenever $n M_n\to\infty$. **No failed label occurs in $M_n$**, even if failures exist.

Some consequences for $0\le p<1$ are
$$
\begin{aligned}
 &\sum_{k\ge1}|C_{2^k}-J_{2^k}| <\infty,\\
 &\sum_{k\ge1}2^{kp}|C_{2^k}-J_{2^k}|<\infty
   \quad\Longleftrightarrow\quad
   \sum_{y\in\mathcal S,\ s>0}\frac{s^{2p}}y<\infty .
\end{aligned}                                                        \tag{3}
$$
Ignore finitely many initial indices with a nonpositive normalizer. In addition $n(C_n-J_n)$ is bounded above on some unbounded subsequence iff the right side of (3) is finite for $p=1$. These tests concern finite delays even if success has density less than one. Compare [N2612](https://research-crafter.com/p/collatz/map?step=N2612) and [W2742 (8)](https://research-crafter.com/p/collatz/docs/W2742) on differences of central cells.

For rational counts the floor rule in MeetingLaw §2 can be used with $Q=n^4$ instead of $n^2$. Also round the spline arguments defining $b_j$ down to multiples of $1/Q$. This can be done by integer power comparisons since $j/\alpha=\log_3(2^j)$. The numerator and normalizer change by $O(n^{-4})$, so $J_n$ changes by $O(n^{-3})$ by the bounds proved below. This is within all displayed errors.

## 2. Retain the logarithmic correction on the inverse words

Use the notation $v_b,t_b,C_b$ for an inverse word of length $b$ at $y$ from StrictCount §§3–4. To avoid conflict with the central count, write $c(v)=C_b$ for the affine correction of this word. Attach the real coordinate
$$
        \xi=\log_3(y-c(v))+i-s/\alpha .
$$
This stays in a **fixed bounded interval**, uniformly over successful labels, all lengths and totals. Indeed
$$
 3^\xi=v_b\, 3^{b+i}2^{-t_b-s}
$$
is the linear part of the trajectory ending at 4. The full corrected result is 4 and the correction product is bounded by the distinct-path argument in StrictCount §4. The same argument applies to the empty word. Furthermore the variation of $\xi$ over extensions of a passing prefix of length $a$ is $O(2^{-(\beta-\alpha)a})$ by the tail bound there. Here $\beta=10000/6309$ as in StrictCount.

At each total let $\mathcal V_b(t)$ be $V_b^y(t)$ with its masses kept at their coordinates $\xi$. Form $\mathcal E_l$ by the same differences as for $E_l$ in StrictCount, convolving only in the integer time. Write $\|\cdot\|_{\rm BL}$ for the supremum against functions of $\xi$ of absolute value and Lipschitz constant at most 1 on the fixed interval. We have
$$
  \sum_{l,t}(1+l+t)^A\|\mathcal E_l(t)\|_{\rm BL}\ll_A1,\qquad
  \sum_{l,t}\int 1\,d\mathcal E_l(t)=z_y .                           \tag{4}
$$
To check the extra norm, in the marked-prefix proof of StrictCount (6) freeze the coordinate as well as the reciprocal factor at the common first half. The costs just given are exponential in length even with a different test at every total. On a frozen prefix the value of the test is a bounded coefficient at each total. Thus the sum of absolute errors against these tests is bounded by the same joint estimate for the prefix and the total. For $t>10l$ the previous positive tail bound still works. This uses bounded Lipschitz tests. No assertion of convergence in total variation of measures on this real coordinate is needed.

For large $n$ let $j=m-1$ or $m$. The exact contribution of $y$ to $H_j$ is
$$
 \frac1y\sum_{l,t}\int
 B\big(n+j-s-t,\ n/2+j/\alpha-i-l+\xi\big)\,d\mathcal E_l(t)(\xi).   \tag{5}
$$
Indeed write an incoming start as $2^a v_b$, where $a\ge0$ counts the initial halvings. Its date at 4 is $a+t_b+s=n+j$. The spline argument is $n/2+j/\alpha-i-b+\xi$. Use the marked analogue of $V_b=\sum_{l\le b}E_l*G_{b-l}$. At $k=b-l$ and $Q=n+j-s-t$, summing over the unmarked gaps and initial halvings gives
$$
                  \sum_{a\ge0}2^{-a}G_k(Q-a)=2^{-Q}\binom Qk
$$
for $Q\ge0$, and zero otherwise. This explains both arguments of $B$. For $y=4$ the empty inverse word with initial halvings accounts for starts $4\cdot2^a$. For an odd label it accounts for $y\cdot2^a$. The assignment is unique in both cases. Since we count only arrivals at 4, failure labels give no term here.

## 3. The binomial comparison

Let $\epsilon=n^{-1/2}$ and $\phi(w)=e^{-w^2/2}$. For the two arguments $Q,A$ of (5) put
$$
 q=\epsilon(Q-n)=\epsilon(j-s-t),\qquad
 w=2\epsilon(A-Q/2)=j\epsilon/a_*-x_y+\epsilon(2\xi-2l+t).
$$
Work first with $l+t\le n^{1/100}$ and $d_y\le\sqrt n\ln n$. Write $\operatorname{poly}(u)$ for a bound by $C(1+u)^C$, with constants independent of the label. Since $d_y\ge(2\theta-1)s$, both $q$ and $w$ are $O(1+\ln n)$.

In this range Stirling's formula gives
$$
\begin{aligned}
 \frac{B(Q,A)}{\sqrt{2/(\pi n)}}={}&
 \phi(w)+\epsilon q\phi''(w)/2\\
 &+\epsilon^2\left\{\frac{q^2}8\phi^{(4)}(w)
 +\left(-\frac14+\frac{w^2}2-\frac{w^4}{12}\right)\phi(w)
 +\frac12\phi''(w)\right\}\\
 &+O\big(\epsilon^3\operatorname{poly}(|q|+|w|)\phi(w)\big).
\end{aligned}                                                        \tag{6}
$$
The error bound holds also for its first derivative in $\xi$. Here are details because loss of one order in a discrete difference would change the comparison.

* At an integer $k$ in the support of the spline use $w_k=2\epsilon(k-Q/2)$ and $v=Q/n$. The leading term for the binomial cell is $v^{-1/2}\phi(w_k/\sqrt v)$. The multiplicative correction is $1+Q^{-1}(-1/4+z^2/2-z^4/12)+O(Q^{-2}\operatorname{poly}(|z|))$, $z=w_k/\sqrt v$. These terms follow respectively from the factorial correction, the square-root prefactor and the quartic term of the binary entropy at $1/2$. Expand at $v=1$, using $\partial_v=\tfrac12\partial_{w_k}^2$ on the leading term. Errors of this expansion at fixed $k$ are independent of $\xi$.
* The three spline moments $\sum_k\psi(A-k)(k-A)^r$, $r=0,1,2$, are $1,0,1/4$. This follows by inserting the three quadratics on $|A-\operatorname{round}(A)|\le1/2$. Expanding about $w$, the displacement $2\epsilon(k-A)$ adds $\epsilon^2\phi''(w)/2$ at second order. The derivatives of the three moments are zero. The Taylor remainder of degree $r$ in that displacement and its derivative in $\xi$ are both $O(\epsilon^{r+1}\operatorname{poly}(|w|)\phi(w))$ for the fixed polynomial times Gaussian functions used here, since the displacement and its derivative are both $O(\epsilon)$. The spline and its first derivative are bounded, including at knots.

Take the difference of (6) from $j=m-1$ to $j=m$, earlier minus later, and divide by $\epsilon$. Evaluate $q,w$ at $m$. The increments are $\epsilon$ and $\epsilon/a_*$. The result is
$$
\begin{aligned}
 & f(w)+\epsilon P(q,w)+O\big(\epsilon^2\operatorname{poly}(|q|+|w|)\phi(w)\big),\\
 & f(w)=w\phi(w)/a_*,\qquad
 P(q,w)=\frac{\phi''(w)}{2a_*^2}
   -\frac12\left(\partial_q+a_*^{-1}\partial_w\right)(q\phi''(w)).
\end{aligned}                                                       \tag{7}
$$
The derivative bound persists. In particular for the reference $q_0=m\epsilon$, $w_0=m\epsilon/a_*=1+O(\epsilon)$, the leading term tends to $f(1)>0$. This proves the asserted asymptotic for $c_*$.

For $x=x_y$ write
$$
               R(x)=f(1-x)/f(1)=(1-x)e^{x-x^2/2}.
$$
Let $J_n(y)$ and $C_N(y)$ denote a single label's contributions, including $1/y$. For any fixed $r>0$, $N=\lfloor rn\rfloor$, and any fixed $a>0$, we obtain
$$
\begin{aligned}
 y J_n(y)&=z_y R(x)+O_a\left(n^{-a}+\frac{1+d_y}{n}
                      \operatorname{poly}(x)e^{x-x^2/2}\right),\\
 y C_N(y)&=z_y e^{-x^2/(4r)}+O_{a,r}\left(n^{-a}+\frac{1+d_y}{n}
                      \operatorname{poly}(x)e^{-x^2/(4r)}\right).
\end{aligned}                                                       \tag{8}
$$

For the first line divide (7) by the reference expansion. The crucial fact is $f'(1)=0$. Shifting $1-x$ by $O(\epsilon(1+l+t))$ costs at most
$$
 O\left(\epsilon(1+l+t)(x+\epsilon(1+l+t))
              \operatorname{poly}(x)e^{x-x^2/2}\right)
$$
in supremum and Lipschitz bounds. The reference shift costs $O(\epsilon^2)$. Similarly $P(q,w)-R(x)P(q_0,w_0)$ costs at most
$O((x+\epsilon(1+l+t))\operatorname{poly}(x)e^{x-x^2/2})$ in both bounds, using $|q-q_0|\le\epsilon(s+t)$ and the cancellation at $x=0$ with zero shift. This term has the extra factor $\epsilon$. Sum using (4). In particular the rounding and variance changes have cost $O(1/n)$ at a fixed label.

For the second line use the geometric ratio calculation in [StrictCount §5](StrictCount.md). The exponent at $l=t=0$ is
$-d_y^2/(4N)+O_r((1+i)/n+i^3/n^2)$. At the retained $l,t$ the extra log cost is $O_r((l+t)(1+i+l+t)/n)$. Both errors are $o(1)$ uniformly in the central range. Retain the Gaussian on exponentiating. Replacing $N$ by $rn$ there costs $O_r(x^2/n)$ in the exponent. Now $i=O(d_y)$, so the moment bounds give the displayed result.

In both lines the omitted $l+t$ costs $O_a(n^{-a})$ by any sufficiently high moment. Even the first ratio of differences and its Lipschitz constant are $O(n)$ since $\psi,\psi'$ are bounded. If $d_y>\sqrt n\ln n$ and $l+t\le n^{1/100}$, the cells of (5) stay at least $c d_y$ away from their binomial means for all large $n$. Their lengths are $O(n)$ whenever defined. Binomial deviation therefore pays for the values and derivatives to arbitrary power accuracy. The analogous geometric tail in the second line follows from StrictCount (9) and its proof. Gaussian main terms are then negligible as well.

## 4. Positivity, summability and what the difference misses

Use the finite positive weights $a_y=z_y/y\asymp1/y$. By StrictCount (7) their sum over all labels is $\Delta$. Put
$$
 F(x)=1-R(x),\qquad H(x)=1-e^{-x^2/4},\qquad
 W=\sum_{y\in\mathcal F}a_y,\qquad P_n=\sum_{y\in\mathcal S}a_y H(x_y).
$$
Equations (8) give
$$
\begin{aligned}
 D_n &= W+P_n+O(1/n+\sqrt{P_n/n}),\\
 A_n &= W+\sum_{y\in\mathcal S}a_y F(x_y)+O(1/n+\sqrt{P_n/n}).
\end{aligned}                                                       \tag{9}
$$
Indeed with $d_y=x_y\sqrt n$, each error in (8) is $O(1/n+\sqrt{H(x_y)/n})$ before weighting. Apply Cauchy–Schwarz. To control the difference on its own scale, for $r>1/4$ put
$$
               K_r(x)=e^{-x^2/(4r)}-R(x),\qquad K=K_1 .
$$
For $0<x<1$ use $\ln(1-x)<-x-x^2/2$. For $x\ge1$ use $R(x)\le0$. Thus $K_r$ is positive off zero. It is asymptotic to $(1-1/(4r))x^2$ near zero. On $x\ge1$ it is the sum of the two absolute kernel values. In particular $K$ has the comparison in (2). For every fixed $r>1/4$ both errors in (8) are $O_r(1/n+\sqrt{K_r(x)/n})$ before weighting. At infinity this follows by absorbing polynomial factors into half the exponent of the corresponding Gaussian. Cauchy–Schwarz now gives (2) with $K_r$ and $C_{\lfloor rn\rfloor}$ in place of $K$ and $C_n$. Absorbing half of the nonnegative main term proves both lower comparisons for $A_n$ in (1).

For the upper comparison, $F/H$ has a continuous extension at zero with value 4. The ratio
$$
                F'/H'=2(2-x)e^{x-x^2/4}
$$
is increasing to $x=2-\sqrt 2$, then strictly decreasing through 2, then negative. Up to 2 the ratio $F/H$ is a weighted average of these derivative ratios on $[0,x]$ with weights $H'$. It therefore has one maximum, where the decreasing derivative ratio crosses it. Equivalently differentiate $(F'/H')H-F$. The crossing is in $(.77324,.77325)$, and the derivative ratio at $.77324$ is less than $4.5782$. The [rational checks](check_peak_comparison.py) use the exponential series with upper and lower remainders. Thus $F\le4.5782H$ everywhere. In (9) the spare $.0008P_n$ absorbs any fixed constant times $\sqrt{P_n/n}$ at a cost $O(1/n)$. The coefficient on $W\ge0$ has slack too. This proves (1).

For (3), (2) implies $|C_n-J_n|\ll M_n+1/n$ and $M_n\ll |C_n-J_n|+1/n$. For every integer $d\ge1$ and $0\le p<1$,
$$
                   \sum_{k\ge1}2^{kp} K(d 2^{-k/2})\asymp_p d^{2p}.
$$
One term with $2^k\asymp d^2$ suffices for the lower. The upper follows by geometric summation above $d^2$ and Gaussian decay below. Since $d_y\asymp s$ for $s>0$ and the term at $s=0$ vanishes, nonnegative summation gives (3). The first assertion there is the case $p=0$ using StrictCount (3). If the second moment is finite, $K(x)\ll x^2$ gives $M_n=O(1/n)$. Conversely an upper bound on $n(C_n-J_n)$ on a subsequence gives one on $nM_n$ by (2). Fatou's lemma and $\lim_{x\to0}K(x)/x^2=3/4$ give the second moment.

The leading kernels also show the limitation of an argument that uses only differences. Every finite $s$ contributes to a band of scales, whereas $W$ cancels **exactly** on subtraction in (9), at every scale. Both $D_n$ and $A_n$ tend to $W$. A single permanently failed label would give $W>0$. Even arbitrarily strong moment control for successful labels alone cannot be substituted for an upper bound on $W$ in these formulas. Compare the distinct branch-deletion test in [W2816](https://research-crafter.com/p/collatz/docs/W2816).

## 5. The boundary index

The same calculation reaches the endpoint $r=1/4$ if the observation is moved a bounded amount **earlier**. There exists a fixed integer $B_0$ such that for any fixed integer $B\ge B_0$ and $m=\lfloor a_*\sqrt n\rfloor-B$,
$$
                        J_n\le C_{\lfloor n/4\rfloor}+O_B(1/n).
                                                                    \tag{10}
$$
The reference $c_*$ must be evaluated at the changed date too. With arbitrary bounded rounding one still gets $O(n^{-3/4})$ at this endpoint. The proof does not supply an effective $B_0$.

Indeed $K_{1/4}$ is positive away from zero by the same logarithmic inequality, and $K_{1/4}(x)=x^3/3+O(x^4)$ as $x\downarrow0$. Away from zero the preceding square-root bound continues to hold. On $[0,1/4]$ the error per label before division by $y$ in (8) is at most $O(\epsilon^2+\epsilon x)$. Maximizing $C\epsilon x-c x^3$ for $x\ge0$ costs $O(\epsilon^{3/2})$, giving the assertion for arbitrary bounded rounding.

For the stronger bound put $\sigma=(m-a_*\sqrt n)/a_*$, so $w_0=1+\epsilon\sigma$. In the first line of (8), on $0\le x\le1/4$ retain one extra term:
$$
             yJ_n(y)=z_y R(x)+
                 \epsilon\sigma z_y\,f'(1-x)/f(1)
                    + O(\epsilon x)+O_B(\epsilon^2).                 \tag{11}
$$
The constant of $O(\epsilon x)$ is independent of $B$. In (7) expand $f$ about $1-x$ and $f(w_0)$ about 1. The reference derivative is zero. Besides the displayed correction, the term linear in $\epsilon$ from $f$ has factor $(2\xi-2l+t)f'(1-x)$, bounded in Lipschitz norm by $O((1+l+t)x)$. In the first-order terms involving $P$ replace $q_0,w_0$ by $a_*,1$ while retaining the shift $-\epsilon s$ in the numerator's first argument and $-x$ in its second. This costs only $O_B(\epsilon^2)$ after taking moments. The remaining difference vanishes at zero and is $O(x)$ since $\epsilon s\ll x$. This proves (11). Now $f'(1-x)/f(1)\ge c x$ on this interval and $z_y$ is uniformly positive. A sufficiently negative fixed $\sigma$ pays for both $O(\epsilon x)$ errors including the one for the odd row. This proves (10).

A smaller $r$ cannot follow by the same pointwise comparison of leading kernels near zero, since $K_r(x)/x^2\to 1-1/(4r)<0$. This does not give a counterexample to an inequality for actual Collatz sums. The same caveat applies to the maximum ratio of the leading kernels in §4.

## 6. Scope of the checks

[The replay](check_peak_comparison.py) evaluates 900 initial-halving sums and checks the numerical bracket in §4 using rational intervals. For a prefix of total $t$ put $Q=n+j-s-t$ and use the argument $A$ of (5). Its positive source and all of its negative terms one layer later combine to
$$
           B(Q,A)-\sum_{a=1}^Q2^{-a}B(Q-a,A-1)=2^{-Q}\psi(A).
$$
This is the contribution with only initial halvings left. It follows by subtracting the initial-halving identity of §2 at consecutive gap counts, or by Pascal's rule. The equality still holds when $A$ is rounded down to a fixed mesh of step $1/q$ since the translation is integral. The replay tests this using 6,198 prefix terms over 58 small choices of date, row and mesh size. It compares the resulting sums with independently advancing the actual starts and counting visits to 4. Omitting the exception for a terminal multiple of three changes six of those observations. These finite checks do not verify the project inputs, signs at asymptotic dates, or any limiting rate.
