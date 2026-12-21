# How rare would an almost perfect sorted list be?

**Conditional on [N5499](RankLaw.md) and the inputs there.** This treats both the last-quarter prediction and the actual strict-lead excess **without a reference box**. The two changes of color needed inside the original box are handled in [CornerFrequency](CornerFrequency.md). The gap remains to prove a stronger upper directly for the integers. We separate the two limits throughout.

## 1. An opposing bound and its precise limitation

Use all starts and the sort of RankLaw §1, with the one bit read from $100 k_{5K}>251K$. For $0<t<1$ let $e_I(t)$ be the error fraction against zeros on the first fraction $t$ of the list and ones thereafter. A split cell may be counted fractionally, or use an integer cutoff with a discrepancy at most $1/L$. Thus $e_I(3/4)$ is exactly N5499's test at large $K$.

Write $p$ for the probability of permanent failure under the W2369 first-site law. Any permanent counterexample gives $0<p<1$ on the cited inputs. If all starts succeed, $e_I(t)\to1-t$ in probability, uniformly in $t$ by the vanishing overall fraction of one bits. If a failure exists, put
$$
 r=\sqrt{2\ln(1/\delta)},\qquad G=\Gamma(p)+\Gamma(1-p),\qquad
 F_t(\delta)=\lim_{K\to\infty}\Pr_I(e_I(t)<\delta).
$$
For any compact nondegenerate interval $J\subset(0,1)$ we have uniformly in $t\in J$,
$$
 \boxed{\begin{aligned}
 F_t(\delta)&\asymp_{p,J}\delta\, e^{-Gr},\\
 F_J^{\rm best}(\delta):=\lim_{K\to\infty}\Pr_I(\min_{t\in J} e_I(t)<\delta)
             &\asymp_{p,J} e^{-Gr}.
 \end{aligned}}                                                       \tag{1}
$$
With $v=-\ln(4p(1-p))$ the rate is
$$
 G=\sqrt v+\operatorname{Li}_{3/2}(e^{-v})/(2\sqrt\pi)
       \ \ge\ \zeta(3/2)/(2\sqrt\pi)>.7369 .                          \tag{2}
$$
The rate follows from [BoundaryLaw (1)](BoundaryLaw.md), using [FitzGerald, Tribe and Zaboronski, Corollary 7](https://arxiv.org/pdf/2107.14504#page=18). For $v>0$ the derivative of the right-hand function of $v$ is strictly positive by
$$
 \sum_{n\ge1} e^{-nv}/\sqrt n <\int_0^\infty e^{-xv}/\sqrt x\,dx
                =\sqrt{\pi/v}.
$$
Use continuity at zero and the [rational enclosure](check_boundary_law.py).

In particular the last-quarter frequency is $o(\delta)$ even under failure. Proving $O(\delta^{1+\epsilon})$ at that cutoff for **one** $\epsilon>0$, or $O(\delta^\epsilon)$ when optimizing over e.g. $[.7,.8]$, would rule out **every** failure. Either upper would suffice for the limit inferior in $K$ at arbitrarily small fixed $\delta$. Equation (1) shows why the first, weaker upper cannot suffice.

## 2. Proof of (1)

The limit at each fixed cutoff is the Gaussian mass of error of the labeled coalescing field against the change at $u=\Phi^{-1}(t)$. Joint convergence for finitely many cuts is RankLaw §4, using the same sorted measure. The error as a function of the fractional cutoff is 1-Lipschitz. This gives joint convergence as a continuous function on $J$ and convergence for its minimum. All the limiting errors, including the optimized one, have no atoms. Indeed condition on the map and labels other than infinitely many cells wholly to the right of $\Phi^{-1}(\max J)$. These cells contribute the same additive error to every cutoff. Apply the weighted Bernoulli antichain argument of W2472 §2 as in CornerFrequency.

For a fixed cutoff use [BoundaryLaw §§4–5](BoundaryLaw.md) with one change from success to failure, scale $d=\delta$. In rank coordinates the ideal error is the absolute displacement of the change. The allowed normalized interval has length two. This gives the first line of (1), uniformly by compactness. For the upper in the second line take a mesh of spacing at most $\delta$ in $J$, using tolerance $2\delta$. For the lower use cutoffs spaced $3\delta$ apart. Two corresponding events of error below $\delta$ are disjoint by the triangle inequality, since the targets disagree on the length between them. This removes exactly the factor $\delta$.

For instance the limiting error at a fixed cutoff has a finite first reciprocal moment, but infinite moments of every reciprocal power above one. The optimized error has infinite reciprocal moments of every positive order. This follows by integrating (1). To express these claims on the finite lists use bounded continuous truncations, taking $K\to\infty$ first. There is no claim for an untruncated inverse of a finite-list error that may equal zero.

## 3. An explicit comparison with the actual strict-lead counts

Let $P_I,R_I,Y_I=P_I-R_I$ be the original proportions of [LeadExtremes §1](LeadExtremes.md) with no restriction on $z_I,x_I$. Write $D=\sqrt{2\pi\mu}$, $\mu=1-\tfrac12\log_2 3$ and $M_0=D\varphi(0)=\sqrt\mu$. Under failure, for $A_I=Y_I$ or $P_I$,
$$
 \boxed{\displaystyle
 \lim_{\delta\downarrow0}\limsup_{K\to\infty}
 \left|\sqrt\delta\,\frac{\Pr_I(A_I>M_0-\delta)}
                   {\Pr_I(e_I(1/2)<\delta)}
       -\sqrt{\frac{2\varphi(0)}{D}}\right|=0 .}                      \tag{3}
$$
Thus the near-ceiling frequency here has order $\sqrt\delta e^{-Gr}$. Inside the original box both the ceiling and the power of $\delta$ are different.

Indeed let $c(U)$ be the limiting permanent bit from RankLaw §4 and $m=\mathbb E c(U)$ at a standard normal $U$. Conditional on the field, for independent standard normals $U,V$,
$$
 M_0-Y=D\mathbb E[|U|\,|c(U)-{\bf1}_{U>0}|],\qquad
 R=D\mathbb E[(V-U)_+c(U)(1-c(V))].
$$
The bound $(V-U)_+\le(-U)_++V_+$ gives $R\le\max(m,1-m)(M_0-Y)$. Thus $P=Y+R\le M_0$. When $P\ge M_0/2$, $m$ and $1-m$ are bounded below by Cauchy–Schwarz applied to $P$, since $\mathbb E[(V-U)_+^2]=1$. Hence either near-ceiling test implies $M_0-Y=O(\delta)$.

Use the second row of BoundaryLaw §5 at zero for this test and the first row for the rank test. On a single ideal change at rank $1/2+z$, $R=0$ and
$$
              M_0-Y=D z^2/(2\varphi(0))+O(|z|^3).
$$
This follows by integrating the normal quantile from $1/2$ to $1/2+z$. The rank test uses $|z|<\delta$, the other uses $|z|<\sqrt{2\varphi(0)/D}\sqrt\delta$ up to a vanishing relative tolerance. Both use the same interval $[-r,r]$ in the normal coordinate. Compare probabilities by tiling the longer rank interval with intervals of length $2\delta$. In the original coordinate one may equivalently use equal lengths $2\delta/\varphi(0)$ with vanishing relative endpoint errors. By BoundaryLaw (5) their probabilities agree to relative $o(1)$ uniformly across the shrinking range. The at most two incomplete pieces cost $O(\delta e^{-Gr})$. Allow fixed inner and outer tolerances, use the error and converse estimates in BoundaryLaw §5, then send the tolerances to zero. Open and closed versions give (3) by convergence in law. This comparison uses no assumed independence between the two counts.

The [finite replay](check_rank_precision.py) tests the cutoff metric, packing, the global ceiling inequality and the comparison constant on exact finite fields. It gives no convergence rate.
