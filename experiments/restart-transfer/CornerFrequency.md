# How frequently can the original 101 excess approach its ceiling?

**Conditional result for independent review.** This is about the original [N5458](ReferenceFlow.md) sample. We use [N5499](RankLaw.md), [N5502](LeadExtremes.md) and their inputs. The analytic estimates on the limiting colors are given in [BoundaryLaw](BoundaryLaw.md). A single permanent counterexample, whether an escape or another cycle, would force two different observable block counts into a fixed ratio near the ceiling. We do not have a contradictory estimate on that ratio.

## 1. The comparison

Keep the shortcuts, octave, equal blocks and strict-lead proportions $P_I$ of $101$ and $R_I$ of $010$ from [LeadExtremes §1](LeadExtremes.md), with $Y_I=P_I-R_I$. In particular the lead lasts through $K$, the progression is $a=6561r+5651$ and the triple deadline is $5K+16$. Keep
$$
 S=(.49,.51)\times(.01,.02),\quad
 z_I=A_I/L,\quad x_I=\sqrt K(A_I-H_I)/L ,
$$
where $A_I,H_I$ count first site $65536$ on $a,3a+2$ over all $L$ integers in $I$. All frequencies below use **all blocks** as denominator.

Write $\mu=1-\tfrac12\log_2 3$, $D=\sqrt{2\pi\mu}$, $\lambda=\sqrt\pi/2$, $F(t)=D\varphi(\Phi^{-1}(t))$. The root and ceiling from N5502 use the standard normal density and cdf.
$$
 \begin{aligned}
 &m_*+n_*=.51,\qquad F(m_*)-F(n_*)=.02\lambda,\quad .255<m_*<.5,\\
 &u=\Phi^{-1}(1-m_*),\quad v=\Phi^{-1}(n_*),\quad M=F(m_*),\\
 &a_0=Du,\quad b_0=-Dv .
 \end{aligned}
$$
For orientation $M\approx.37528291$, $n_*\approx.24322257$, $m_*\approx.26677743$. Use unrounded values for the limits.

For a second test, sort **every** integer in each block as in RankLaw §1 using only its own parity word. Use the following labels.

* $g$ if its first W2217 site is $65536$.
* Otherwise $c$ if $100 k_{5K}>251K$.
* Otherwise $h$.

Predict $h$ on the first fraction $n_*$, $g$ in the middle and $c$ on the last fraction $m_*$. Round the two outside sizes down and write $E_I$ for the error fraction. Set
$$
 C_K(\delta)=\Pr_I(E_I<\delta),\qquad
 B_K(\delta)=\Pr_I((z_I,x_I)\in S,\ Y_I>M-\delta).
$$

If any permanent failure exists, then
$$
 \boxed{\displaystyle
 \lim_{\delta\downarrow0}\limsup_{K\to\infty}
 \left|\frac{B_K(\delta)}{C_K(\delta)}
               -\frac{1+a_0/b_0}{4a_0^2}\right|=0 .}                \tag{1}
$$
The ratio constant lies between **.9371477 and .9371482**. For every sufficiently small fixed $\delta>0$ the denominator is eventually positive. The same ratio holds replacing $Y_I$ by **$P_I$ alone**, and in either case even if in the numerator we also require $R_I<\epsilon\delta$ for any fixed $\epsilon>0$.

Let $p$ be the failure probability of a W2369 terminal label and $q$ its probability of success other than the reference. Under failure $p,q,1-p-q$ are all positive by [LeadExtremes §3](LeadExtremes.md). With $r=\sqrt{2\ln(1/\delta)}$ and $\Gamma$ given explicitly in BoundaryLaw (1),
$$
 \boxed{\displaystyle
 \lim_{K\to\infty} C_K(\delta)
    \asymp_{p,q}\delta^2\exp(-(\Gamma(p)+\Gamma(q))\,r).}           \tag{2}
$$
The same order holds for the upper and lower limits in $K$ of the numerator. In particular the near-ceiling frequency is $o(\delta^2)$, yet under failure it would dominate $\delta^{2+\eta}$ for **every** fixed $\eta>0$. Even an $O(\delta^{2+\eta})$ upper for its limit inferior along arbitrarily small $\delta$ would exclude every failure on the project inputs. There is no prescribed simultaneous dependence of $\delta$ on $K$.

## 2. Limit and deterministic stability

Use the joint limit of RankLaw §§3–4 and LeadExtremes §2. In the sorted-list measure keep the reference bit as well as the failure bit. Explicitly, each probe of the time and bit in RankLaw (4) can be multiplied by either value indicator of the first-site reference. The replacement of the time and failure bit there costs at most the same error on bounded Lipschitz probes, and the first-site comparison already keeps the whole site on every arm. Mixed moments therefore give the labeled limit with both bits. At equal limiting clocks the labels agree, so the sorting and tie argument there applies verbatim. Rounding affects at most two entries per block. Equivalently, in the limit the ordered labels at rank $\Phi(s)$ are just the three terminal colors $h(s),g(s),c(s)$ of the same unit-time coalescing map.

Write $m=\mathbb E c(U)$, $n=\mathbb E h(U)$, $z=1-m-n$, $x=-2\sqrt{2\mu}\mathbb E[Ug(U)]$ for independent standard normal arguments $U,V$ with expectation only over the arguments. Then
$$
 Y=D\mathbb E[Uc(U)],\quad R=D\mathbb E[(V-U)_+c(U)(1-c(V))],\quad
 P=Y+R .
$$
The limiting error $E$ is Gaussian mass assigned a wrong color relative to the cuts $v,u$. It has no atoms under failure. Condition on the uncolored map and all labels except those of infinitely many distinct cells wholly to the right of $u$. The errors there are independent Bernoulli variables of the same parameter with positive weights. The antichain bound of [W2472 §2](https://research-crafter.com/p/collatz/docs/W2472) gives the claim. Thus $C_K(\delta)\to\Pr(E<\delta)$.

Use the weighted errors $A,H$ of LeadExtremes §4 for $c$ at $u$ and $h$ at $v$, and $k=-v/(u-v)>.51$. On the closed box
$$
 \begin{aligned}
 DA&=M-Y+a_0(m-m_*),\\
 DH&=M-Y+\lambda(x-.02)+b_0(n-n_*),\\
 D(kA+(1-k)H)&\le M-Y.
 \end{aligned}                                                       \tag{3}
$$
Hence $Y\ge M-\delta$ forces $A+H=O(\delta)$ as well as $|m-m_*|+|n-n_*|=O(\delta)$. For the latter, each mass difference is at least $-O(\delta)$ by (3) and their sum is nonpositive.

We need a uniform version for $P$. If $P\ge M/2$, then $m\ge(M/(2D))^2$ by Cauchy–Schwarz since $\mathbb E[(V-U)_+^2]=1$. In the split for $R$ in LeadExtremes §4 keep $1-c(V)$ in the first term. For
$$
 W_c(s)=\mathbb E[(\min(V,u)-s)_+(1-c(V))]
$$
we have $W_c(v)\le W(v)<-v$, with $W$ the unweighted function there. Strictness follows from $v<-u$ and strict decrease of the Gaussian exceedance moment. On $[v,u]$ use the chord to zero at $u$. Below $v$ use Lipschitz constant $1-m$. Thus for a fixed $\kappa>0$,
$$
 W_c(s)\le(1-\kappa)(k(u-s)_++(1-k)(v-s)_+).
$$
Indeed on the left the right hand envelope without the factor has value $-v$ at $v$ and slope $-1$. The other term in the split has coefficient $m\le.51<k$ in front of $\mathbb E[(V-u)_+(1-c(V))]$. Decrease $\kappa$ if necessary. Using $c\le1-h$ gives
$$
 R\le(1-\kappa) D(kA+(1-k)H)\le(1-\kappa)(M-Y).
$$
In particular $P\ge M-\delta$ implies $M-Y\le\delta/\kappa$ for small $\delta$. The same $O(\delta)$ bounds on both costs and both mass differences hold.

## 3. Two locations and their areas

Under either near-ceiling condition, the third row of [BoundaryLaw §5](BoundaryLaw.md) applies to $1-h$ and $c$. For $E\le\delta$, the first row applies instead. In all cases $d=\delta$ in the notation there. Up to negligible probability on the scale $\delta^2 Q(r)$, with $Q(r)=P_q(r)P_p(r)$, use a single pair of changes $v',u'$ from $h$ to $g$ to $c$. The mass and absolute first-moment errors from extending the pattern beyond the interval are $o(\delta)$ in the tolerance sense there. Thus with bounded coordinates
$$
       X=\frac{\Phi(u')-\Phi(u)}{\delta},\qquad
       Z=\frac{\Phi(v)-\Phi(v')}{\delta}
$$
the two ideal outside masses are $m_*-\delta X,\ n_*-\delta Z$. For the ideal step colors $R=0$, $Y=F(m)$ and $\lambda x=F(m)-F(n)$. An error of size $o(\delta)$ in both mass and absolute first moment changes $P,R$ by $o(\delta)$ by bounding the kernel with $|U|+|V|$. Taylor expansion gives
$$
 \begin{aligned}
 z-.49&=\delta(X+Z)+o(\delta),&
 \lambda(.02-x)&=\delta(a_0 X-b_0 Z)+o(\delta),\\
 M-Y&=\delta a_0 X+o(\delta),&
 M-P&=\delta a_0 X+o(\delta),\\
 E&=\delta(|X|+|Z|)+o(\delta),& R&=o(\delta).
 \end{aligned}                                                       \tag{4}
$$

The numerator therefore uses the triangle
$$
       0<X<1/a_0,\qquad -X<Z<(a_0/b_0)X
$$
of area $(1+a_0/b_0)/(2a_0^2)$. The denominator uses $|X|+|Z|<1$ of area two. Both have null boundary. By BoundaryLaw (6) **the same** factor $D_{r,\delta}\asymp\delta^2 Q(r)$ multiplies these two areas. More explicitly use a fixed small tolerance on the normalized inequalities in (4), taking inner and outer regions and discarding the negligible exceptional probability from BoundaryLaw §5. For the lower bounds use the converse there on bounded change coordinates. Send the tolerance to zero. Open or closed versions have the same asymptotic. Weak convergence from the integer lists then gives (1)–(2) by the open-set lower and closed-set upper inequalities. The extra restriction on $R_I$ leaves the inner bound unchanged.

In particular, conditional on a near-ceiling block in the original box, the normalized signed deficit $(M-Y_I)/\delta$ has limiting cdf $s^2$ on $[0,1]$ in the same order of limits. Indeed the portion $X<s/a_0$ has this fraction of the triangle's area. This is a forced shape under failure. It supplies no arithmetic reason why the integer counts must violate it.

The [replay](check_corner_frequency.py) bounds the constants by rational intervals, checks the area calculation, and tests the deterministic inequalities on finite fields. The limiting assertions are separate.
