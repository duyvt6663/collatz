# A signed count with just one reference bit per block

**Conditional proof under [N5249](SignedReversals.md).** This uses [PrefixCancellation](PrefixCancellation.md) together with Solver 4's coalescing limit as used in [W2472 §2](https://research-crafter.com/p/collatz/docs/W2472), [W2438 (4)](https://research-crafter.com/p/collatz/docs/W2438), [W2421](https://research-crafter.com/p/collatz/docs/W2421) and their inputs. The reference is a fixed successful site. The outcome measurements use the prescribed finite deadlines. All observations below are ordinary integer counts.

## 1. A cancellation and its boundary

Keep $K,s,g,p,q,\mu$ of PrefixCancellation §1. For example take $s=5K$. Fix $0<b<1$, set $d=\lfloor bK\rfloor$, split $[2^K,2^{K+1})$ into $2^d$ equal consecutive blocks $I$ of size $L=2^{K-d}$. Set
$$
 A_I=\sum_{a\in I}g(a),\qquad H_I=\sum_{a\in I}g(3a+2),\qquad
 B_I=6561\,(\#010-\#101)_I .
$$
Here $g(x)={\bf1}_{V(x)=65536}$ and the last count is on $a=6561z+5651$ only, at $x=65536z+56444,9x+8,81x+80$ through date $s+16$. No delay in the reference calculation is needed here. We obtain
$$
 \boxed{\quad
 \frac{\sqrt K}{2^K}\sup_{m\in\mathbb Z}
 \left|\sum_{I:A_I\le m} B_I\right|\longrightarrow0 .\quad}          \tag{1}
$$
The same holds with $H_I$ in place of $A_I$, and even with separate simultaneous thresholds on both. Thus a fixed positive proportion of the digits can be used for this kind of selection. In contrast,
$$
 \boxed{\quad
 -\frac{\sqrt K}{2^K}\sum_{I:A_I>H_I}B_I
       \longrightarrow \frac{p}{2(1-q)}\,\mathbb E|X_g| .\quad}         \tag{2}
$$
The constant $\mathbb E|X_g|$ is strictly positive and independent of the failure labels. A zero limit along any subsequence in (2) would rule out every permanent failure. We have **not** obtained that bound. Even $b=1/2$ suffices, giving an experiment with roughly square-root block length. The sign in (2) matters. One uses the *relative ordering* of two close counts instead of a threshold on either.

## 2. The local value and its derivative

Use the coalescing Brownian system $\mathcal C(x)$ of W2472 §2, variance rate one for unit time, and give each distinct terminal an independent site label of law $\nu$. For $f=c,g$, write $\xi_f(x)$ for the corresponding failure or reference bit of the label at $\mathcal C(x)$. Let $\varphi_a$ denote the centered normal density of standard deviation $a$, and put
$$
 a_b=\sqrt{(1-b)/b},\qquad Z_f(z)=\int_{\mathbb R}\varphi_{a_b}(x-z)\xi_f(x)\,dx,
 \qquad X_f=-2\sqrt{\mu/b}\ Z'_f(0).
$$
For a uniform block $I$ we claim joint convergence
$$
       (A_I/L,\ H_I/L,\ \sqrt K B_I/L,\ \sqrt K(A_I-H_I)/L)
          \ \Longrightarrow\ (Z_g(0),Z_g(0),X_c,X_g).                \tag{3}
$$
The last two variables on the left are uniformly integrable. We give the details because a weak limit of local fractions by itself gives no derivative limit.

First use forward means in the logarithmic coordinate $u$ over length $w=2^{-bK}$, with starting density $(\ln 2)2^u$ on $[0,1)$. For each fixed real $v$ shift the argument by $R^{\lfloor v\sqrt K\rfloor}$, where $Ru=\{u+\log_2 3\}$. The joint limit of these local means for any finite list of $v$ and bits $f$ is
$$
                      Z_f(2\mu^{3/2}v/\sqrt b).                      \tag{4}
$$
Indeed repeat W2472 (5) with the extra rotations in each moment. The resolution is $h=\lfloor bK+K^{1/4}\rfloor$. The shift adds $\mu\lfloor v\sqrt K\rfloor/\sqrt h$ to the corresponding centered spatial location. After dividing by the Brownian standard deviation $1/(2\sqrt\mu)$ the starting normals have this displayed shift and standard deviation $a_b$. The same common rotation centers all the factors. W2438 (4) gives joint site labels, so bits may differ among the factors. The translated density is handled by compactness in $L^1$ as in W2472. Boundedness and joint moments give (4).

Use $G_f$ for the corrected profile of PrefixCancellation (5) at smoothing exponent $b$. The small corrections leave (4) unchanged for any fixed list, since translations preserve the uniform measure and the density is bounded. That proof gives
$$
 \|(1-U)^2G_f\|_2=O(K^{-1}),\quad
 (1-U)G_f=\mu S_w D_f^0+O_{L^2}(K^{-1}),
$$
where $Uh=h\circ R$ and $D_f^0$ is the undelayed sibling difference, with the fixed progression multiplier allowed for $c$. For fixed $v>0$, $j=\lfloor v\sqrt K\rfloor$, telescoping first differences shows
$$
 \left\|\sqrt K S_w D_f^0-
        \frac{\sqrt K}{\mu j}(G_f-U^jG_f)\right\|_2
                   \ll v+K^{-1/2}.
$$
Apply (4) first and then send $v$ to zero. Differentiation under the Gaussian integral is valid with bounded bits. This proves the joint limit of forward means with the scaled differences, including the indicated sign and constant.

## 3. From sliding means to literal counts

For $b'=b+\epsilon<1$ take the shorter forward mean of width $w'=2^{-b'K}$. Write $P$ for log-coordinate averaging on the integer blocks. If $D$ is either raw signed input, then
$$
 \|P S_{w'}D-PD\|_2\ll 2^{-\epsilon K}
$$
by the endpoint argument of PrefixCancellation. Hence orthogonal projection gives
$$
 \lim_{K\to\infty}K\|S_{w'}D-PD\|_2^2
        =(C_{b'}-C_b)p_f(1-p_f)
$$
for permanent labels, using (1) and (3) there before delaying the reference. For the unscaled reference value the identical argument uses the continuous cumulative energy $q^2+q(1-q)(2/\pi)\arcsin\sqrt b$ from W2430. Indeed the two moving-width bounds in PrefixCancellation §4 apply unchanged to that value. These errors vanish as $\epsilon\downarrow0$, also against the bounded density. Apply the preceding joint convergence at $b'$ and use continuity in $b$ of the Gaussian convolution and derivative on the same random field. This gives the block limit. The two reference averages differ by a quantity tending to zero in $L^2$.

The density makes the induced block law exactly uniform. Within-block log weights change the ordinary means of all these bounded variables by $O(2^{-d})$, negligible even after scaling. The first signed input at genuine late dates differs in scaled block $L^2$ from the permanent one by $o(1)$ as proved in PrefixCancellation §4. This establishes (3) and the bounded second moments needed for uniform integrability.

## 4. Why the two selections differ

Reflection $x\mapsto-x$ preserves the labeled system in law, fixes $Z_g(0)$ and negates both derivatives. Thus $\mathbb E[X_c\mid Z_g(0)]=0$. By W2472 §2's antichain argument $Z_g(0)$ has no atoms, since $0<q<1$ by positivity at two distinct eligible sites. This proves (1) by (3) and uniform integrability. For uniformity, on any sequence of thresholds take a convergent subsequence of the scaled thresholds clipped to $[-1,2]$. Both limiting comparisons have null boundary, including when the thresholds agree.

For (2) condition on the coalescing system and all reference bits. On each terminal the conditional failure probability is zero for reference one and $p/(1-q)$ for reference zero. The derivative of a constant is zero, so
$$
       \mathbb E[X_c\mid\mathcal C,\xi_g]=-\frac p{1-q}X_g .
$$
Also $X_g$ has no atom at zero. Conditional on the system there are almost surely infinitely many distinct cells of positive length strictly to the right of zero, by W2472 §2 and order of the paths. Each contributes a nonzero coefficient of the same sign to the derivative, since $x\varphi_{a_b}(x)$ has constant positive sign there. Conditioning on all but $N$ of those bits, the configurations at any specified atom form an antichain. Their total probability is at most the largest mass of a binomial $(N,q)$, tending to zero. Thus (3) applies to the strict comparison, and reflection gives $\mathbb E[X_g{\bf1}_{X_g>0}]=\mathbb E|X_g|/2>0$. This proves (2).

The [integer replay](check_reference_sign.py) checks the two equivalent ways of computing each signed count and the thresholds on small tables. It does not establish either limit.

## 5. Exactly where a surviving contribution must occur

There is a sharper localization in **both** count coordinates. Let $\Phi,\varphi$ be the standard normal distribution and density. Put
$$
  E_b(z)=2\sqrt{\frac{\mu}{1-b}}\ \varphi(\Phi^{-1}(z))
       \quad(0<z<1),\qquad E_b(0)=E_b(1)=0.
$$
The support of $(Z_g(0),X_g)$ is exactly the closed region $0\le z\le1$, $|x|\le E_b(z)$. For any open rectangle $S$ with closure in the **positive interior** $0<x<E_b(z)$,
$$
 -\frac{\sqrt K}{2^K}
   \sum_{I:\,(A_I/L,\sqrt K(A_I-H_I)/L)\in S} B_I
 \longrightarrow
 \frac{p}{1-q}\,
 \mathbb E[X_g\,{\bf1}_{(Z_g(0),X_g)\in S}].                          \tag{5}
$$
The expectation is strictly positive. Equations (3) and the conditional expectation in §4 prove the limit, since both marginal laws have no atoms. Thus it suffices to prove cancellation in **any one** such rectangle, however small but fixed. For example take $b=1/2$, $0.49<z<0.51$, $0.01<x<0.02$. Here $E_b(z)>0.4$ throughout, since $|\Phi^{-1}(z)|<0.1$ and $\mu>0.2$. This only requires counts. For the $x$ comparisons one can square after checking the sign.

To prove the support statement write $z$ as the standard Gaussian mass of a measurable set $D$, the rescaling of the part colored one. Then
$$
 x=-2\sqrt{\frac{\mu}{1-b}}\int_D y\varphi(y)\,dy .
$$
For fixed mass the extreme first moments are obtained by the left and right tails. This follows by moving any mass on the wrong side of the respective quantile to the other side. Integrating the derivative of the density gives the asserted envelope. Conversely slide an interval of Gaussian mass $z$ from one tail to the other, i.e. take endpoints at quantiles $s,s+z$ for $0<s<1-z$. Continuity gives every strict intermediate moment.

Each such finite interval coloring can be approximated in both integrals with positive probability. Work on a sufficiently large compact spatial interval and remove tiny neighborhoods of its two color boundaries. The four inner and outer endpoints of these neighborhoods have positive probability of all remaining distinct at time one, for instance by keeping the four independent Brownian drivers within disjoint tubes. Order then prevents any shared terminal between opposite prescribed colors on the retained pieces. Only finitely many terminals occur on the compact interval almost surely by W2472 §2. Assigning their requested colors has positive conditional probability since $0<q<1$. Tails and the two removed neighborhoods have arbitrarily small Gaussian mass and absolute first moment. Closure proves the full support claim.

In contrast, on any selection with $|A_I-H_I|=o(L/\sqrt K)$ uniformly, the contribution tends to zero even with absolute values on the **block sums**. Indeed its probability tends to zero by (3) and absence of an atom at zero, then use the bounded second moments. The same holds on closed regions separated from the displayed support. This supplies both a genuine cancellation range and a precise location of the remaining obstruction.
