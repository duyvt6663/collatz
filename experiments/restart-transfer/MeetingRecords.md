# Approximating the signed change to better than the single-step scale

**Proof used in [MeetingLaw](MeetingLaw.md).** Adopt its notation, hypotheses and conventions. The key extra precision is $o(n^{-1/2})$ in sum norm for the *normalized* change. A raw local central limit estimate at each age does not suffice. We first remove the dependence on the fractional odd count through second order. Even the two end strips of the averaging interval need a separate argument.

## 1. The approximation

Write $H=\lceil n^{3/5}\rceil$ and let
$$
 \omega(y)=\frac{1}{H\ln(2)y}\mathbf1_{\{H\le\ell<2H\}},
 \qquad \ell=\log_2 y .
$$
Its total mass is $1+O(2^{-H})$. For fixed $y$ and real $r$ put $t=n-r,\ u=\ell-\mu r,\ z=u/\alpha$. Let $\chi$ be a fixed smooth cutoff, 1 for $|r/n|\le1/4$ and zero for $|r/n|\ge1/3$, taking values in $[0,1]$ and evaluated at $r/n$. On its support form
$$
\begin{aligned}
 A(t,u)&=\sqrt{n/t}\left(1-\frac{u}{\mu t}\right)
       e^{-2z^2/t}\left(1-\frac1{4t}+\frac{2z^2}{t^2}
                                   -\frac{4z^4}{3t^3}\right),\\
 B_y(r)&=\chi(r/n)\bigg(A(t,u)+\frac{\alpha^2}{8}
                                       \partial_u^2 A(t,u)\bigg).
\end{aligned}
$$
Set $B_y=0$ elsewhere. Here and below $B_y$ depends on $n$. For real $s$ define an $\ell^1$ vector
$$
 V_n(s)=\sum_y\omega(y)\sum_{i\ge0}
    \big[B_y(i-1-s\sqrt n)-B_y(i-s\sqrt n)\big]\delta_{T^iy}.           \tag{1}
$$
Then for every fixed $A_0>0$,
$$
 \boxed{\displaystyle
 \sup_{|m|\le A_0\sqrt n}\|D_m-V_n(m/\sqrt n)\|_1=o(n^{-1/2}),
 \qquad
 \sup_{|s|\le A_0}\|V_n''(s)\|_1=O(1).}                              \tag{2}
$$
The first supremum uses integer $m$. We also have
$$
 \sup_{y,r}\sqrt n\,
 \bigg| B_y(r-1)-B_y(r)-
      \frac{1}{\sqrt n}R\left(\frac{r-\ell/\mu}{\sqrt n}\right)
 \bigg|=o(1)                                                         \tag{3}
$$
for $y$ in the support of $\omega$, and summing the absolute difference inside (3) over any translate of the integer lattice gives $o(1)$ uniformly in $y$ and the translate. In (3) extend $R$ to the whole real line by its formula.

To see these regularity estimates, on the cutoff support $t\asymp n$ and $z=-(\mu/\alpha)(r-\ell/\mu)$. Differentiating gives, for $0\le j\le3$,
$$
 |B_y^{(j)}(r)|\ll_j n^{-j/2}\exp(-c(r-\ell/\mu)^2/n).
$$
Indeed derivatives on the Gaussian and polynomial in $z/\sqrt t$ cost $O(n^{-1/2})$ after a slight decrease of the Gaussian exponent, and derivatives on $t/n$ or the cutoff cost $O(n^{-1})$. On bounded intervals of $x=(r-\ell/\mu)/\sqrt n$, $B_y(\ell/\mu+x\sqrt n)$ and its first $x$ derivative tend uniformly to $G(x)$ and $G'(x)$. This gives (3) by integration and Gaussian tails. For (1) bound the second derivative of the bracket by $n$ times the integral of $|B_y'''|$ on the unit interval. Summing over these disjoint intervals proves the second part of (2).

## 2. Renewal at a common label

Let $N=n+m$, $Q=2^{\lceil4\log_2 n\rceil}$, and take the cells $[bX/Q,(b+1)X/Q)$ for $Q/8\le b<8Q$. On each, replace the input weights by the uniform distribution on its integer points times $\psi(\log_3(b/Q))/b$. This costs $O(Q^{-1}+Q/X)$ in sum norm before normalization, by the variation of $1/x$, Lipschitz continuity and integer rounding. The interval covers the support.

In cell $b$ apply W1702 at starting width $\log_2(X/Q)$ and position $b$, with the stopping level averaged uniformly over
$$
                [H-\log_2 b,\,2H-\log_2 b].
$$
The shift by **the cell position** will align even the incomplete end strips at the same renewed $y$. Write $t$ for the first crossing date of the downward width walk, $a$ for its odd count, $w=\log_2(X/Q)-t+\alpha a$ and $i=N-t$. Use delay $\lfloor H/8\rfloor$. The chance of $i$ less than this delay is $O_C(n^{-C})$ for every fixed $C$. Indeed if the width has not crossed by $N-\lfloor H/8\rfloor$, it exceeds a level of order at least $H-O(\log n)$ there, above its mean by $\gg H$, so the binomial tail is $O(e^{-c H^2/n})$. W1702 (2) now gives the two true terminal states as $T^i y,T^{i+1}y$ from the **same** renewed integer, with any inverse power accuracy before normalization. Conditional on the stopped word it is uniform in $[b2^w,(b+1)2^w)$. Errors here are on distributions and therefore allow arbitrary terminal tests.

Fix $y,t,a$ and write $\ell=\log_2 y$ even at the edges. The only possible input cell is the one containing the real inverse image $y\,2^t/3^a$, so
$$
       b=\lfloor Q\,y\,2^t/(3^a X)\rfloor,\qquad
       0\le\ell-w-\log_2 b\ll Q^{-1}.                               \tag{4}
$$
Each cell's uniform atom is $(1+O(2^{-w}))2^{-w}$. Thus the input factor times this atom equals
$$
 \frac1y\big(\psi(A_*-a)+O(Q^{-1}+2^{-H/2})\big),\qquad
 A_*=\frac{\ell+t-\mu n}{\alpha}
      =\frac t2+\frac{\ell-\mu(i-m)}{\alpha}.
$$
There are boundedly many possible $a$ for each $t,y$, since $b/Q$ is bounded above and away from zero. Every $a$ with nonzero spline weight is included if $0\le a\le t$. Possible labels have $H-2\le\ell\le 2H+2$.

For a fixed word the stopping levels selecting its last position form $[w,w+d)$ up to endpoints. Here $d$ is the positive part of the least nonempty partial sum of the **reversed** steps $1-\alpha\,{\rm bit}$, and $0\le d\le1$. With expectation over uniform words of length $t$ and count $a$, the remaining unnormalized factor is
$$
    \frac{2^{-t}\binom ta}{H}
     \mathbb E\big|[w,w+d)\cap[H-\log_2 b,2H-\log_2 b]\big|.        \tag{5}
$$
For $H+2\le\ell<2H-2$ the expectation is exactly $(t-\alpha a)/t$. In fact $t-\alpha a=\mu n-\ell+O(1)>0$. Extend the reversed word periodically and write $S_j$ for its partial sums and $M_j=\min_{l\ge j} S_l$. The positive least nonempty sum from $j$ equals $M_{j+1}-M_j$. This telescopes to $t-\alpha a$ over a period and uniform words are invariant under cyclic shifts. This is the rotation average of [W2656 §2](https://research-crafter.com/p/collatz/docs/W2656).

For a contributing term $t\ge\mu n/2$ and $t\le n+O(\sqrt n)$. The central binomial bound with Gaussian decay gives
$$
 \frac{2^{-t}\binom ta}{c_n}
 \ll e^{-c(\ell-\mu(i-m))^2/n}.
$$
This follows also by taking the product of successive binomial ratios away from the middle. We may restrict to $|\ell-\mu(i-m)|\le\sqrt n\ln n$ with error smaller than any inverse power after summation. In that range $t=n+O(H)$, the delay is met, $0<a<t$ for the relevant indices, and every $i$ in the range is available. The omitted $i$ near zero or beyond $N$ have negligible Gaussian or cutoff weight. The cell errors in (4) now cost $O(\sqrt n/Q+\sqrt n\,2^{-H/2})$ after normalization and summation.


## 3. Interpolation in the interior

The centered quadratic spline satisfies for every real $x$
$$
 \sum_{a\in\mathbb Z}\psi(x-a)(1,a-x,(a-x)^2)=(1,0,1/4).             \tag{6}
$$
By translation and reflection it suffices to take $0\le x\le1/2$. The three weights at $-1,0,1$ are $(1/2-x)^2/2,\ 3/4-x^2,\ (1/2+x)^2/2$ respectively. The second moment being **constant** matters for a single step.

For $\delta=a-t/2=O(\sqrt n\ln n)$, Stirling's formula gives
$$
 \frac{(t-\alpha a)\,2^{-t}\binom ta}{\mu t\sqrt{2/(\pi n)}}
       = A(t,\alpha\delta)+O(n^{-2}(1+\ln n)^{10}).                 \tag{7}
$$
To see the coefficients, set $x=2\delta/t$. The entropy term in the logarithm is $-t(x^2/2+x^4/12+O(x^6))$. The square-root prefactor supplies $(1-x^2)^{-1/2}$ and the first Stirling correction in the logarithm is $-1/(4t)+O((x^2/t)+t^{-3})$. Expanding these after keeping the Gaussian gives precisely the three corrections in $A$.

Take $r=i-m$ and $u=\ell-\mu r$. Then $\alpha\delta=u+\alpha(a-A_*)$. Taylor-expand $A$ in that last shift. The third derivative is $O(n^{-3/2})$ uniformly here. By (6) the constant and quadratic terms give $B_y(r)$ and the linear term drops out. The errors in (7) and in Taylor's formula cost $O(\sqrt n\ln n\,(n^{-2}(1+\ln n)^{10}+n^{-3/2}))=o(n^{-1/2})$ over all central ages after integrating $1/(H\ln(2)y)$. Recalling $c_n$ accounts for the $\ln(2)$ in this measure.

At that point the normalized signed output is the sum of
$$
                   B_y(i-m)\,(\delta_{T^{i+1}y}-\delta_{T^iy})
$$
over $i\ge0$, integrated in $y$. Shifting the index gives (1), with a negligible initial endpoint $B_y(-1-m)$ since $\ell\gg H$. This argument concerns the interior only.

## 4. Why endpoint strips do not change the local answer

There are two strips of bounded log length left, of mass $O(1/H)$ in the extended measure $1/(H\ln(2)y)$. Absolute summation of (5) with no cancellation there could cost $O(\sqrt n/H)$, which would be too large for (2).

Use (4) to replace the expectation in (5) by
$$
                   \mathbb E\,|[\ell,\ell+d)\cap[H,2H]|+O(1/Q).
$$
On the central range, replace $d$ here by $d_\infty$, the corresponding positive least sum of an infinite independent fair walk. This costs $O(n^{-1/2}(1+\ln n)^2)$ uniformly. Here is a direct coupling proof. Examine the first $p=\lceil C\ln n\rceil$ reversed bits. Drawing without replacement from the conditioned word changes each conditional success probability from $1/2$ by at most $O(\ln n/\sqrt n+p/n)$. Sum over these $p$ trials. For the independent walk the probability of a partial sum below 1 at some length $\ge p$ is $O(e^{-c p})$ by the positive mean and a binomial tail. For the conditioned walk the same bound holds, with possibly different constants. Indeed its success proportion is at most $.55$ eventually. For $l$ draws the moment of $e^{\lambda N_l}$ for the number $N_l$ of ones is at most $(1+.55(e^\lambda-1))^l$ for $\lambda>0$. Expand the product and use $(a)_j/(t)_j\le(a/t)^j$ for inclusion of any $j$ specified positions, with falling factorials. The required tail has $N_l>(l-1)/\alpha$. Sum the exponential estimate and take $C$ large. On the complementary event the minimum is determined by the prefix since the first step is at most 1. This proves the replacement.

The remaining expectation depends just on $\ell$. With (6) and the leading Stirling term, each coefficient, apart from that expectation and $1/(H\ln(2)y)$, is now
$$
 \frac1\mu \sqrt{n/t}\,e^{-2u^2/(\alpha^2t)}
                          +O(n^{-1/2}(1+\ln n)^4).
$$
The total error from both replacements is $O((1+\ln n)^5/H)=o(n^{-1/2})$. The displayed leading term has bounded total variation over the central ages. For instance the derivative bound in §1 with $j=1$ applies equally to this term with the cutoff. Summing it against the difference of adjacent point masses therefore costs just $O(1/H)$ in sum norm by summation by parts. Adding or removing the strips from (1) itself costs the same by the derivative bounds. This proves (2).

The [exact replay](check_meeting_records.py) tests rotation with tied words, the signed index shift, the three interpolation moments and small instances of the alignment in (4). It does not certify W1702.
