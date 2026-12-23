# The permanent pair curve determines energy at each exponential resolution

**Conditional written argument for independent review under [N5203](FixedGapTriples.md).** Use its notation $F,\alpha,\mu,J,b,M,U$ and assume one permanent failure, $M\gg\ln\ln J$, the permanent pair curve (1), and the inputs for §3 of that note. We do not use the extra whole-band comparison in [Adaptive](Adaptive.md). This refines the frequency restriction in [LogSpectrum](LogSpectrum.md).

## A test on arbitrarily small fixed ranges

For dyadic $m$ with $b\le m$ and $2m\le J$, divide $[m,2m)$ into $\lceil(\ln m)^4\rceil$ equal intervals $I=[x,x+R)$. For $k\in\mathbb Z$ put
$$
 a_I(k)=\frac1R\int_I F(y)e^{-2\pi i t y}\,dy,\qquad
 t=k/R,\qquad \lambda=\frac{\log_2\max(1,|t|)}x,\qquad
 \xi=\sqrt x\,\|\alpha t\|,
$$
where $\|\cdot\|$ is distance to the nearest integer. Define
$$
 \sigma_n=\frac1M\sum_I\frac Rx\sum_k |a_I(k)|^2\delta_{(\lambda,\xi)} .
$$
On $[0,\infty)\times(0,\infty)$ these measures converge against compactly supported continuous tests to
$$
 \boxed{\quad \frac{\mathbf1_{0<\lambda<1}}{2\mu U\sqrt\lambda}
       \exp\left(-\frac{\pi^2}\mu\xi^2(1-\lambda)\right)
           d\lambda\,d\xi.\quad}                                    \tag{1}
$$
We can retain only
$$
                 \|(2-\alpha)t\|\le(\ln m)^8/m,\qquad
                 \|t\|<1/8 .                                         \tag{2}
$$
Consequently the unnormalized sum $M\sigma_n$ on **any** fixed open rectangle strictly inside $(0,1)\times(0,\infty)$, even subject to (2), must be $\gg M$. An upper $o(\ln\ln J)$ on just one such rectangle along unbounded $n$ would suffice. That upper remains open. Resolution $\lambda$ corresponds to log-coordinate frequencies around $2^{\lambda x}$. In particular an arbitrarily small positive fractional exponent suffices, as does an arbitrarily small positive range of phases.

## 1. Phase marginal

Use the Fourier transform with exponent $-2\pi i v\xi$. The marginal on $\xi>0$ converges against compactly supported tests to $\rho(\xi)\,d\xi$, where
$$
 \rho(\xi)=\frac1{\pi U\xi}\int_0^\infty e^{-\mu v^2}\sin(2\pi\xi v)\,dv
 =\frac{e^{-c\xi^2}}{\mu U\xi}\int_0^\xi e^{c r^2}\,dr,
 \qquad c=\pi^2/\mu .                                               \tag{3}
$$
The last identity follows by differentiating the sine integral and integrating by parts.

Here are details of localization. For $v\ge0$ write
$$
 B_n(v)=2\int (1-\cos(2\pi v\xi))\,d\sigma_n .
$$
Then $B_n(v)=H_n(v)+o(1)$ for fixed $v$, with $H_n$ from [N5203 (1)](FixedGapTriples.md). Dropping the incomplete bottom band costs at most $O(1/M)$. Replacing $1/y$ by $1/x$ costs $O((\ln m)^{-4})$ per band before normalization. Freezing $\lfloor v\sqrt y\rfloor$ at $x$ changes it by at most $O(1+vR/\sqrt m)$ on $I$. Telescope from the fixed smaller shift and extend each unit comparison to the full translated interval. The one-power comparison for $F$ costs $O(m^{-1/2})$ per unit length on average by N3330, so the band error is $O(m^{-1/2}+v(\ln m)^{-4})$. Periodizing on $I$ costs $O(v\sqrt m/R)$. All these bounds are summable over dyadic bands. By the binary labels and Parseval, the periodic expression has the stated form of $B_n$ with $v$ replaced inside each term by $\lfloor v\sqrt x\rfloor/\sqrt x$. Removing this floor costs at most a constant times
$$
  \sum_k\|\alpha t\||a_I(k)|^2\ll (m^{-1/2}+1/R)^{1/2}
$$
per interval average, by Cauchy and Parseval at a single power.

The same argument gives $B_n(v)\ll 1+|v|$ uniformly. Indeed the errors have this growth and [N5203 (4)](FixedGapTriples.md) bounds the telescoped $H_n(v)$ for $v\le\sqrt m/(2\alpha)$ on each band after summing the costs over such bands. Each intermediate shift is fixed and the translated domain stays in $[m/2,3m]$. There are $O(1+\ln(1+v))$ remaining bands, each costing $O(1/M)$. Extend $B_n,H$ evenly. For smooth even $\Psi$ supported away from zero and of compact support, put $\psi=\mathcal F^{-1}\Psi$. Integrating $B_n$ against $\psi$ gives $-2\int\Psi(\xi)\,d\sigma_n$. Dominated convergence and the Fourier transform of $H'(v)=\operatorname{sgn}(v)e^{-\mu v^2}/U$ give (3). Positivity extends the convergence to continuous tests by approximation.

Restriction (2) costs $o(1)$ in total. Indeed by [LogSpectrum (4)](LogSpectrum.md), periodized shifts by $1$ and $(2-\alpha)q$ have mean square differences on $I$ of orders $O(m^{-1/2}+1/R)$ and $O(\sqrt{q/m}+q/R)$ respectively. Average the latter for $1\le q\le\lceil 2m/(\ln m)^8\rceil$. The geometric sum bound as in that note gives an omitted mass $O((\ln m)^{-4})$ per band before normalization.

## 2. No mass at or beyond resolution one

For small fixed $\epsilon>0$ we claim
$$
                \limsup_n\sigma_n\{\lambda\ge1-\epsilon\}\ll\sqrt\epsilon .
                                                                        \tag{4}
$$
Take $D=\lceil 2^{6\epsilon m}\rceil$. Uniformly for integers $|d|\le 10D$,
$$
 \sum_{2^{m-1}\le X<2^{2m+1}}\frac{|c(X+d)-c(X)|}{mX}
 \ll (m^{-1/2}+\sqrt\epsilon) Q_m/\sqrt m ,
$$
where $Q_m$ is from [N5203 §3](FixedGapTriples.md). This uses its refinement of (7) starting at zero with a large additive offset. Explicitly expose $h=\lfloor\delta_0m/2\rfloor$ low bits of $X$. The two offsets at that cut are at most $2^{3h+3}$ in absolute value for sufficiently small $\epsilon$, by the affine formula on the word and $|d|\le10D$. On surviving words apply (7) at $h$. The survival probability is $O((1+\sqrt{\ln(2+|d|)})/\sqrt m)$ and the expected absolute adjusted gap is $O(1+\sqrt{\ln(2+|d|)})$ by the stopped second moment argument there. The harmonic weights on each prefix are bounded by $2^{-h}$ times those for its quotient. This gives the claimed bound.

On $I$ average shifts $0\le v\le V_I=2^{-(1-2\epsilon)x}$. For large $m$, $V_I\le D2^{-y}$ throughout $I$. To bound $|F(y+v)-F(y)|$, insert $F(y+w)$ in between, with $w$ uniform on $[0,D2^{-y}]$. Both terms are bounded after averaging by a constant times local means of
$$
                   |F(z+u)-F(z)|,\qquad |u|\le 3D2^{-z},
$$
at $z=y$ and $z=y+v$ respectively. Integrate these means in $dz/m$ over $[m-1,2m+1]$. At fixed $z$ each integer offset from $X=\lfloor2^z\rfloor$ has probability $O(1/D)$ and absolute value at most $10D$. The preceding bound thus applies. In summing over $I$, the translated intervals overlap at most twice, even for different fixed $v$ in each interval. Periodization costs $O(\max_I V_I/R)$ per band. For $\lambda\ge1-\epsilon$, $V_I|t|\ge 2^{\epsilon x}$, so averaging the Parseval multiplier gives at least one. Sum using $\sum_m Q_m/\sqrt m\ll M+1$ from N5203 (6), proving (4).

## 3. Transport of the energy

For $r\ge0$ let $f_r(y)=2^r\int_0^{2^{-r}}F(y+w)\,dw$, extending $F$ by zero to negative arguments. For any fixed $\epsilon>0$, uniformly for $r\le(1-\epsilon)y$,
$$
       2f_r(y)=f_r(y-1)+f_r(y+\alpha-1)+O_{\epsilon}(y^{-6}).            \tag{5}
$$
This is the [harmonic identity](TriplingBalance.md) at shorter scales. To justify the **relative** error, the interval of integers has length $\asymp 2^{y-r}$. In the proof of the single-progression comparison there, use subintervals of length at least $2^{y-r}y^{-10}$, stride three and $l=\lfloor\epsilon y/100\rfloor$ odd updates. The word errors and endpoint errors then have $2^{r-y}$ in place of $2^{-y}$ and are still exponentially small. N3169 at power ten gives $O_\epsilon(y^{-10})$ for the difference of ordinary label averages. On shorter subintervals use the trivial unnormalized bound. Partial summation and the even-odd split in that proof now give (5), including the negligible rounding of the endpoints.

Let $\sigma$ be any subsequential limit on $\xi>0$. By (3),(4) its full phase marginal is (3) and it is supported on $0\le\lambda\le1$ with no mass at one. For smooth $\phi$ supported in $[0,1)$, allowed to be nonzero at zero, and $\Psi,\psi$ as in §1, we show
$$
 \int\left[\mu\left(-\lambda\phi'(\lambda)\Psi(\xi)
           +\tfrac12\xi\phi(\lambda)\Psi'(\xi)\right)
           -\pi^2\xi^2\phi(\lambda)\Psi(\xi)\right]d\sigma=0.         \tag{6}
$$

Write $q_d(y)=f_r(y) f_r(y+\alpha d)$ for $d\in\mathbb Z$. Multiplying (5) for the two arguments gives
$$
 4q_d(y)=q_d(y-1)+q_d(y+\alpha-1)+q_{d+1}(y-1)+q_{d-1}(y+\alpha-1)
          +O(y^{-6}).
$$
Use this with weight
$$
 W(y,r,d)=-y^{-3/2}\phi'(r/y)\psi(d/\sqrt y)
$$
and sum over $d$, integrating $dr\,dy/M$ on $r\ge0$, $y$ in the union of all bands. The formula applies for $|d|\le y^{2/3}$ by the support of $\phi'$. The remaining weighted tail is negligible by rapid decay, using boundedness of $q_d$. Moving the shifts to the weight costs $O(1/M)$ at the two endpoints since $\sum_d\int |W|\,dr=O(1)$. Dividing by four, the new weight after subtraction is
$$
 \tfrac14[W(y+1,r,d)+W(y+1-\alpha,r,d)+W(y+1,r,d-1)
               +W(y+1-\alpha,r,d+1)]-W(y,r,d)
     =\mu W_y+W_{dd}/4+E.
$$
Here $\sum_d\int|E|\,dr\ll y^{-3/2}$ by Taylor's formula with $d$ treated as real. Each $y$ derivative costs $1/y$, each $d$ derivative $1/\sqrt y$, with rapid decay in $d/\sqrt y$.

Freeze the differentiated weights at $y=x$ on $I$. The absolute error integrated over a band before normalization is $O(R/m)$ by the same derivative bounds. Periodize $F$ on $I$ before forming $q_d$. For each $d$ only an end length $O(1+|d|)$ can change, giving error $O(\sqrt m/R)$ per band. Both errors sum to $O(1)$. The periodic average of $q_d$ equals
$$
       \sum_k |a_I(k)|^2 \operatorname{sinc}^2(\pi 2^{-r}t)
                            e^{2\pi i d\alpha t},
 \qquad \operatorname{sinc}(u)=\sin(u)/u .
$$
For clarity, substituting $u=r/x$, $s=d/\sqrt x$ in the differentiated weight gives $x^{-5/2}$ times
$$
 \mu[(3\phi'/2+u\phi'')\psi+\phi's\psi'/2]-\phi'\psi''/4 .
$$
Poisson summation in $d$, with factor $1/\sqrt x$, evaluates the Fourier transform in $s$ at the nearest signed phase, whose absolute value is $\xi$. All other translates vanish for large $x$ by compact support. The result is
$$
 \mu[(\phi'+u\phi'')\Psi-\phi'\xi\Psi'/2]+\pi^2\xi^2\phi'\Psi.
$$
The remaining factor from the $r$ and $y$ integrals is $R/x$ times integration in $du$. In that integral replace $\operatorname{sinc}^2(\pi 2^{-xu}t)$ by $\mathbf1_{u\ge\lambda}$ at cost $O(1/x)$ uniformly in $t$. Indeed its difference decays on either side as $O(2^{-2x|u-\lambda|})$. Integrating from $\lambda$ to infinity gives exactly the integrand of (6). Parseval absorbs the summable error. This proves (6).

## 4. Determining the joint law

Finite sums of product tests suffice in (6) by smooth approximation on compact rectangles including $\lambda=0$. Change variables to $p=\lambda\xi^2,\xi$, and write $\tau$ for the image of $\sigma$. The transport derivative becomes $\xi\partial_\xi/2$ at fixed $p$. Thus on $0\le p<\xi^2$, the distributional $\xi$ derivative of $\xi e^{c\xi^2}\tau$ is zero. It follows that
$$
                  d\tau=\frac{e^{-c\xi^2}}\xi\,d\xi\,dA(p)
$$
for a positive locally finite measure $A$ on $[0,\infty)$. Indeed on each product rectangle inside this domain, tests of zero integral in $\xi$ are derivatives of compactly supported tests there, so the weighted measure factors with Lebesgue measure in $\xi$. The factors agree on overlaps since each vertical section is connected.

By (3) and the absence of mass on $p=\xi^2$,
$$
           A([0,\xi^2))=\xi e^{c\xi^2}\rho(\xi)
                       =\frac1{\mu U}\int_0^\xi e^{cr^2}\,dr
$$
almost everywhere and hence everywhere by left continuity. This excludes an atom at zero and determines $A$. Substituting $p=\lambda\xi^2$ gives (1). The limit is unique.

The transport uses the true permanent invariance and progression estimates. The identification of its input measure uses the additional pair comparison of N5203. We obtain a necessary distribution of energy for a permanent counterexample, leaving the decisive upper bound unresolved.

## 5. An equivalent test using local proportions

For $0<a<1$ and $v>0$ put $d_I=\lfloor v\sqrt x\rfloor$ and use the local averages $f_{ax}$ of §3. Then
$$
 \lim_n\frac1M\sum_I\frac1x\int_I
      |f_{ax}(y+\alpha d_I)-f_{ax}(y)|^2\,dy
 =L_a(v):=\frac1{2U\sqrt{\pi\mu}}
    \int_0^a\frac{1-e^{-\mu v^2/(1-s)}}{\sqrt{s(1-s)}}\,ds .           \tag{7}
$$
Thus a fixed arbitrarily small $a>0$ suffices. The means are permanent failure proportions over intervals containing $2^{(1-a+o(1))x}$ consecutive integers, with an exponentially small discrepancy from uniform integer weighting.

Indeed integrating (1) against $2(1-\cos(2\pi v\xi))$ up to $\lambda=a$ gives $L_a(v)$ by the Gaussian integral. At $a=1$ it gives $H(v)$, as seen by differentiating in $v>0$ and substituting $w=\sqrt{s/(1-s)}$, with both sides tending to zero as $v\downarrow0$. Since $B_n(v)\to H(v)$, the finite positive measures $2(1-\cos(2\pi v\xi))\sigma_n$ converge with their total masses. Thus their mass outside a suitable compact set is arbitrarily small for large $n$. Periodization and floor removal in (7) have the same summable errors as in §1. Parseval leaves the integral of $\operatorname{sinc}^2(\pi 2^{-ax}t)$ against these weighted terms. The multiplier tends uniformly to one below $\lambda=a-\epsilon$ and zero above $\lambda=a+\epsilon$. Shrink $\epsilon$ to zero using the absence of an atom at $a$.

For example, the corresponding **signed** product of successive changes with the middle value subtracted from both neighbors has limit $L_a(v)-L_a(2v)/2$. This follows by translating the second squared difference on each interval and using the elementary product identity. This signed statistic is positive for $v>\sqrt{\ln(2)/\mu}$, and negative for sufficiently small fixed $v>0$ when $a<1$, by expanding the exponential uniformly on $[0,a]$. The unsmoothed binary product in N5203 is always nonnegative. The sign change therefore quantifies how much cancellation must be introduced by replacing the actual labels with local averages.
