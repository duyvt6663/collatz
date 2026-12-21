# How often can a low word almost force one of the two reversals?

**Conditional proof for independent review.** Use [AlternatingTags](AlternatingTags.md), [FirstTie](FirstTie.md), [N5401](ReferenceSign.md) and their inputs. We obtain an upper bound and, if there is even one failure, the matching exponent. The upper bound alone does not rule out that exponent.

## 1. A quantitative bound on concentration

Use the original progression $a\equiv5651\pmod {6561}$ in $[2^K,2^{K+1})$, uniform over its members. For an integer $l$ form the cells given by the original high block $I$ and the low word $a\bmod 2^l$. Fix a direction, $101$ or $010$. Let $M_{K,l}(\varepsilon)$ be the probability of the union of cells with $I$ in the N5401 box $S$ where at least $1-\varepsilon$ of **all** progression members in the cell have both the chosen direction at $5K+16$ and a strict lead through $K$. Let
$$
 \mu=1-\tfrac12\log_2 3,\qquad b=1/2,\qquad s_0=(1-b)/\mu.
$$
For all sufficiently small **fixed** $\rho>0$ let $l=\lfloor\rho K\rfloor$ and set
$$
 L_+(\varepsilon)=\limsup_{K\to\infty}\sqrt K\,M_{K,l}(\varepsilon),
 \qquad L_-(\varepsilon)=\liminf_{K\to\infty}\sqrt K\,M_{K,l}(\varepsilon).
$$
Then with $\Phi$ the standard normal distribution function,
$$
 L_+(\varepsilon)\le\frac{2}{\sqrt{\pi\rho}}\exp\!\left(
       -\frac{s_0-\rho}{\rho}\,[\Phi^{-1}(1-\varepsilon)]^2\right)
                   \qquad(0<\varepsilon<1/2).                       \tag{1}
$$
If even one start misses one forever, both orientations satisfy
$$
 \boxed{\displaystyle
 \lim_{\varepsilon\downarrow0}\frac{\log L_\pm(\varepsilon)}{\log\varepsilon}
                  =\frac{2(s_0-\rho)}{\rho}.}                       \tag{2}
$$
Thus a gain of **any fixed positive power** over this exponent for the inner lower limit, even along a sequence $\varepsilon\downarrow0$ in just one direction, would exclude both cycles and escape. If every start succeeds, $L_+=0$ for every fixed $0<\varepsilon<1$, by AlternatingTags §1. Smallness of $\rho$ here is required by the progression comparison. No explicit numerical range for it is assumed.

There is a distinction between short and long disclosures. For fixed $\varepsilon<1/2$, every $l=o(K)$ already gives $\sqrt K\,M_{K,l}(\varepsilon)\to0$ without any hypothesis on failure, as proved in §5. But every fixed positive fraction of $K$ below $1/2$ gives a positive lower limit under failure, by (2) and the refinement argument of AlternatingTags §4.

## 2. Recovering the remaining smoothing after fixing the low word

Let $f_t$ be the true bit for avoiding $\{1,2\}$ through $t$. Use the two tags $t_i=i+k_l(x_i)$ for $x_0=a,x_1=3a+2$. Define $H_I(k)$ to be the ordinary average of $f_{5K-l}$ over the integers in $3^k2^{-l}I$. Equations (2)–(5) of AlternatingTags apply with $F_t=f_t$. Indeed the upper levels before each short comparison stay above two by halving, so the recursion is exact with the remaining time reduced, and N3169 retains this time. In particular,
$$
 \Pr(f_{5K}(x_i)=1\mid I,\ a\bmod 2^l,\ \text{progression})
                      =H_I(t_i)+O(K^{-4}).                         \tag{3}
$$
Linearly interpolate $H_I(k)$ in the coordinate $x=(k-l/2)/\sqrt K$, extending constantly beyond $0\le k\le l+1$. Write the result as $H_K(x)$. The functions are uniformly bounded and uniformly Lipschitz by AlternatingTags (3).

For a uniform block these functions converge in law for uniform convergence on compacts, jointly with the box coordinates, to
$$
 H(x)=\mathbb E_Z\,c_*\!\left(d(x+\sigma Z)\right),
 \qquad d=2\sqrt{\mu/b},\qquad \sigma=\tfrac12\sqrt{s_0-\rho},         \tag{4}
$$
where $Z$ is standard normal, and $c_*$ is the permanent failure field on **the same** coalescing system as the box. Only $Z$ is averaged.

Here is the identification, which uses all fixed shifts. For $j=\lfloor v\sqrt K\rfloor$, let $D$ be the height shift in AlternatingTags §3 and omit the one possible block cut internally by a wrap. The average on the rotated interval $3^j2^{-D}I$ with deadline $5K-D$ equals
$$
 \mathbb E H_I(j+B_{l-D})+o(1)
   =\mathbb E_Z H_K(\mu v+\sqrt\rho\, Z/2)+o(1)
$$
for a fair binomial $B_{l-D}$. The first equality uses the unextended integer formula also outside the interpolation range. Those tails are negligible since the center is $l/2+O(\sqrt K)$ and the variance is $O(K)$. The second equality follows uniformly in the block by bounded Lipschitz convergence, since $D=\alpha j+O(1)$. On each fixed finite list of shifts the rotated averages converge jointly with the box to
$$
             \mathbb E_Z c_*\big(d(\mu v+\sqrt{s_0}\,Z/2)\big).
$$
This is AlternatingTags (6), since $d\sqrt{s_0}/2=\sqrt{(1-b)/b}$. Replacing the permanent bit by the true deadlines costs $o(1)$ in ordinary mean by tightness of sites and normalized entry times, $5>1/\mu$, and bounded rotated density.

Take a subsequential joint limit with the countable list of rational $v$. Tightness follows from the uniform Lipschitz bound and boundedness. The limiting list determines the convolution of the limiting profile with the centered Gaussian of variance $\rho/4$ everywhere by continuity. This determines the bounded continuous profile uniquely. In fact, if a difference $h$ has zero convolution, the finite signed measure $e^{-2x^2/\rho}h(x)\,dx$ has identically zero bilateral Laplace transform. The transform is entire, hence its Fourier transform also vanishes. On the compact space of functions with the given common bounds the map to this list is continuous and injective, so the law is determined jointly with the box. One can enlarge the Lipschitz bound to include (4). Adding variances shows (4) has exactly the required convolution, proving the claim.

## 3. Why a large separation is necessary

The tags centered at $l/2$ in units $\sqrt K$ are written $x,y$. Restrict the low word to a strict lead through $l$ and multiply the law by $\sqrt K$. By the stopped entrance calculation in AlternatingTags §4, its limiting mass is $2/\sqrt{\pi\rho}$. In the normalized law the gap $G=y-x>0$ has tail $e^{-g^2/\rho}$ at $g\ge0$, independent of the centered sum $x+y$ which is normal of variance $\rho/2$. The block and low word are independent up to exponentially small total rounding error, since each residue in a block has count $L/(6561\cdot2^l)+O(1)$ for block length $L$. Thus this finite measure combines independently with the joint limit of §2. No conditioning on eventual outcomes was used.

For $101$, (3) requires $H_K(y)-H_K(x)\ge 1-2\varepsilon-o(1)$ on a qualifying cell. Indeed the right bit has mean at least $1-\varepsilon$ and the left at most $\varepsilon$. Reverse the sign for $010$. In the limit the absolute difference in (4) is at most
$$
                   2\Phi(G/(2\sigma))-1
$$
by total variation of the two normals, whose densities cross at their midpoint. Apply the closed-set upper bound to (3) jointly with the stopped tags. Therefore only $G\ge 2\sigma\Phi^{-1}(1-\varepsilon)$ can contribute in the limit. The gap tail gives (1) even if the box condition is omitted.

## 4. Why the exponent cannot improve if a failure exists

Suppose $p=\nu(c)>0$. For each fixed sufficiently small $\varepsilon$ put
$$
 z=\Phi^{-1}(1-\varepsilon/16),\qquad A=\sigma z .
$$
Take the open tag intervals of radius $1$ around $-A-B$ and $A+B$, respectively, with a sufficiently large constant $B$ independent of $\varepsilon$. We first treat $101$.

In the spatial coordinate before multiplication by $d$ in (4), prescribe the following colors.

* In $[-B+2,B-2]$ place a reference interval and other successes with a little room at the boundaries so that the box holds regardless of the exterior. This uses the interior point $(.5,.015)$ of [N5401 §5](ReferenceSign.md). Take $B$ large enough that the omitted Gaussian mass and first moment are small, and take the boundary strips sufficiently narrow. Both kinds of success have positive mass, for example via $65536$ and $40960$.
* On $[-2A-B-2,-B+1]$ prescribe other successes, and on $[B-1,2A+B+2]$ prescribe failures. All intervening gaps may be left free.

Any conflicting prescribed pieces are separated by fixed gaps. The probability that the two endpoints in each separating gap stay distinct is bounded below **jointly** by a fixed $p_0>0$, using disjoint Brownian tubes on this finite set, independent of $A$. On this event no terminal can be shared by conflicting pieces. The expected number of distinct terminals over the entire interval in the actual spatial coordinate is $1+d(4A+2B+4)/\sqrt\pi$ by [W2472 §2 (4)](https://research-crafter.com/p/collatz/docs/W2472). Markov's inequality leaves probability at least $p_0/2$ with at most a constant times $1+A$ terminals and the required separations. Conditional independent labeling thus costs at worst a factor $\exp(-O(1+A))$, with constants allowed to depend on the failure mass. Exchanging the two outer colors gives the construction for $010$.

For each pair of tags in the indicated windows, the two normal intervals of radius $A$ are covered by the prescribed outer colors, up to endpoints. Hence $H(x)<\varepsilon/4$ and $H(y)>1-\varepsilon/4$ for $101$, and conversely for $010$. These are open conditions, as is the box. The stopped law gives the two tag windows mass at least
$$
          \exp\big(-4A^2/\rho-O_\rho(1+A)\big).
$$
For example use $|x+y|<1/2$ and $|G-2(A+B)|<1/2$, then subtract the two Rayleigh tails. Combining with §2 and using the open-set lower bound gives this same order of lower bound, with altered constants, for the scaled mass of cells satisfying the two strict inequalities before the full lead test.

By (3) and a union bound, within each such cell the desired direction has fraction at least $1-\varepsilon/2-O(K^{-4})$ before requiring the lead beyond $l$. If the lead is then lost but a true disagreement remains, the paths are still distinct at $K$. The total mass of this exception is $K^{-1+o(1)}$ or smaller by [FirstTie (2)](FirstTie.md), with the fixed progression costing a constant. Discarding cells with exceptional fraction over $\varepsilon/3$ costs $o(K^{-1/2})$ for this fixed $\varepsilon$. Thus
$$
 L_-(\varepsilon)\ge \exp\big(-4A^2/\rho-O(1+A)\big).
$$
Now $[\Phi^{-1}(1-t)]^2\sim 2\log(1/t)$ by the Gaussian tail estimate. Together with (1) this proves (2). The constants and the comparison errors are not uniform as $\varepsilon$ decreases.

## 5. A separate upper bound before linear depth

Fix $0<\varepsilon<1/2$. In fact for $l=o(K)$ and large $K$ there are constants $a,C>0$ depending on the tolerance and comparison bounds such that
$$
             \sqrt K\,M_{K,l}(\varepsilon)
                        \le C\exp(-a K/(l+1)).                     \tag{5}
$$
By (3) and AlternatingTags (3) a good prefix has $G_l=t_1-t_0\ge r\sqrt K$ for some fixed $r>0$ and no tie. The same estimates apply uniformly for $l$ up to a sufficiently small fraction of $K$, using stride $3^{8+t_i}$ with the fixed eight allowed even for $l<8$. Write $h=r\sqrt K$. For $l<h-1$ this is impossible.

Otherwise take $t=h/(2l)\le1$ for large $K$. Stop $G$ at its first zero to get $Z$. On fair input bits its next increment is either identically zero or equally likely to be $1$ and $-1$, since each parity is a fair bit determined by the next input bit. Thus
$$
 \Pr(Z_l\ge h)\le
 \frac{\sinh(t)(\cosh t)^l}{\sinh(th)}
 \ll t\exp(-3h^2/(8l)).
$$
Indeed the conditional expectation of the next $\sinh(tZ)$ is at most $\cosh(t)$ times the present one, $Z_0=1$, and $th\to\infty$. Multiply by $\sqrt K$, absorb the factor $O(K/l)$ by reducing the exponent, and allow the constant cost of the fixed progression. This proves (5).

The [finite check](check_cell_tail.py) verifies the stopped increment comparison, two stages of smoothing and optimal separation for discrete binomial kernels. It does not verify the analytic limit laws.
