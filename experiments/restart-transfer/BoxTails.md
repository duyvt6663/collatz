# A relative count for the two failure types inside the same box

**Conditional proof under [N5401](ReferenceSign.md).** Use its joint limit and inputs, especially [W2472 §§2–4](https://research-crafter.com/p/collatz/docs/W2472), for the coalescing system and its interval probabilities. The reference and the box stay fixed. A positive limit for either type of failure would force a signed excess of the same direction on a specific rare part of the box. The resulting upper-bound problem can be stated with two **unsigned** counts, with a comparison count measured in the very same octave. We have no proof of that upper bound.

## 1. Finite tests

Use the shortcut map and the octave $[2^K,2^{K+1})$, split into blocks of $L=2^{K-\lfloor K/2\rfloor}$ consecutive integers. Keep $A_I,H_I,B_I,g$ of N5401 at $s=5K$. Thus $g$ records first site $65536$ and the triple words in $B_I$ use date $5K+16$. Put
$$
 S_I=\{.49<A_I/L<.51,\quad .01<\sqrt K(A_I-H_I)/L<.02\}.
$$
Classify **each** $a\in I$ through $5K$ steps, including date zero. Choose one test $D_K(a)$ from the table.

| Type $D$ | Finite proxy $D_K(a)=1$ |
|---|---|
| Any failure | No visit to $\{1,2\}$ |
| Nontrivial cycle | No such visit and a repeated integer |
| Escape | No such visit and no repeated integer |

These types refer to eventual outcomes, with escape meaning convergence to infinity. A nonrepeating path of positive integers visits any finite set only finitely often. A repeat forces a cycle. This classification therefore covers all ways to avoid one.

Let $d=\nu(D)$ and $q=\nu(g)$ in the first-site law of W2369. One start in the selected eventual type implies $d>0$. Indeed take a failing unit in that type by stripping even factors and taking an odd step as needed. Double it until well above $65536$, then take its first site. That site has the same eventual type, remains prime to three and lies above $32768$ by the halving bound at entry. It has positive weight by W2369. Also $0<q<1$ and $q+d<1$ since the successful site $65536$ and a different successful eligible site both have positive mass. For example $40960=5\cdot 2^{13}$ is such a site.

Define
$$
 R_{K,I}=L^{-1}\#\{a\in I:g(a)=D_K(a)=0\},\qquad
 J_{K,I}=\sqrt K\, B_I/L .
$$
For $0<\delta<.49$ use the proportions among **all** blocks
$$
 F_K(\delta)=\Pr(S_I,\ R_{K,I}\le\delta),\qquad
 G_K(\delta)=\Pr(A_I/L\ge1-\delta).
$$
Write $F(\delta),G(\delta)$ for their limits as $K\to\infty$. These exist and $G(\delta)>0$. If $d=0$ then $F(\delta)=0$. If $d>0$ then
$$
 \boxed{\displaystyle
 \lim_{\delta\downarrow0}\frac{\log(F(\delta)/G(\delta))}
             {\sqrt{\ln(1/\delta)}}=
 2\sqrt 2\,[\Gamma(q)-\Gamma(q+d)]>0.}                              \tag{1}
$$
Here and below logarithms are natural. In particular a bounded ratio, or even a liminf of the displayed exponent at most zero, would exclude that type of failure. One can use only the first test to cover both. For all sufficiently small fixed $\delta$ we have
$$
 \lim_{K\to\infty}\Pr(S_I,\ R_{K,I}\le\delta,\ J_{K,I}>-.005)=0 .    \tag{2}
$$
Thus under a failure of that type, this particular tail of the box carries definite negative sign on asymptotically all its blocks. The signed sum there has negative normalized limit at most $-.005F(\delta)$. This statement does not assert a sign on every finite block.

## 2. Limits of the proxy and sign

Use the fields in [N5401 §2](ReferenceSign.md#2-the-local-value-and-its-derivative), with $b=1/2$ and Gaussian standard deviation one. Write $Z_f=Z_f(0)$ for the mass of the color $f$, $X_f$ for its scaled derivative. Write $c$ for the permanent failure bit. The joint limit of
$$
     (A_I/L,\sqrt K(A_I-H_I)/L,J_{K,I},R_{K,I})
$$
is $(Z_g,X_g,X_c,Z_{1-g-D})$. Indeed the extra bounded bit on the first sites can be added in the same moment argument. For replacing $D$ by $D_K$ only unscaled density error $o(1)$ is needed. The first-site date centered at $K/\mu$ is tight on scale $\sqrt K$ by W2421, $\mu=1-(\log_2 3)/2$, so the remaining time at $5K$ tends to infinity in probability. Truncate the site law to finitely many sites at arbitrarily small cost. From each, an eventual success or cycle is then recognized in time with probability tending to one. Escapes always pass the no-repeat test. Averaging the resulting marginal error over blocks proves the claim. This uses no rate of convergence for resolving the sites.

The boundary coordinates have no atoms by the arguments of N5401 §4, including the extra value coordinate since $0<1-q-d<1$. Hence the limits defining $F,G$ exist. If $d=0$ the extra coordinate is $1-Z_g$, forcing $F=0$. On the limiting event for $F$ one has $Z_{1-g-c}\le\delta$ because $D\le c$. Since $X_c=-X_g-X_{1-g-c}$, the Gaussian rearrangement bound of N5401 §5 gives
$$
 X_c\le-.01+2\sqrt{2\mu}\,\varphi(\Phi^{-1}(\delta))<-.005
$$
for all sufficiently small $\delta$, where $\Phi,\varphi$ are the standard normal distribution and density. The same strict inequality holds on the closure of the limiting selection. This proves (2). Uniform integrability of $J_{K,I}$ from N5401 gives the signed sum assertion with normalization $\sqrt K/2^K$ applied to the sum of $B_I$.

## 3. The selected tail costs only a constant factor

Let $N(r)$ be the number of distinct time-one terminals from a centered interval of length $r$ for the standard coalescing system, $P_z(r)=\mathbb E z^{N(r)}$, $0<z<1$. Put $r=2\sqrt{2\ln(1/\delta)}$. For $d>0$ we have
$$
             F(\delta)\asymp P_{q+d}(r),\qquad
             G(\delta)\asymp P_q(r) .                                \tag{3}
$$
The second assertion holds without the failure assumption. Constants may depend on the fixed masses.

**Lower bounds.** The Gaussian mass outside the interval is less than $\delta$ for large $r$. Requiring color $g$ everywhere inside proves the lower bound on $G$. For $F$ first realize the reference box in a fixed central interval $[-M,M]$ using only colors $g,D$. This event has probability bounded below independently of $r$. To see this, take the finite interval coloring of N5401 §5 that gives the interior point $(.50,.015)$. Choose $M$ large enough that arbitrary tails change the two integrals by less than one quarter the distance to the boundary. Leave tiny strips at the two color boundaries with the same error tolerance. Keep the four endpoints of the strips distinct in the Brownian system, an event of positive probability by disjoint tubes. Then no terminal on one prescribed color piece is shared with a piece of the opposite color. Assign the finitely many terminals of the whole central interval the required colors, using only $g,D$ even on the strips. Both colors have positive probability. This forces the box no matter how the outer region is colored.

Give this central system priority. Independently run **one** system on the union of both flanks in $[-r/2,r/2]$ outside the central interval. Requiring all its terminal labels to be $g$ or $D$ costs probability at least $P_{q+d}(r)$ by restriction from the whole interval. Merge the flank paths into the central paths on contact. All resulting labels inside the interval are still of the two allowed colors and the central labels have not changed. The priority construction has the correct law by the same Brownian consistency used in W2472 §3. Equivalently use finite grids containing the four strip endpoints and pass to dense sets, requiring the prescribed colors on all grid points of the central pieces. The central event has a uniform positive lower bound by restriction, and the label constraints persist by continuity of probability on decreasing events. This gives the lower bound on $F$.

**Upper bounds.** For $z=q+d$ or $q$, drop the box condition and consider the event that the Gaussian mass of colors outside the permitted set is at most $\delta$. By Jensen and W2472 (4), $P_z(r)\ge z^{1+r/\sqrt\pi}$. Fix $a>|\ln z|/\sqrt\pi+1$ and choose $C>8a$. Shrink the centered interval to length $r-C$. On the event in question the total length colored outside the permitted set there is at most
$$
       \sqrt{2\pi}\,\delta\,e^{(r-C)^2/8}
          =O_C(e^{-Cr/4}).
$$
Use W2472 §4's randomly shifted grid at spacing $s=e^{-ar}$. The probability this event holds but the grid hits an excluded color is $O_C(e^{-Cr/4}/s)$. The probability all grid colors are permitted is at most $P_z(r-C)+O(s+rs^2)$ by the expected discrepancy of grid and continuum terminal counts there. Both errors are $o(P_z(r))$. Finally $P_z(r-C)\le P_z(r)/P_z(C)$ by W2472 supermultiplicativity. This proves (3).

## 4. Strict comparison of the exponents

W2472 (6) gives $\Gamma(z)=\lim_{r\to\infty}-r^{-1}\ln P_z(r)$. The function $s\mapsto\Gamma(e^{-s})$ is nondecreasing and concave on $(0,\infty)$ by Hölder before passage to the limit. It is also unbounded. Here are details to justify strict inequality in (1).

For large fixed $s$ use the W2472 §3 grid of spacing $h=20\sqrt s$, with $n=\lfloor r/h\rfloor+1$ points. With independent Brownian driver suprema $M_i$ the number of grid terminals is at least
$$
        n-\sum_{i=1}^n(4+2M_i/h){\bf1}_{M_i\ge h/4}.
$$
Indeed good drivers with displacement below $h/4$ occupy disjoint corridors. Each discarded good driver must have collided with a still active bad driver, and a driver of supremum $M_i$ can reach at most $3+2M_i/h$ good corridors. The full interval has at least as many terminals as the grid. For $M\ge h/4$,
$$
       s(4+2M/h)\le72s M^2/h^2\le M^2/4 .
$$
Since $\Pr(M>x)\le4e^{-x^2/2}$, the mean of $\exp(s(4+2M/h){\bf1}_{M\ge h/4})$ tends to one by dominated convergence as $s\to\infty$. Independence gives $P_{e^{-s}}(r)\le e^{-sn/2}$ for all sufficiently large fixed $s$. Hence $\Gamma(e^{-s})\ge \sqrt s/40$ there. A nondecreasing concave function unbounded above cannot be constant on any nonempty open interval. Thus $\Gamma$ is strictly decreasing in $z$. Applying W2472 (6) to (3) proves (1).

The order of limits matters. Nothing here gives a small-$K$ threshold for observing a rare block, or permits setting $\delta$ to a prescribed function of $K$ in (1). The relative upper bound needed to exclude a failure remains open.

**Quantitative gap.** In fact $\mathbb E e^{M^2/4}\le 1+4\int_1^\infty u^{-2}\,du=5$ by the same supremum bound. Thus the grid argument yields $\Gamma(e^{-s})\ge\sqrt s/40$ for every $s\ge4$. Write $v=\ln(1/q)$ and $T_*=1600(1+v)^2$. By Jensen, $\Gamma(q)\le v/\sqrt\pi$, whereas $\Gamma(e^{-T_*})\ge 1+v$. Comparing successive secant slopes of the concave function above gives
$$
     \Gamma(q)-\Gamma(q+d)\ge\frac{\ln(1+d/q)}{1600(1+\ln(1/q))^2}.
$$

The [finite replay](check_box_tails.py) checks outcome classification on 8,184 paths including a mirror-rule cycle control, count identities on 7,776 synthetic blocks and the elementary grid charges. The limiting estimates are separate.
