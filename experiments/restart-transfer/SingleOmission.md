# A single fixed omission already reproduces the lower bound

**Conditional control for independent review.** Use [N3184](https://research-crafter.com/p/collatz/map?step=N3184), the rotation estimate (1) in [W2076](https://research-crafter.com/p/collatz/docs/W2076) §§2–6 and the local estimates (6),(7) of [FixedGapTriples](FixedGapTriples.md#3-paying-for-labels-at-a-short-cut) with their inputs. We give a short route from these estimates to a sibling lower for binary labels invariant outside a fixed finite set. This part needs no Gaussian comparison.

Write $T(2x)=x$, $T(2x+1)=3x+2$, $\alpha=\log_2 3$, $\mu=1-\alpha/2$, $R u=\{u+\alpha\}$. Fix a binary label $f$ on the positive integers such that $f(x)=f(Tx)$ for all sufficiently large $x$. Put
$$
 F_j(u)=f(\lfloor2^{j+u}\rfloor),\qquad F(y)=f(\lfloor2^y\rfloor),\qquad 0\le u<1 .
$$
Assume that on every sufficiently high octave, each bit occupies at least a fixed positive fraction in $du$. Use $J=2^n$, $b=n$. Then
$$
 M_f=\int_b^J |f(3\lfloor2^y\rfloor+2)-F(y)|\,\frac{dy}{\sqrt y}
                      \gg_f \ln\ln J.                                      \tag{1}
$$

## 1. Why the local inputs still apply

The W2076 input only concerns averaging $F_j$ over $P\ge j^{1203}$ rotations in $L^2$. In §§2–4 the cutoff on octave $q+O(\ln q)$ uses $O(\ln q)$ updates. The §5 mask estimate on unit $l'\ge H_q$ uses at most $\lfloor(l'-q-1)/2\rfloor+q/4$ updates and bounded changes in starting height. All these paths stay above the finite exceptional set by halving for large $q$. The minimum occupied frequency octave in §6 tends to infinity, and its estimate (9) on the final shell uses only a quarter of the available height. Thus the same proof gives
$$
  \left\|P^{-1}\sum_{i<P} F_j\circ R^i-\int F_j\right\|_2=o(1).          \tag{2}
$$
Here and below sums over $i<P$ start at zero.

Use the quantities $S_k,R_k,Q_m$ of FixedGapTriples §3 for $f$. In its (6) only [N4463](https://research-crafter.com/p/collatz/map?step=N4463) §2 (2) for the variance is needed. The individual-failure implication of N4463 §1 is unused. The former estimate uses short comparisons on growing octaves. In its §§2–6 the main cuts have length at most $m/(200\mu)$ on levels at least $m$, with the projected levels at least $m/2$. The progression comparisons and alignment tests use a small fraction of the available height. All use equality of labels along these initial cuts only, the deadline changes cost zero, and the first tapered band goes to infinity as well. Thus (6),(7) apply without changes. We can sum (6) over any fixed-ratio geometric mesh of $m$ in $[b,J]$ by bounded overlap, using $S_k\ll k^{-1/2}$ from N3330 and $R_k\le1$ for the end bands.

## 2. One comparison between random octaves

Take a sufficiently small fixed $\delta>0$ and $\lambda=1+2\delta$. Independently draw integers $j,k$ uniformly in
$$
      [m,(1+\delta)m),\qquad [\lambda m,(1+\delta)\lambda m).
$$
For a fixed integer $0\le i<\sqrt m$ let $d=k-j$ and
$$
      s=\lfloor d/(2\mu)\rfloor+i,\qquad h=\lfloor d+\alpha s\rfloor .
$$
Then $d\asymp_\delta m$, $0\le s\le h\le\delta_0 m$ for the cut of (7) and large $m$, and $|s-h/2|\ll\sqrt m$. We claim
$$
      \mathbb E_{j,k}\| F_k-F_j\circ R^s\|_1\ll_\delta Q_m/\sqrt m.     \tag{3}
$$

First compare $F_k(u)$ with $F(k+u-h+\alpha s)$. Write $2^{k+u}=2^h z+a+w$, $0\le a<2^h$ integral, $0\le w<1$. By invariance above the finite set the labels to compare are on
$$
       3^{K_h(a)}z+c_a,\qquad
       3^s z+\lfloor3^s(a+w)/2^h\rfloor ,
$$
where $K_h$ counts odd departures in $h$ steps and $c_a=T^h a$ with $T(0)=0$. Both offsets obey (7). For fixed $d,i,a,w$ the forms are fixed as $k$ varies. The weight $du$ is bounded by $C2^{-h}dw/z$ on each such piece. Therefore (7) bounds the sum of the comparison costs over eligible $k$, divided by $m$, by
$$
 \ll 2^{-h}\sum_a (1+|K_h(a)-s|/\sqrt m) Q_m/\sqrt m
       \ll Q_m/\sqrt m ,
$$
using the fair binomial count. There are $O(m)$ different $d$ and $\gg_\delta m^2$ possible pairs, giving the desired averaged estimate for this comparison. Real mesh points can be rounded down in $Q_m$ and the cut estimates, with $\delta$ chosen with slack.

The new height is $j+u+\{d+\alpha s\}$, equal to $j+R^s u$ or to that height plus one. The unit shift costs $O(m^{-1/2})$ in $L^1$ by the sibling estimate, since $f(2z)=f(z)$ and $f(2z+1)=f(3z+2)$ on these octaves. This proves (3).

## 3. The accumulated cost

Start at mesh point $B$ and use $m=B,\lambda B,\ldots$ through the first $m\ge B^{2410}$, including the comparison from that $m$ to $\lambda m$. Draw one independent index per band, shared by consecutive comparisons. In (3) use $i=0$ except on the last comparison. There average $i$ uniformly over $0\le i<P=\lfloor\sqrt m\rfloor$. The sum of the exponents is $s_*+i$ with $s_*$ independent of $i$. By the triangle inequality and invariance of Lebesgue measure under rotation, for the first and last indices $r,l$,
$$
   \mathbb E\|F_l-F_r\circ R^{s_*+i}\|_1
        \ll_\delta \sum_m Q_m/\sqrt m .
$$
For every choice of indices, $P\ge r^{1203}$ eventually. By (2) and the two mass bounds, even the average over $i$ of $\int F_l(1-F_r\circ R^{s_*+i})$ is bounded below by a positive constant. Hence each such group of comparisons costs at least a fixed positive amount. Starting at $B=b$, restart at $\lambda m$ after the final comparison of each group. Each new $B$ is at most $\lambda^2 B^{2410}$. There are $\gg\ln\ln J$ complete groups before $J$. Summing (6) gives (1).

## 4. One fixed change to the map

Take $v=(4^a-1)/3$ for a fixed $a\ge2$ prime to three. Then $v$ is odd, $3\nmid v$ since $4^a\equiv1+3a\pmod9$, and $T(v)=2^{2a-1}$. Change just $T(v)$ to $v$ and call the map $T_v$. Let $f$ be the indicator of never hitting one for $T_v$. Equivalently it is the original failure bit with the additional misses given by genuine successes whose path goes through $v$. Thus every zero really reaches one, and $f$ is the greatest binary solution to $f=f\circ T_v$, $f(1)=0$. For the original map it fails invariance at exactly $v$, since $f(T(v))=0$.

Both mass bounds hold. For $v>5$ apply the **strict** arrivals in N3184 §1 at $v$ and separately at $5$. For each target $t$ this gives $\gg 2^j/t$ odd starts in $(2^j/4,2^j]$ with all earlier states above $t$. Double each into $[2^j,2^{j+1})$ by the least required power of two. Oddness preserves distinctness and the prefix still stays above $t$. The first family reaches $v$. The second cannot encounter $v$ before $5$, because the ordinary orbit of $v$ immediately enters the powers of two and never visits $5$. From $5$ it reaches one via powers of two. For $v=5$ itself use strict arrivals at $8$ for the second family, avoiding $5$ before that arrival by strictness. This gives masses $\gg 1/v$ and $\gg 1$ respectively, with absolute constants once the octave is sufficiently high for the fixed $v$.

The lower from §3 uses the product of the two masses, with all comparison constants absolute. Thus
$$
  \liminf_{n\to\infty} M_f/(\ln\ln J)\gg 1/v
$$
with an absolute implied constant. In particular no upper on this normalized lower limit by
$$
        C\sum_{x\ge1} w(x) |f(x)-f(Tx)|
$$
holds uniformly for these labels with a nonnegative weight $w(x)=o(1/x)$ and a fixed $C$. The sum equals $w(v)$.

Consequently (1) holds for one **fixed** omitted integer across all windows, even with $1/v$ arbitrarily small. The proof of [CutTransfer](CutTransfer.md) works here too, since the label is unchanged through all short cuts above the fixed exception and §1 supplies its local prices. Thus the alternating-triple lower and direct reverse conclusions follow. For every fixed positive gap parameter the same obstruction to weights $o(1/x)$ holds for the alternating mass divided by $\ln\ln J$, by the positive constant $H(\nu)-H(2\nu)/2$. The direct joins and translations occur high above $v$, so their label transfers are unchanged. These comparisons do not establish existence of any true permanent miss. They specify a limitation on a proposed upper argument that uses only high-state invariance, actual success of zeros and the maximality property for a map with the same high-state transitions. Exact invariance at **every** input for the original $T$ remains available to such an argument.

## 5. The same control with a long cycle and a small relative change

One can have an arbitrarily large cycle minimum, arbitrarily many strict local minima on the new cycle and an arbitrarily small **relative** change in the map, all at once. Fix $0<\varepsilon<1/4$. Write $p_i=\lceil\alpha i\rceil$ and $a_i=p_i-p_{i-1}\in\{1,2\}$ for $i\ge1$. By irrational rotation choose $q$ arbitrarily large with
$$
       3/2-\varepsilon/2<2^{p_q}/3^q<3/2.
$$
Starting at $w_0=v$, prescribe the successive odd inverse steps
$$
       w_i=(2^{a_i}w_{i-1}-1)/3,\qquad
       3^i w_i=2^{p_i}v-\sum_{l=1}^i 3^{l-1}2^{p_i-p_l}.
$$
Integrality at $q$ selects one residue of $v$ modulo $3^q$, prime to three by the term $l=1$. It implies integrality for all earlier $i$ by reduction modulo $3^i$. This residue is attained by arbitrarily large $v=(4^a-1)/3$ as in §4. Indeed $4$ has order $3^q$ modulo $3^{q+1}$ and so runs through all classes congruent to one modulo three. The order follows by cubing successively from $4=1+3$, since cubing increases the exact positive exponent of three in $4^{3^i}-1$ by one.

For fixed $q$ and large such $v$, every $w_i$ with $1\le i\le q$ is odd and larger than $v$, since $w_i/v\to2^{p_i}/3^i>1$. The shortcut sends $w_i$ to $w_{i-1}$ in $a_i$ steps, through $2w_{i-1}$ if $a_i=2$. This is a first arrival at $v$ from $w_q$, so all points up to and including $v$ are distinct by determinism.

Change only the outgoing step at $v$, now sending it to $w_q$. Its size differs from $T(v)$ by less than $\varepsilon v$ for large $v$. The new cycle has length $p_q+1$ and minimum $v$. Every intermediate $2w_{i-1}$ is a strict local maximum. Hence there are at least $p_q-q$ strict local minima as well, by counting changes of sign around the cycle. The new permanent label is exactly that of §4. For every fixed finite list of genuine ordinary successes we can ensure that all still succeed, by taking $v$ above the maximum of their paths up to one. The least point on the cycle need not be the least input feeding into it.

## 6. Even the reciprocal defect weight is too small

Here the choice of omitted input changes. Let $k$ grow through odd integers, and set
$$
      z=2^k-1,\qquad v=3^k-1,\qquad \theta=\log_3 2.
$$
Use the greatest failure label $f_v$ for the map with $v$ absorbing. It equals the true failure indicator or the indicator of visiting $v$ before one, in the inclusive sense. No decision about whether $v$ reaches one is needed. In particular the defect $|f_v(x)-f_v(Tx)|$ vanishes off $v$ and is at most one there.

The ordinary first $k$ steps from $z$ have states $3^i2^{k-i}-1$ for $0\le i\le k$. Thus they end at $v$ without hitting one. Since $3\nmid z$, strict arrivals at $z$ as above give mass $\gg 1/z$ of the failure label on all sufficiently large octaves. If such an arrival already visited $v$, it still counts. For the success label choose a target from $5,32$ that the ordinary orbit of $v$ does not visit. Such a target exists since after either of these targets the other cannot be visited. For $v>32$, strict arrivals there avoid $v$ both before and after the arrival. They give mass $\gg1$.

Consequently, with absolute implied constants,
$$
      \liminf_{n\to\infty} M_{f_v}/(\ln\ln J)\gg 1/z\gg v^{-\theta}.
$$
This excludes every uniform upper of the form in §4 with $w(x)=o(x^{-\theta})$, including $w(x)=1/x$. The pair comparison gives the same obstruction for fixed-gap alternating mass. All limits in $n$ are taken with $v$ fixed.

The impossibility even holds if the upper is only asserted for labels with **exactly one** defect. If every ordinary input succeeds, the examples just given have exactly one. If a permanent failure exists, choose an odd departure on its orbit. Its successor is prime to three, so N3184 gives the true failure bit positive mass on every sufficiently large octave. The absorbing examples of §4 include all of those failures and retain their absolute success mass. Their normalized lower limit is then bounded below independently of $v$, and they have exactly one defect.

### Preserving every residue modulo a fixed integer

For any fixed modulus $D$ one can retain the exponent $\theta$ while changing only one **odd** transition, preserving $T$ modulo $D$ everywhere and making the relative change arbitrarily small. Here the inserted cycle has one local minimum. See the [integer checks](check_prescribed_triples.py).

Write $D\mid 2^r3^s d$ with $r,s\ge1$ and $\gcd(d,6)=1$. Take $P\ge1$ with $2^P\equiv1\pmod d$. By irrationality of $\log_2(3/2)/P$, choose arbitrarily large $k$ and a multiple $L$ of $P$ so $2^L(2/3)^k$ lies as close as desired to $3/2$ from below. In particular $L\ge r$. Choose a positive even $A\le 2^{r+1}3^s d$ by the Chinese remainder theorem so that
$$
 (A/2)3^{k+1}\equiv1\pmod{2^r},\qquad
 A2^k\equiv1-2^{-L}\pmod{3^s},\qquad
 A\equiv0\pmod d .
$$
Put $z=A2^k-1$, $v=A3^k-1$ and change only $T(v)$ to $2^L z$. Indeed $T(v)=(A/2)3^{k+1}-1$ and $2^L z$ agree modulo $2^r$, $3^s$ and $d$, with common residues $0,-1,-1$ respectively. Also $3\nmid z$. The ratio $2^L z/v$ differs from $2^L(2/3)^k$ by $o(1)$.

The new transition leads through $L$ halvings to $z$, then through $k$ odd steps to $v$. Thus the new greatest failure label is the same as for absorbing $v$. The preceding proof applies since $z\asymp_D v^\theta$, with $r,s,d$ chosen from $D$. In particular neither preservation of a fixed modulus nor an arbitrarily small relative error restores a uniform upper with reciprocal defect weight.
