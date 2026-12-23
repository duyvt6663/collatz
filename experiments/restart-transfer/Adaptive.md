# One prescribed gap in every dyadic band

**Conditional corollary of [FixedGapTriples](FixedGapTriples.md).** Use its permanent-label hypotheses and notation $F,\alpha,\mu,J,b,M,H$. We use the positivity argument of [W2350 §2](https://research-crafter.com/p/collatz/docs/W2350) for alternating triples. Here the three-variable determinant follows from the **pair** transfer by antisymmetry. The test counts the two orientations together.

Let $m$ run over powers of two with $8b\le m\le J/8$. For $s\ge0$ put $d=\lfloor s\sqrt m\rfloor$ and
$$
 T_m(s)=\frac1m\int_m^{2m}
 {\bf1}_{F(y)=F(y+2\alpha d)\ne F(y+\alpha d)}\,dy .
$$
For any fixed $0<a<A<\infty$, under one permanent failure,
$$
                   \sum_m\inf_{a\le s\le A}T_m(s)\gg_{a,A} M .       \tag{1}
$$
Thus a single integer gap in $[a\sqrt m,A\sqrt m]$ may be chosen separately on every band, even after seeing the outcomes.

## A reference range

For fixed $h>0$ use $d=\lfloor h\sqrt y\rfloor$ inside the alternating test. Its integral over $[b,J]$ in $dy/y$, divided by $M$, tends to $H(h)-H(2h)/2>0$ by the fixed-gap calculation. The omitted end bands cost $O(1)$ before normalization. Integrate over $1\le h\le2$ and use Fatou's lemma. At each $y\in[m,2m)$ substitute $s=h\sqrt{y/m}$, so $dh\le ds$ and the floor is unchanged. This gives
$$
             \sum_m\sup_{1\le s\le 3}T_m(s)\gg M .                   \tag{2}
$$

## From the pair transfer to an ordered integral

Fix a sufficiently small $\delta>0$. Use [W2229 §3 (3)](https://research-crafter.com/p/collatz/docs/W2229) at $q=m$ on $I_m=[m,2m)$, before averaging in $q$, as an **additional** assumption beyond [FixedGapTriples §2](FixedGapTriples.md#2-exact-additional-comparison-needed-for-1). Explicitly, $A_m(x)$ and $B_m(x)$ integrate
$|F(y+\alpha\lfloor x\sqrt m\rfloor)-F(y)|$ in $dy/m$ on $I_m$ and $I_m-\mu\delta m$ respectively. Extend $B_m$ oddly to the line. The input needed at this stage is
$$
 \sum_m\left|A_m(s)-(K_\delta*B_m)(s)\right|=o(M)
 \quad\text{for each fixed }s\ge0,\qquad
 K_\delta(t)=(\pi\delta)^{-1/2}e^{-t^2/\delta}.
$$
This is the whole-band instance of that transfer. The interval stays inside $[m/2,3m]$ and uses the same cut $33\lfloor\delta m/33\rfloor$ throughout.

Set
$$
 W_m=m^{-1/2}\left(1+\int_{m/2}^{3m}|F(y+\alpha)-F(y)|\,dy\right).
$$
By FixedGapTriples (4), $\sum_m W_m\ll M+1$. Telescoping unit shifts gives
$B_m(x)\ll(1+x)W_m$ for $x\ge0$, using the trivial bound one for $x\ge\sqrt m/(2\alpha)$. For $s,t$ in a fixed compact interval the same telescope gives
$|A_m(s)-A_m(t)|\ll (|s-t|+m^{-1/2})W_m$, while the convolution has derivative $O(W_m)$ there. Hence the transfer error still sums to $o(M)$ with a compact supremum **inside** the sum, by a finite mesh followed by refinement.

For $z\in\mathbb R^3$ write
$$
 D_m(z)=B_m(z_2-z_1)+B_m(z_3-z_2)-B_m(z_3-z_1).
$$
For $z_1<z_2<z_3$ put $u=z_2-z_1$, $v=z_3-z_2$. The triangle inequality gives
$$
                 D_m(z)\ge -C(1+u+v)/\sqrt m .                      \tag{3}
$$
Indeed translating the second interval by $\alpha\lfloor u\sqrt m\rfloor$ costs $O(u/\sqrt m)$. The two floors add to within one of $\lfloor(u+v)\sqrt m\rfloor$. That unit shift costs $O(m^{-1/2})$ by N3330 on whole levels of the translated interval, all at height at least $m/2$. In particular, the integer starts for that shift are $Z,3Z+r$ for $r=0,1,2$.

For $x=(0,s,2s)$ define
$$
 g(t)=\sqrt{2/(\pi\delta)}\,e^{-2t^2/\delta},\qquad
 p_s(z)=\det[g(z_j-x_i)]_{1\le i,j\le3}.
$$
Twice the alternating indicator equals the sum of the consecutive disagreements minus the outer disagreement. Translating the second pair and allowing one unit for the outer floor therefore gives $2T_m(s)=2A_m(s)-A_m(2s)+O(m^{-1/2})$ on compact ranges. After the transfer the right side is the mean of $D_m$ at three independent Gaussian coordinates centered at $x$ with variance $\delta/4$, since each difference has density $K_\delta$ about its mean. Oddness makes $D_m$ alternating under permutations. Sorting the three integration variables gives exactly the density factor $p_s$. It is strictly positive on $z_1<z_2<z_3$ for $s>0$, since removing positive row and column factors leaves the Vandermonde determinant in $e^{4s z_j/\delta}$. By (3) we may replace $D_m$ by its positive part at total cost $O(\sum_m m^{-1/2})$. Hence on every compact $I\subset(0,\infty)$,
$$
 \sum_m\sup_{s\in I}\left|2T_m(s)-
       \int_{z_1<z_2<z_3} p_s(z)[D_m(z)]_+\,dz\right|=o(M).          \tag{4}
$$

## Comparison

For $s\in[1,3]$ the determinants are bounded by $C e^{-c|z|^2}$, and $|D_m(z)|\ll(1+|z|)W_m$. Restrict the reference integrals to $|z|\le R$ and both gaps at least $\epsilon$. By first increasing $R$ and then decreasing $\epsilon>0$ we lose an arbitrarily small multiple of $M$ in sum, uniformly over the reference choices. By (2) and (4) the restricted reference suprema still sum to $\gg M$. On this compact region each $p_s$ for $s\in[a,A]$ dominates a fixed positive multiple of every reference density, by continuity and positivity. Integrate against the same nonnegative $[D_m]_+$ and apply (4) again. This proves (1).

## Return to the integer test

For any choices of the band gaps $d_m$ in that range, let $P_j$ count the fraction of all starts on octave $j$ that are good positives in [FixedGapTriples §1](FixedGapTriples.md#1-a-consequence-of-the-pair-curve), now using $G=d_m$ on $m\le j<2m$. The same charging argument with a constant translation on the band costs $O(m^{-1/2})$ at its ends. The simultaneous comparison costs $O((\ln m)^{-2})$ per band, uniformly for the chosen gap, even with different selected ternary classes. Summing these errors in (1) gives
$$
                \sum_m\frac1m\sum_{j=m}^{2m-1}P_j\gg_{a,A} M .
$$
This permits one chosen gap per band, with no requirement that the good starts work for several gaps simultaneously.
