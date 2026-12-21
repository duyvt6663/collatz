# An interval of successes with failed images throughout

**Conditional written reduction under [N4953](TileChoice.md), for independent review.** This combines the [affine family estimate](AffineFamilies.md) with the [power runs argument](PowerRuns.md). Use precisely the permanent-branch inputs there, in particular Solver 4's [N4463, sections 1–2](https://research-crafter.com/p/collatz/map?step=N4463), [N3169](https://research-crafter.com/p/collatz/map?step=N3169) and [N3330](https://research-crafter.com/p/collatz/map?step=N3330). No numerical sizes are certified for the small fixed constants.

## Result

Use $m\le j<2m$, $m$ dyadic, and N4953's integer
$$
    X=(1+3^{h/2}a)/2^p,\quad u=1+2^h a,\quad
    h=2\lfloor\beta j/2\rfloor,\quad G=p+1=1+\lfloor\nu\sqrt j\rfloor .
$$
Take the same small constants as in the power runs proof. Fix a sufficiently small constant $\delta>0$ **after** those choices. Set $r=\lfloor\delta\sqrt m\rfloor$. With $c$ the permanent failure indicator, impose the following test simultaneously for **every** integer $0\le i\le r$ and every pair of integers $|e|,|b|\le2^r$:
$$
 \boxed{\qquad c(3^i(X+e)+b)=0,\qquad
        c(3^{G+i}(X+e)+b)=1 .\qquad}                                 \tag{1}
$$
This includes all integer neighbors of each indicated center, even integers lying outside the input progression. In particular every $X+e$ in the interval reaches one while every $3^G(X+e)-1$ fails.

Let $P_j^{\rm box}$ be the average over N4953 tiles of the proportion in the selected class satisfying (1). The ternary class of $u$ can still be chosen to minimize this proportion **separately per tile**. Then
$$
       \text{one permanent failure}\quad\Longrightarrow\quad
                     \sum_{j\gg1} P_j^{\rm box}/j=\infty .            \tag{2}
$$
One may retain the bounded number of changes in [PowerRuns](PowerRuns.md) as well. In particular the pattern in (1) must exist with unbounded $r$. The main open estimate is a summable upper on these remaining proportions. This argument proves a comparison with the signed score. It does not show that most switches belong to such boxes on each level.

## A common error estimate for many affine starts

Take either $W=V_0=X$ or $W=V_G=3^G X$ in the notation of the runs proof. Include $W$ itself in a family
$$
         3^{a_i} W+b_i,\qquad 0\le a_i\le A,\quad |b_i|\le2^D
$$
of $N$ positive starts with integral coefficients. Put $R=1+\log_2 N$ and $L=1+A+\sqrt{(D+R)R}$. Below use $D\ge1$ and $D+R+A=O(\sqrt m)$ with an absolute implicit constant. Let $D_j^{\rm fam}$ be the probability of **any** disagreement of labels in the family, with the selected class and tile averaging as in the runs proof.

For an upper bound $L_0$ on $L$ throughout the band we have, in the notation and windows of [PowerRuns (5)](PowerRuns.md),
$$
 \sum_{j\text{ in band and window}}\frac{\lambda_j}{\sqrt j}D_j^{\rm fam}
    \ll L_0 \sum_{\substack{m/2\le k<2m\\k<J}}
      \lambda_k\left(\frac{S_k}{\sqrt k}+\frac{R_k}k\right)+O(m^{-3}).  \tag{3}
$$
The family may vary with $j$ and even the tile, provided it is fixed for all the inputs of that tile. It need not be chosen independently of the labels.

### One representative of each remaining affine form

Work in the uniform low-bit experiment on $W$ through $t=\lfloor\kappa m\rfloor$ steps as in the runs proof. Keep one representative of each distinct pair consisting of its adjusted count and value. At time $s$ write $M_s$ for this number. If $M_s=1$ all labels agree. For $s\ge s_0=\lceil C(D+R)\rceil$ the [family estimate (1)](AffineFamilies.md) gives
$$
        \mathbb E[M_s\mathbf1_{M_s>1}]\le 2\mathbb E(M_s-1)
                          \ll L/\sqrt s.                              \tag{4}
$$
We need uniform control over **where** the surviving counts lie. Write $\mathcal I$ for the chosen representatives at time $t$ if there are at least two forms then, and the empty set otherwise. Write $l_i=a_i+K_t(3^{a_i}W+b_i)$. We claim
$$
       \mathbb E\sum_{i\in\mathcal I}|l_i-t/2|^2\ll L\sqrt t .          \tag{5}
$$
Over the first $s_0$ steps and including the initial exponent, the contribution is at most $(s_0+A)^2\mathbb E|\mathcal I|\ll L\sqrt t$, since $s_0+A=O(\sqrt t)$ with constants allowed to depend on $\kappa$.

Over each next block $[s,\min(2s,t))$, starting at $s_0$ and doubling, let $Z_i$ denote its odd count minus half the block length. At time $s$ distinct terminal representatives descend from distinct forms. Representatives of a common form at $s$ have exactly the same block increment. Thus, for the fourth powers, the sum over $\mathcal I$ is bounded by the sum over all forms present at $s$ if $M_s>1$. Given the prefix each such form has fair future bits, hence conditional fourth moment $O(s^2)$. Cauchy–Schwarz and (4) give
$$
 \mathbb E\sum_{i\in\mathcal I}Z_i^2
 \le\left(\mathbb E|\mathcal I|\ \mathbb E\sum_{i\in\mathcal I}Z_i^4\right)^{1/2}
 \ll Ls^{3/4}t^{-1/4}.
$$
Sum the square roots of these estimates by the triangle inequality for the norm $(\mathbb E\sum_{i\in\mathcal I}|\cdot|^2)^{1/2}$. The geometric sum proves (5).

### Predict the whole family with one bit

Use the scaled interval $I$ belonging to $W$ and $p_l=\operatorname{avg}_{2^{-t}3^lI}c$ of the runs proof. The actual $t$ low bits differ from uniform by exponentially little. On fixing a word, each chosen representative has conditional mean $p_{l_i}+O(m^{-7})$ by the very same N3169 argument. Its output stride is the base stride times $3^{l_i}$, with any extra translation bounded by $O(2^{t+2}3^{G+A}2^D)$. All translations have exponentially small relative cost. Representatives are determined by the word. The $O(m^{-7})$ error is multiplied by the **expected** number (4), since we sum only when there is more than one form. The exponentially small change of word probabilities is harmless even multiplied by $N=2^{O(\sqrt m)}$.

Predict all representatives by the same independent bit of mean $p_{\lfloor t/2\rfloor}$. Any label disagreement forces at least one error. The coefficient of the variance term $2p_{\lfloor t/2\rfloor}(1-p_{\lfloor t/2\rfloor})$ is $O(L/\sqrt t)$, from (4). In telescoping each $p_{l_i}-p_{\lfloor t/2\rfloor}$, the expected number of crossings of edge $(l,l+1)$ is bounded, by (4) and (5), by
$$
      O\left(\frac{L_0}{\sqrt t}
               \min\left(1,\frac{t}{1+(l-t/2)^2}\right)\right).
$$
This is one envelope for all the choices and has mass $O(L_0)$. Outside $|l-t/2|\le t/20$ the one-arm binomial tails summed over all $N$ arms give an exponentially small bound. Now apply the two charges of [PowerRuns §2](PowerRuns.md#charging-the-two-costs). The scaled intervals are the same, the exponent shifts use the same two rules $0,G$, and the common crossing envelope permits summation over levels before summation over $l$. This proves (3).

## Enforcing the boxes

For $W=X$ use the starts $3^i W+3^i e+b$ in (1), and for $W=3^G X$ use $3^i W+3^{G+i}e+b$. Each includes its center. For both, $R=O(r+1)$, $A\le r$ and $D=O(G+r+1)$. Thus
$$
 L_0\ll 1+r+\sqrt{(G+r+1)(r+1)},\qquad
 \frac{L_0}{\min_{m\le j<2m}G}
      \ll \delta/\nu+\sqrt{\delta/\nu}+o(1)
$$
using the maximum $G$ in the first bound. In an original positive pair, $c(X)=0$ and $c(3^G X-1)=1$, so any violation of (1) requires a disagreement in at least one family.

As in [PowerRuns §3](PowerRuns.md#3-imposing-all-nearby-labels), divide (3) by the band's minimum $G$, sum the dyadic bands with bounded overlap and use the taper below $B$. The loss in the weighted score is
$$
       O(\delta/\nu+\sqrt{\delta/\nu}+o(1))(S+R_{\rm var})+o(1)
$$
where $R_{\rm var}$ denotes N4463's window variance score. By (2) of the runs proof choose $\delta$ sufficiently small that this uses at most $Q/4+o(1)$. Together with the two $Q/4$ allowances in that proof it leaves at least $Q/4-o(1)$ in the score of the retained set, even when also imposing the bounded change count. Convergence of the series in (2) would make that score vanish, which contradicts N4463 in the presence of any failure.

### An additional shared shift

For any fixed $0<\varepsilon<1$, it is even possible to impose the two boxes around $\lfloor X+s\rfloor$ and $\lfloor3^G(X+s)\rfloor$ for the **same** set of real shifts $s$ of relative measure at least $1-\varepsilon$ in $[-2^{\lfloor\gamma m\rfloor},2^{\lfloor\gamma m\rfloor})$, with $\gamma>0$ sufficiently small. Precisely, replace $X+e$ in both tests (1) by $X+s+e$ and take floors of both arguments of $c$. The unshifted conditions are kept.

For fixed $s$ first compare the shifted centers to the original two by the anchor estimate of [ThickRuns](ThickRuns.md), at cost $O(\sqrt\gamma/\nu+o(1))$ times the same scores. Then apply (3) with each shifted center serving as $W$. The real interval used for the predictor is still the original $I$, since the translation $O(3^G 2^{\gamma m})$ is exponentially smaller than the interval length. The floor after multiplication by $3^i$ contributes an additional fixed offset between 0 and $3^i-1$ beyond the multiplication of the already floored center, so the bounds on $A,D,R$ are unchanged up to absolute factors. Average over $s$ and divide by $\varepsilon$ to pay for the centers failing the measure requirement. Choose $\gamma,\delta$ small enough to reserve this additional cost in the same absorption argument. This proves the extension.
