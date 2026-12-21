# An upper bound through the whole second window

**For independent review under [N4611](https://research-crafter.com/p/collatz/map?step=N4611).** With the [shortcut map and first-entry notation](Fast.md), take $L=\log_2Y$ and $1\le H\le Y^{1/20000}$. Then
$$
 \#\{Y<x\le2Y:3\nmid x,\ \tau_H(x)\le3.17L\}
       \ll Y^{0.99365}L^3=O(Y^{0.9937}).
$$
In particular this bounds failures in the entire requested window $(1.98L,3.17L]$ for the class $535\bmod576$. It counts successful starts too. [The first part of that window](Boundary.md) has the stronger bound $O(Y^{0.79991015})$ through $1.99L$. The exponent $4/5$ remains out of reach for the whole window. In fact the [timed lower bound](Pressure.md) applied to **one** as target and the [early cap](Fast.md) already force more arrivals than that for $H\to\infty$, even using only successful starts.

This proof gives an explicit exponent. For related power savings in typical Collatz trajectories see [Inselmann, 2024](https://arxiv.org/abs/2402.03276). We need only elementary parity counting and the previously checked [upper inequality](Fast.md#proof-of-the-upper-bound).

## Multiplicity at first crossing

Put $R=Y^h$ for fixed $0<h<1$. Suppose $x$ first reaches a value $v\le R$ at time $t\le3.17L$. Since a step shrinks by at most a factor two, $R/2<v\le R$. Write $k$ for the number of odd inputs through step $t$, excluding the output. Factoring the odd updates gives
$$
 v = x\frac{3^k}{2^t}\prod_{\substack{0\le i<t\\T^i x\text{ odd}}}
      \left(1+\frac1{3T^i x}\right).
$$
The product lies between $1$ and $\exp(t/(3R))$. Thus for fixed $(v,t,k)$ the possible $x$ occupy an interval of length $O(YL/R)$, since if the set is nonempty $2^tv/3^k=O(Y)$. Summing over $t,k=O(L)$ gives **at most** $O(Y^{1-h}L^3)$ starts for each $v$. At $h=1$ use the initial $v=x$ with multiplicity one. We always charge directly back to $x$, so these factors never accumulate.

## Five chances for a fast drop

Use the six heights
$$
 (h_0,\ldots,h_5)=(1,\ .7180,\ .5059,\ .3479,\ .2318,\ .1478).
$$
For a counted path let $t_0=0$ and $t_i$ be the first crossing time of $Y^{h_i}$ for $i>0$. All these exist since $H<Y^{h_5}$ for large $Y$. For any $0\le i<5$ put $h=h_i$, $g=h_{i+1}$ and $n=\lfloor hL\rfloor$. Count paths with $d=t_{i+1}-t_i\le n$. If there are $k$ odd inputs in these $d$ steps, then
$$
 k\le (d-(h-g)L+1)/\alpha,\qquad \alpha=\log_2 3,
$$
by dropping the positive correction and using $T^{t_i}x>Y^h/2$.

Each length-$d$ parity word occupies at most one class modulo $2^d$. Indeed two realizations have final difference $3^k$ times their initial difference divided by $2^d$. Thus each word accounts for $O(Y^h 2^{-d})$ possible values at time $t_i$, since $d\le n$. Set $p=g/(\alpha h)<1/2$, $q=p/(1-p)$. Counting the words with the displayed odd budget by the binomial theorem bounds these values, summed over all possible durations, by
$$
 \ll Y^h q^{((h-g)L-1)/\alpha}
         \sum_{d=0}^{n}\left(\frac{1+q}{2q^{1/\alpha}}\right)^d
 \ll Y^{h\mathcal H(p)} .
$$
Here $\mathcal H(p)=-p\log_2 p-(1-p)\log_2(1-p)$. The ratio exceeds one since $(1+q)/2\ge\sqrt q>q^{1/\alpha}$, so we may use the last term with $n$ replaced by $hL$. This argument sums at the actual duration of the drop, allowing an immediate rebound.

After the multiplicity bound the saving in the exponent is $h(1-\mathcal H(p))$. The second derivative of $1-\mathcal H$ is at least $4/\ln2$ and its minimum is zero at $1/2$. Hence on **each** of the five transitions,
$$
 h(1-\mathcal H(p))\ge\frac{h(1-2p)^2}{2\ln2}
   >\frac{h(1-2g/(1.5849h))^2}{1.388}>0.00635 .
$$

## When none of the drops is fast

Now $t_5>(h_0+\cdots+h_4)L=2.8036L$. The remaining deadline is less than $0.3664L$. For $h=h_5$, count the possible $v=T^{t_5}x$ by (2) of [Fast](Fast.md#proof-of-the-upper-bound) with scale $Y^h$. These $v$ are prime to three, since that property persists at every step. For clarity, the cited proof includes all odd starts up to twice the scale above $H$. To allow an even $v=2^b a$, apply the odd bound to $a$ at scale $Y^h/2^b$ with deadline $0.3664L-b$ when $a>H$. The bounds sum with geometric ratio $2^{-(0.2+0.303)}$. If $a\le H$, the crude $O(HL)$ possibilities suffice.

Multiplying by the first-crossing multiplicity gives
$$
 \ll L^3 Y^{1-h+0.2h+0.8/20000+0.303\cdot0.3664}
   =L^3 Y^{1-0.0071808}
$$
for the main term, with a smaller contribution $O(L^4Y^{1-h+1/20000})$ from small odd parts. This finishes the six cases. [Exact arithmetic checks](check_crossings.py) cover the constants and small parity examples. The asymptotic proof is written.
