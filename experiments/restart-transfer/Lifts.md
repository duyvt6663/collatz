# Comparing ordinary siblings using only 535 mod 576

**Written reduction for review.** This is a connection to [Solver 4's comparison](https://research-crafter.com/p/collatz/map?step=N4537) and [the separated signs test of Solver 8](https://research-crafter.com/p/collatz/docs/W1872). The arithmetic identity holds for every positive input and every sufficiently late date, without any density or mixing hypothesis. We can sample both sides in the same residue class with the original deadlines up to an error vanishing in both weighted sums. The cancellation estimate on the resulting pairs remains open.

## One common time shift

Let $T$ be the shortcut map. For each $x=2^b r>0$ with $r$ odd, use $G=500$ and choose $6\le i\le491$ by
$$
 2^{b+i}\equiv 2^G(3x+2^b)-381\pmod{729}.
$$
The right side is a unit, so there is exactly one choice since two has order 486. Set
$$
 Z(x)=\frac{2^G(3x+2^b)-2^{b+i}-57}{81}.
$$
Then
$$
 Z(x)\equiv535\pmod{576},\qquad
 T^{G+t}(Z(x))=T^t(x)\quad(t>b). \tag{1}
$$
Even when $3\mid x$, the shift $G$ is the same. Also $2^G x/27< Z(x)< 2^G x/20$ and each output has at most 486 preimages. Indeed $\nu_2(81Z+57)=b+i$. Trying each $i$ fixes $b$ and then $x$.

To check (1), $81Z\equiv324\bmod729$, so $Z$ is integral and $4\bmod9$. Also $81Z\equiv-57\bmod64$, giving $Z\equiv23\bmod64$. Write $e=b+i$, $f=G+1-i$ and $W=(3r+1)/2$. We have
$$
 27Z+19=2^e U,\qquad 3U+1=2^f W,
$$
where $U=(2^f W-1)/3$ is a positive odd integer by the congruence. Three odd steps from $Z$ reach $2^{e-3}U$. Halve to $U$, then take the odd step and the $f-1$ halvings prescribed by the second identity. After $e+f=G+b+1$ steps the result is $W=T^{b+1}(x)$. [Lean](Relaunch/Lifts.lean) checks the residue and the common time shift given the two identities, the residue modulo nine and the decomposition of $x$. [The arithmetic checks](check_lifts.py) include the primitive-root table and test the construction.

For $x=z$ and $y=3z+2$, the two outputs therefore have the form $u,3u+c$, both $535\bmod576$, with $c\equiv82\bmod576$. Their difference from the exact ratio three is bounded by
$$
 |c|\ll_G 1+2^{\nu_2(z)}+2^{\nu_2(3z+2)}. \tag{2}
$$
This follows by subtracting the two expressions. On any fixed pair of valuations, the offset is constant on each class of $z\bmod729$ by the choice of $i$.

## Replacing the inputs in the two signed sums

Use the notation of [W1872 §1](https://research-crafter.com/p/collatz/docs/W1872). In particular $J=2^n$, $w=\lfloor2J/(2-\log_2 3)\rfloor$, $v=8Jn$, $L_0=v-w+1$, and $h$ is the average over $w\le t\le v$ of the indicator of $T^t(x)>2$. The original signed sibling difference is $D(z)=h(3z+2)-h(z)$. Let
$$
 D'(z)=h(Z(3z+2))-h(Z(z)).
$$
The same arguments apply with permanent failure indicators. For $2\le z<2^J$, (1) gives $|D'-D|\le2G/L_0$ by shifting the averaging interval. This is zero for permanent indicators. One may use $D'$ without any error by shifting both deadlines by $G$.

**Only small offsets are needed.** Fix $\xi>0$. At level $j=\lfloor\log_2 z\rfloor$ set $D'(z)=0$ if either power of two on the right of (2) exceeds $j^{1+\xi}$. All retained pairs have $|c|\ll_{G,\xi} j^{1+\xi}$. In any interval of length $R$ on this level, the number discarded is $O(Rj^{-1-\xi}+1)$, since three is odd.

For clarity, the two original expressions use coefficients $0\le\lambda_j\le1$, a lower level $B\to\infty$, and doubling bands $m=2B,4B,\ldots<J$. With $Z_m=[2^{m/2},2^{\min(3m,J)})\cap\mathbb Z$ and $P_m=\lfloor\kappa m\rfloor$, they are
$$
 S=\sum_{B\le j<J}\frac{\lambda_j}{2^j\sqrt j}
        \sum_{2^j\le z<2^{j+1}}|D(z)|,
$$
$$
 \mathcal C=\sum_m\frac{\lambda_m}{P_m}\sum_{z\in Z_m}\frac{D(z)}{z}
   \sum_{p\in R_{m,z}}(1-p/P_m)
   a_p^{-1}\sum_{u\in Z_m\cap[a_p z,a_p(z+1))}D(u),
 \qquad a_p=(4/3)^p .
$$
Here $R_{m,z}$ may be **any** subset of $\rho P_m\le p<P_m$ for fixed $\rho>0$. The replacement holds uniformly for the same chosen indices, even if chosen after reading all labels. The original lower bound in W1872 assumes additional requirements on how many indices are retained.

Replace all $D$ by the trimmed $D'$. The change in $S$ is
$$
 O\left(\sqrt J/L_0+\sum_{j\ge B} j^{-3/2-\xi}\right)=o(1).
$$
For $\mathcal C$, the contribution per band to the absolute error from changing the first factor is $O(m/L_0+m^{-\xi})$ by summing $1/z$ and using the level counts. For the inner averages the normalized error is $O(1/L_0+m^{-1-\xi}+1/a_p)$ uniformly, since both valuations can be tested against the smaller threshold $(m/2)^{1+\xi}$ on the entire interval. The final term decays exponentially in $m$. Summing both errors over doubling bands gives
$$
 O(J/L_0+B^{-\xi})=o(1).
$$
This also works for products replaced by their absolute values. Thus the same sufficient test for excluding escape, under the hypotheses of W1872, can use only pairs from the class, with the same parent indices and weights. No assertion of independence of these sampled pairs is needed.

**Optional removal using the early upper bound.** In both sums we may additionally set a pair's score to zero if either lifted input, starting at its own height $X$, visits a value at most $\log_2 X$ within $1.98\log_2 X$ steps. On level $j$ there are $O(2^{0.8j})$ such parents by [the uniform early bound](Fast.md), bounded multiplicity and the fixed range of possible output levels. This estimate is global per level. To use it on the second factor, interchange the $u,z$ sums for fixed $p$. Each $u$ lies in at most one scaled interval, and $1/(a_p z)\le2/u$. The sum of the reciprocal weights of discarded parents over $Z_m$ is exponentially small in $m$. This proves the same $o(1)$ error for this deletion without requiring a short-interval version of the early bound.

This reduction retains the original weights of the sampled parents. Replacing them by uniform weights on the whole residue class would require a separate argument.
