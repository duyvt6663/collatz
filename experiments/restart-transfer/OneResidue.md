# One arithmetic progression suffices for the switch test

**Written proof with a finite affine certificate, for independent review under [N4804](https://research-crafter.com/p/collatz/map?step=N4804).** Let $T$ be the shortcut map, $c(x)$ the permanent failure indicator, and $v^+$ the next integer prime to three after a unit $v$ (here unit means prime to three). Use either weight $w(v)$ in [the across-scales test](AcrossScales.md#connection-to-sibling-comparisons), with a positive extension to small integers. In particular we can take
$$
                     w(v)=\frac{\sqrt{\log\log\log v}}{v\sqrt{\log v}}.
$$

## Result

The following four sums are bounded by constant multiples of each other.
$$
\begin{aligned}
 &\sum_{3\nmid v} w(v)|c(v^+)-c(v)|,\\
 &\sum_{v\equiv128\ (384)} w(v)|c(v+2)-c(v)|,\\
 &\sum_{u\equiv1\ (3)} w(u)|c(36u+1)-c(u)|,\\
 &\sum_{n\text{ odd}}w(n)|c(3n)-c(n)|.
\end{aligned} \tag{1}
$$
Only $c(Tx)=c(x)$ is needed for the comparisons, which also hold for any real invariant label. In the second sum we use **one in every 128** starts of a unit gap of two. Indeed $v=128u$ with $u\equiv1\bmod3$, and
$$
 c(v)=c(u),\qquad c(v+2)=c(64u+1)=c(48u+1)=c(36u+1)
$$
by two successive odd-even blocks. This proves the comparison between the second and third sums.

Consequently, **one permanent failure forces all four sums to diverge** for the displayed weight, by [N4804 and its stated inputs](AcrossScales.md). An upper bound
$$
       O\left(\frac{H}{\sqrt{\log H}(\log\log H)^{1+\epsilon}}\right)
$$
on the number of switches in any one sum, with index in one fixed band $[aH,bH]$, $1/2<a<b\le1$, at **all** large heights, would therefore prove Collatz. Cover dyadic shells by finitely many such bands and sum as in N4804. The second sum can be restricted further to starts with the sustained lead of [N4804, (5)](AcrossScales.md#a-further-restriction-to-one-sustained-lead), since its exclusion error is summable with the displayed weight. Count both orientations on this progression. For the fourth sum it even suffices to count **either** orientation separately, for instance only odd $n$ that reach one while $3n$ never does. The needed upper bound remains open.

The same comparisons hold for $w(v)=v^{-s}$ for every $s>0$. In fact, for any of these weights, one can truncate any sum at $X$ on the left of a comparison and at $CX$ on the right, for some absolute $C$. These are comparisons up to a height and allow changes of scale. They do not transfer a bound assumed only on the sparse heights of [N4735](LandingPairs.md).

## From gaps of two to gaps of one

For $n\ge0$ put $A_n=c(3n+2)-c(3n+1)$ and $B_n=c(3n+4)-c(3n+2)$. Doubling the endpoints gives
$$
 B_{2n}=A_n,\qquad B_{2n+1}=B_n-A_{2n+1}-A_{2n+2}.
$$
In the second identity split the doubled interval from $6n+4$ to $6n+8$ at the two intervening units. Thus all unit switches are controlled by $\sum_n w(n+1)|A_n|$. More precisely, repeated substitution charges any one term on the right to at most three indices in its own generation and at most three in each later generation, with index plus one growing by a factor two per generation. For all weights used here,
$$
              \sum_{j\ge0}w(2^j x)\ll w(x),
$$
and weights at comparable arguments are comparable. The indices of the charged $A$ terms never exceed the starting $B$ index by more than one. This proves the assertion also for truncated sums.

## A finite comparison of gap-one labels

Write $h(m)=c(3m-1)$ and $p_m=h(2m)-h(m)$ for $m\ge1$. Direct substitution gives
$$
 A_{2m-1}=p_m=B_{4m-2},\qquad A_{2n}=h(2n+1)-h(3n+1).
$$
In particular $p_m$ is exactly the signed switch at $v=12m-4$.

Here are the rules of the [affine certificate](check_one_residue.py). A path starts at a positive argument of $h$. Read its letters left to right. Each lowercase operation and its uppercase inverse leaves $h$ unchanged.
$$
 q:x\mapsto4x-1,\qquad t:x\mapsto3x/2,\qquad s:x\mapsto(3x+1)/4 .
$$
Use only integral arguments and outputs. These operations express the identities
$$
 h(4j-1)=h(j),\qquad h(2j)=h(3j),\qquad h(4j+1)=h(3j+1).
$$
For the last identity, $12j+2$ halves to $6j+1$, which maps to $9j+2$. The other two identities follow by two halvings or one odd step.

A $+$ doubles an argument $x$, costing $|p_x|$. A $-$ halves an even argument $2x$ for the same cost. If two paths reach a common endpoint, their total cost bounds the absolute difference of the two initial labels by the triangle inequality. Every path below acts on a fixed arithmetic progression by positive-slope affine formulas with integral positive values. Thus each paid argument has bounded multiplicity and size comparable to the initial one. Any fixed finite list of such comparisons transfers weighted sums with a constant loss, also up to height $X$ with a constant enlargement.

To control $|A_{2n}|$ use the following paths starting respectively at $2n+1$ and $3n+1$.

| $n\bmod3$ | Left | Right |
|---|---|---|
| 0 | `Sq+t` | `+qS` |
| 1 | `Tq+t` | `++S` |
| 2 | `qSq+t` | `+++qS` |

For example, at $n=3j$ the two starting arguments $6j+1,9j+1$ reach the same $96j+9$. Thus it suffices to bound the sum of $w(m)|p_m|$.

### Restricting the paid arguments

First retain only $m\equiv3\bmod4$. If $m\equiv1\bmod4$ then $p_m=0$, since for $m=4j+1$ we have $h(2m)=h(3m)=h(3j+1)=h(m)$. For $m\equiv2\bmod4$ use $p_m=p_{3m/2}$ and the index becomes odd. For $4\mid m$ use
$$
                 p_m=p_{9m-1}-p_{8m-1}.
$$
Indeed $h(9m-1)=h(9m/4)=h(m)$, $h(8m-1)=h(2m)$ and $h(16m-2)=h(24m-3)=h(18m-2)$.

Now successively retain one half of the preceding class. For each discarded progression $m=a j+b$, $j\ge0$, the certificate gives two paths from $m,2m$ to a common endpoint using only paid arguments in the retained class.

| Retain $m$ | $a$ | Discarded $b$, in order in the certificate |
|---|---:|---|
| $3\bmod8$ | 24 | 7, 15, 23 |
| $11\bmod16$ | 144 | 3, 19, 35, 51, 67, 83, 99, 115, 131 |
| $11\bmod32$ | 288 | 27, 59, 91, 123, 155, 187, 219, 251, 283 |

For example, at $m=24j+23$ the paths are `q+tssqTq` and `Sqq+tss`. Each uses one paid doubling at an argument congruent to three modulo eight. The full 21 path pairs are listed in `TABLE` in [the certificate](check_one_residue.py). The checker represents every argument as the ordered pair of its slope and constant term, checking exact division of both coefficients, positivity, the required residue for every paid operation, and equality of the final pairs. Thus it verifies the identities on whole progressions. At the final class $v=12m-4\equiv128\bmod384$, proving control by the second sum. The reverse bound follows by inclusion.

## A single dilation also suffices

Let $S(n)=c(2n+1)-c(n)$ and $E(n)=c(3n)-c(n)$. We use the [sibling comparison of N4804](AcrossScales.md#connection-to-sibling-comparisons), which identifies the weighted sum of $|S|$ with the first sum of (1). Its proof uses only triangle inequalities, bounded changes of scale and geometric sums of weights under doubling, so applies also with $w(v)=v^{-s}$ and with the indicated cutoffs.

For odd $n$ we have $E(n)=S(8n)$, since $16n+1$ reaches $12n+1$ and $c(4x+1)=c(x)$ for any odd $x$ by the shortcut formulas. Conversely,
$$
 S(4m+2)=0,\qquad S(4m)=S(3m)+E(m),\qquad E(2m)=E(m).
$$
For the middle identity $8m+1$ reaches $6m+1$ in two steps. Repeated substitution reduces the sum over $|S|$ to its odd indices and the sum over $|E|$. Each source has at most one descendant per generation under multiplication by $4/3$, and the weights sum geometrically at that ratio too. Finally, $E$ on odd indices suffices by doubling.

For the remaining odd $n$ the 12 rows of `ODD` in the [certificate](check_one_residue.py) compare $c(n)$ and $c(2n+1)$ by changes $|E(x)|$ at odd $x$ only, in order of $n\bmod24=1,3,\ldots,23$. In this separate table, $d$ doubles a positive argument of $c$, $t$ applies the odd shortcut rule, and uppercase letters denote their inverses. The letters $+,-$ multiply an odd argument by three or undo that operation, costing the corresponding $|E(x)|$. For instance, if $n\equiv3\bmod4$, the paths `ttd` and `+tD` both end at $(9n+5)/2$, using only $|E(2n+1)|$. The same coefficient and constant checks as above cover the entire table. This proves the final comparison.

## Either direction of tripling is necessary

Return to the two logarithmic weights and the permanent binary label. The two sums of $w(n)E(n)^+$ and $w(n)E(n)^-$ over odd $n\le X$ are bounded by constant multiples of each other up to additive $O(1)$, uniformly in $X$. Here $x^+=\max(x,0)$ and $x^-=\max(-x,0)$. The key is a **signed** identity together with the directions in the last table.

For any fixed positive-slope affine change $y=a x+b$ between integer progressions, we can replace $w(x)$ by $a w(y)$ in a sum of bounded labels up to total error $O(1)$. Indeed for large $x$,
$$
              |w(x)-a w(y)|\ll_{a,b} w(x)/\log x,
$$
whose series converges. Moving a cutoff by a constant factor costs $O(1)$ too.

Let $L$ be the sum of $w(n)c(n)$ over all odd $n\le X$, $L_i$ its part in residue $i\bmod3$, and $C_i$ the corresponding sum without requiring odd inputs. All equalities in the next calculation are up to additive $O(1)$. The odd shortcut maps odd inputs bijectively to residue two modulo three. Splitting even inputs off by halving gives
$$
 L=\tfrac32 C_2,\qquad C_2=L_2+\tfrac12 C_1,\qquad C_1=L_1+\tfrac12 C_2.
$$
It follows that $L=2L_2+L_1$, hence $L_0=L_2$. The map $n\mapsto2n+1$ sends odd inputs onto residue three modulo four, which the odd shortcut sends bijectively onto the odd integers in residue two modulo three. Therefore
$$
 \sum_{n\le X,\ n\text{ odd}} w(n) S(n)
       =3L_2-L+O(1)=3L_0-L+O(1)
       =\sum_{n\le X,\ n\text{ odd}}w(n) E(n)+O(1). \tag{2}
$$

On the other hand every row of `ODD` uses **only** $-$ on the path from $n$ and **only** $+$ on the path from $2n+1$ among the paid operations. Thus $S(n)$ is a sum of terms $-E(x)$ at odd arguments $x$, with no other signs. For instance when $n\equiv13\bmod24$ it is
$$
             -E((16n+5)/3)-E(2n+1)-E(6n+3).
$$
Consequently the sum of $w(n)S(n)^+$ on odd $n\le X$ is at most a constant times the sum of $w(n)E(n)^-$ over the same range plus $O(1)$, using bounded multiplicity, comparable weights and the bounded cost of moving the cutoff. Interchanging signs gives the other inequality. Together with (2) this proves the assertion.

In particular, for the displayed weight one failure requires divergence in **both** directions of tripling. For odd $n$, $E(n)$ is exactly $c(16n+1)-c(16n)$, so the same sustained-lead exclusion proof applies to this adjacent pair. That proof counts all adjacent starts before any restriction to units. No version for finite deadlines is asserted.
