# A partial upper bound for neighboring disagreements

**Written proof for independent review.** Use the shortcut map $T(n)=n/2$ for even $n$ and $(3n+1)/2$ for odd $n$. Work in a fixed band $[aH,bH]$, $1/2<a<b\le1$, as in [N4735](https://research-crafter.com/p/collatz/map?step=N4735) and [the neighboring-pair test](LandingPairs.md). Put $N=\lfloor\log_2 H\rfloor$.

For a pair of consecutive integers $x,x+1$ let $K_t$ count odd inputs in the first $t$ steps on each side. At every date order the sides by increasing $K_t$, breaking ties by increasing current value. For ordered values $u,v$ write
$$
 k=K_t(v)-K_t(u),\qquad c=v-3^k u,
$$
where the counts are attached to the trajectories. Put
$$
 S=\{(0,1),(1,-1),(1,2),(1,1)\}.
$$

Among **all** consecutive integers in the band, only $O(H^{0.44495})$ pairs with opposite permanent status can satisfy either condition below.

* Through date $\lceil0.56N\rceil$ the gap $k$ never reaches two.
* Among dates $1,\ldots,N$, at most $0.114N$ have $(k,c)\notin S$.

The same upper bound holds with opposite status replaced by unequal first hitting times of one, capped at any common cutoff. Consequently, for the $o(H^{0.445})$ target in N4735 it suffices to count adjacent disagreements **violating both conditions**. Include multiples of three in this adjacent count. Indeed every gap of two in the list prime to three can be split at the middle integer. An opposite-status pair gives at least one adjacent disagreement, and a capped gap larger than $A$ gives an adjacent gap larger than $A/2$. Different list edges use disjoint adjacent edges. The needed upper bound on the remaining edges stays open.

## Exact transitions

Start at $(0,1)$ and discard paths on hitting $(0,0)$. Discarding is valid through $N$ because the two values have then met and neither side could have reached one before $N$, by $T^i(x)\ge x/2^i$ and $x>H/2$. A word of length $t$ specifying the parity $p$ of the lower-count side at each step fixes one residue modulo $2^t$ of the original start. Indeed each coordinate after the prefix is affine with odd slope $3^{K_t}$ in the high digits of that start. The ordering is fixed by the prefix because when the counts tie the signed difference is constant. Thus the two next bits split the class exactly.

Write $q=(p+c)\bmod2$ and $r=k+q-p$. When $r\ge0$ the next state has gap $r$ and offset
$$
 (3^q c+q-3^r p)/2
$$
with absolute value taken for $r=0$. When $r<0$ the sides exchange places and the next state is $(1,(1-3c)/2)$. Label the four states of $S$ in displayed order by $A,B,C,D$. The two transitions are

| State | $p=0$ | $p=1$ |
|---|---|---|
| $A$ | $C$ | $B$ |
| $B$ | $(2,-1)$ | $A$ |
| $C$ | $D$ | $C$ |
| $D$ | $(2,2)$ | discard |

Before the first gap of two all surviving paths remain in $S$. For positive length the counts staying in $S$ from $D,C$ are respectively zero and two. From $B$ the count is that from $A$ for one fewer step. From $A$ the count thus satisfies $f(t)=2+f(t-2)$ for $t\ge2$ with $f(0)=1$, $f(1)=2$. Hence exactly $t+1$ classes remain. Taking $t=\lceil0.56N\rceil$ contributes $O((t+1)(1+H2^{-t}))=O(H^{0.44}\log H)$.

## Excursions of arbitrary length

Give each date outside $S$ weight $z=0.21$. Set $\lambda=1.13938$ and assign weights $w=(1,0.90590,0.23335,0.03223)$ in the same order as above. For $i,j\in S$ let $a_{ij}(l)$ count surviving length-$l$ words from $i$ whose first positive return to $S$ occurs at $l$ in state $j$. Let $r_i$ count length-12 surviving words from $i$ with no return yet. [Exact integer and rational checks](check_exchange.py) using the transitions give
$$
 \sum_{l=1}^{12}\frac{z^{l-1}}{\lambda^l}\sum_{j\in S} a_{ij}(l) w_j
 + r_i (z/\lambda)^{12}\frac{2}{\lambda-2z}<w_i
 \quad(i\in S).
$$
The last term bounds all longer returns by summing the geometric series using $r_i2^{l-12}$ extensions and $w_j\le1$.

Let $Z_i(t)$ sum $z^{\#\text{ outside dates}}$ over surviving words from $i$ of length $t$. Then $Z_i(t)\le C w_i\lambda^t$ for $C$ the reciprocal of the smallest strict slack above. Indeed words with no return contribute at most $(2z)^t\le\lambda^t$, including at $t=0$. For the others, decompose at the first return and apply induction to the remaining suffix. The displayed slack absorbs the no-return term. Thus the second condition leaves at most $C(\lambda z^{-0.114})^N$ classes. The checker verifies $\lambda^{20000}<z^{2280}2^{8899}$, and each class has at most three representatives in the band. This yields the claimed partial upper bound.

## Why an early meeting test alone cannot suffice

In every such band there are $\gg H^{0.446}$ pairs of consecutive integers **both prime to three**, violating both conditions above, whose trajectories have no common value even at different dates through $\lfloor1.385\log_2 H\rfloor$. This concerns delayed meetings only. Their eventual status is undetermined by the argument.

Put $L=\lfloor\log_2((b-a)H/6)\rfloor$, $d=\lfloor0.39L\rfloor$, $m=L-d$, $g=\lfloor1.385\log_2 H\rfloor-L=0.385L+O(1)$ and $\alpha=\log_2 3$. Use
$$
 x=2^d u-1,\qquad y=x+1=2^d u\equiv2\pmod3.
$$
Every class of $u$ modulo $2^m$ admits a representative with these conditions and both starts in the band, by the Chinese remainder theorem and $3\cdot 2^L\le(b-a)H/2$. Through date $d$ the left trajectory has only odd inputs and the right only even inputs, ending at $3^d u-1,u$. In particular $k=t$ for $1\le t\le d$. The next $m$ parity bits on each side separately run bijectively through all words, since each of the two inputs at date $d$ is an odd-slope affine function of $u$ and each next parity bit splits the current class exactly.

Choose left words with exactly $\lceil0.795m\rceil$ ones and at least $0.795i$ ones on each prefix of length $i$. There are at least $\binom{m}{\lceil0.795m\rceil}/m$, by rotating each word just after a minimum of its partial sums of bit minus $0.795$. Remove any with a right prefix of length $i$ and odd count $j$ satisfying
$$
 \alpha j-i>(0.8\alpha-1)m .
$$
For each $i$ the number removed is at most
$$
 2^m4^{-(0.8\alpha-1)m/\alpha}((5/2)4^{-1/\alpha})^i,
$$
by weighting ones by four. The inner base exceeds one, so the sum is $O(2^{m h(0.8)})$, with $h$ binary entropy. By Stirling's formula and the checked inequalities $0.61h(0.795)>0.4464$, $0.61h(0.8)<0.441$, at least $\gg H^{0.446}$ remain. This uses no independence between the two trajectories.

At positive dates through $d$ the left values are above $y$ and the right values below $x$. For the next $m$ steps the left value relative to $x$ is at least $(3/2)^d 2^{(0.795\alpha-1)i}$ at prefix length $i$. At $i=m$ the exponent in base two is $(\alpha(0.39+0.795\cdot0.61)-1)L+O(1)$, with coefficient greater than $0.385$. Even $g$ consecutive halvings keep the value above $y$.

For each such prefix on the right the value relative to $y$ is at most $O(1)2^{-d+(0.8\alpha-1)m}$. Indeed the extra factors $1+1/(3T^j y)$ at odd steps have bounded product through $L$ by $\sum_{j<L}1/T^j y\le 2^L/y$. For the last $g$ steps use $T(w)+1\le(3/2)(w+1)$ and $w+1\le 2w$ at date $L$. The upper exponent coefficient
$$
 -0.39+(0.8\alpha-1)0.61+(\alpha-1)0.385<0
$$
keeps the right values below $x$. Thus the trajectories remain disjoint throughout the asserted window, including the two initial values. An upper bound based on detecting meetings by this deadline would count too many unresolved pairs at every sufficiently large scale.

## A longer obstruction on the specified scales

On the balanced scales $H=\lceil q^{200/89}\rceil$ of [N4735](LandingPairs.md), where $q$ is a convergent denominator of $\alpha=\log_2 3$, fix any $0<\varepsilon<\delta<0.555$. There are
$$
 \gg H^{1-\delta}
$$
eligible adjacent pairs whose trajectories have disjoint sets of values through $\lfloor(1+\delta-\varepsilon)\log_2 H\rfloor$. They violate both filters. For example $\delta=0.553$ and $\varepsilon=0.003$ give $\gg H^{0.447}$ pairs through $1.55\log_2 H$.

Use the same $L,x,y,u$ and representatives as above, now with $d=\lfloor\delta L\rfloor$, $m=L-d$ and $g=(\delta-\varepsilon)L+O(1)$ extra steps after $L$. Keep classes for which each trajectory has odd count $i/2+O(m^{2/3})$ on **every** prefix of length $i\le m$ following date $d$. For each trajectory separately the word is uniformly distributed, so the maximal inequality for centered independent bits gives failure probability at most $m/(4m^{4/3})$ for threshold $m^{2/3}$. By a union bound $(1-o(1))2^m$ classes remain. Through date $d$ the signed difference of odd counts is $t$, through dates $d$ to $L$ it is $d+O(m^{2/3})$, and from $L$ to $L+g$ it is at least $d-g-O(m^{2/3})$. Thus it stays positive at all positive dates and exceeds one from date two.

Write exponents relative to $H$. Through date $L$ the exponent of either trajectory equals
$$
 1+(\alpha K_t-t)/L+O(1/L)
$$
for its own odd count $K_t$, by the bounded product of correction factors used above. After $d$ these exponents decrease linearly up to uniform $o(1)$ errors, ending at $\alpha(1+\delta)/2+o(1)$ and $\alpha(1-\delta)/2+o(1)$ respectively. Thus through $L+g$ every left value has exponent at least
$$
 P+o(1),\qquad P=\alpha(1+\delta)/2-\delta>0.67,
$$
using at worst $g$ more halvings. From $L$ to $L+g$ every right value has exponent at most $\alpha(1-\delta)/2+(\alpha-1)(\delta-\varepsilon)+o(1)=P-(\alpha-1)\varepsilon+o(1)$ by $T(w)+1\le(3/2)(w+1)$. These values cannot meet the left side.

Suppose $T^t x=T^i y$ for $t\le L+g$, $i\le L$. Since the right exponent is decreasing up to $o(1)$ through $L$, **all** earlier right values have exponent at least $P+o(1)$ as well. For $K,J$ the respective odd counts at the contact, the exact products give
$$
 |(K-J)\alpha-(t-i)|\le\log_2(y/x)
 +O\left(\sum_{j<t}1/T^j x+\sum_{j<i}1/T^j y\right)=o(H^{-0.445}).
$$
For $0<|K-J|=O(\log H)$ the reduced convergent $p/q$ gives $\|(K-J)\alpha\|\ge 1/q-|K-J|/q^2\ge1/(2q)$, a contradiction. Thus $K=J$ and $t=i$, impossible by the positive difference of counts at positive dates and the distinct initial values.


At the shorter deadline $N=\lfloor\log_2 H\rfloor$ one even gets $\gg H/\sqrt{\log H}$ disjoint pairs on these scales. Use the same $L$ and $d=N-L+1=O(1)$ initial opposite steps. In the next $m=L-d$ steps the signed difference of odd counts evolves as a simple symmetric walk starting at $d$, with some steps skipped. Indeed the two current parities agree or disagree as a function of prior bits alone, by the odd slopes in the remaining high digits. On disagreement the sign is a fresh fair bit. One may therefore sample from a fresh fair stream on disagreements and a separate stream on agreements. If the first stream has all partial sums nonnegative through length $m$, the gap stays at least $d$ through $L$, and hence positive through $N$. By reflection this event has probability $2^{-m}\binom{m}{\lfloor m/2\rfloor}\gg 1/\sqrt L$.

Discard words with any post-$d$ prefix deviation larger than $m^{7/8}$ on either side. The maximal inequality costs $O(m^{-3/4})$. Both trajectories then stay above $H^{\alpha/2+o(1)}$ through $N$ since there are only $O(1)$ extra steps. The same convergent argument excludes all meetings. The two filters remove at most $O(H^{0.44495})$ of these pairs, since their upper bounds counted all pairs avoiding $(0,0)$.
