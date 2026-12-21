# A single failure forces jumps between neighboring landing values

**Written proof for independent review.** Count shortcut steps and write $D(v)$ for the first time to one, possibly infinite. Fix $1/2<a<b\le1$. List **all** integers prime to three in $[aH,bH]$ in increasing order. Each pair of neighbors in the list differs by one or two. These are possible first-entry labels. The following applies in particular to either band in [the single-date test](ExactDate.md).

Put $\alpha=\log_2 3$ and let $q$ be any sufficiently large denominator of a continued-fraction convergent of $\alpha$. If **one** positive integer fails, then for every sufficiently large $H$ the number of neighboring pairs with one successful and one permanently failed member is
$$
              \gg \min\{q,\ H^{0.89}/q\}. \tag{1}
$$
Constants may depend on the band and the fixed failure. In particular take $H=q^{200/89}$, or its ceiling. Then the bound is $\gg H^{0.445}$. Thus $o(H^{0.445})$ such pairs along even a subsequence of these scales would suffice for Collatz. This tests differences of status without needing to bound the total number of failures. The upper bound remains open.

**A finite test.** Suppose $q\le H^{0.89}/\log H$, which includes the balanced scales above. Fix any $A=A(H)\ge1$. Cap the shortcut times at
$$
 M=\left\lceil C(A+1)(q+H/q)\right\rceil
$$
with a sufficiently large band-dependent constant $C$ specified below. Even counting only neighboring pairs with
$$
   |\min(D(v),M)-\min(D(w),M)|>A
$$
gives (1) if a failure exists. No upper bound on finite convergence times is assumed. By allowing an existential choice of $A$ the little-oh test becomes equivalent to Collatz, since in the convergent case one may take $A$ above all times on each finite list.

## A rotation within the band

Write $I=[0,\ell)$, $\ell=\log_2(b/a)$, and $x=aH2^\theta$ for $\theta\in I$. Use rotation $R\theta=\{\theta+\alpha\}$. Consecutive visits to $I$ have gap $d\le d_*$ for a constant $d_*$, by density of the forward irrational rotation and a finite open subcover of the circle. One can use $d_*=41$ for both bands of [ExactDate](ExactDate.md) and $7$ for both wider bands of [LandingList](LandingList.md), as [checked by integer comparisons](check_landing_pairs.py).

At two such visits $\theta,\theta'=R^d\theta$, we have $x'=3^d x/2^j$ for $j=\lfloor\theta+d\alpha\rfloor$, $d\le j\le2d$. Choose an integer $x\le y<x+3\cdot2^j$ with
$$
          3^d(y+1)\equiv2^d\bmod 2^j,\qquad 3\nmid y .
$$
There is one class modulo $2^j$ before the condition at three. It has $y\equiv-1\bmod2^d$, so the first $d$ steps are odd. The next $j-d$ steps halve to
$$
          w=T^j y=(3^d(y+1)-2^d)/2^j .
$$
Hence $3\nmid w$ and $0\le w-x'<4\cdot3^d$. Also $y-x<3\cdot2^j\le6\cdot3^d$. For large $H$ all intermediate values exceed one as $j$ is bounded. The two labels have identical failure status, and their capped times differ by at most $j$.

## Disagreements along a rotation orbit

Use $f$ on $I$ equal to the status indicator of failure, or the capped time divided by $M$, at the greatest listed label at most $x$. Use the first label if $x$ precedes it. Extend $f$ by zero outside $I$. Let $B$ count the exceptional neighboring pairs in the test in question. Write $\delta=0$ for status and $\delta=A/M$ for normalized times. All ordinary neighboring differences are at most $\delta$, so the sum of absolute jumps of $f$, including its endpoints, is at most $B+H\delta+2$.

Put $U=8\cdot3^{d_*}+20$ and declare a visit bad if $x$ is within $U$ of a band endpoint or of the left member of an exceptional pair. The set of bad visits has Lebesgue measure $O((B+2)/H)$. At two consecutive good visits with no intervening visit to $I$, the comparisons from the sampled labels to $y,w$ use at most $U$ ordinary neighboring differences on each side. Hence
$$
 |f(\theta)-f(\theta')|\le 4U\delta ,
$$
using $A\ge1$ in the finite case. Outside a set of starting phases of measure $O(q(B+2)/H)$ none of the first $q$ iterates, including the initial phase, is bad. For any such start in $I$, all visits during these iterates differ in value from the initial one by at most $4Uq\delta$.

If $p/q$ is the chosen convergent, the first $q$ phases are within $1/q$ of their respective translates by $ip/q$, $0\le i<q$, which form a shifted uniform grid. The proportion of visits to any interval differs from its length by at most $8/q$, by counting grid points near its endpoints. Decomposing a step function into its jumps therefore gives for every nonexceptional start $\theta\in I$
$$
 \left|\int_I f - \ell f(\theta)\right|
 \le 8(B+H\delta+3)/q+4Uq\delta. \tag{2}
$$
Here the additional $8/q$ bounds the error in the visit proportion to $I$.

Take $C=1000U/\ell$ or any larger constant. If $B\ge\ell q/256$ we are done. Otherwise (2) is less than $\ell/8$ for all sufficiently large $q$, since $H\delta/q$ and $q\delta$ are at most $1/C$. But [LandingPower](LandingPower.md) applied inside a fixed inner band to target one gives $\gg H^{0.89}$ labels with $D(v)=O(\log H)$. The same result applied to a fixed failed odd target prime to three gives $\gg H^{0.89}$ failed labels. Such a target exists on any failed orbit. The two families occupy phase sets of measure $\gg H^{-0.11}$ each, since every interior label occupies length $\gg 1/H$. On the first set $f\le1/4$ for large $H$ as $q+H/q\ge2\sqrt H$. On the second $f=1$. Thus (2) excludes one entire family from the nonexceptional set. It follows that
$$
                    H^{-0.11}\ll q(B+2)/H .
$$
For the permanent test both families occur so $B\ge1$. For the finite test $H^{0.89}/q\ge\log H$ absorbs the additive two. This proves (1).

**Optional density input for the permanent version only.** Using [Mazur's predecessor-density theorem as cited in N3190](https://research-crafter.com/p/collatz/map?step=N3190) and the [local placement](Local.md), both status classes occupy phase sets of measure bounded below by a constant. This upgrades (1) to $\gg\min(q,H/q)$ for permanent disagreements, in particular $\gg\sqrt H$ along $H=q^2$. The preceding finite-time conclusion is independent of this input.
