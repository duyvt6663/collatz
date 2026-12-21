# A test on a list of order exactly the four-fifths power

**Written argument for review.** Let $0<\epsilon\le1$ be fixed. Write $F$ for the positive integers that never reach one in ordinary Collatz. The question from [N4435](https://research-crafter.com/p/collatz/map?step=N4435) concerns failures among
$$
 A(Y)=\{z:Y<z\le(1+\epsilon)Y,\quad z\equiv535\pmod{576}\}.
$$
We can replace the full progression by a sparse subset whose **total size** already has the desired exponent. There is still a gap between a big-O bound and the required little-o bound on failures.

## Statement

Choose any integer $h=h(Y)$ tending to infinity with $h\le\sqrt Y$, for instance $h=\lceil\log_2 Y\rceil$. The construction below gives a finite set $B(Y,h)\subseteq A(Y)$ using just integer arithmetic for rational $\epsilon$. Write $V(h)$ for the odd integers prime to three in $[h,2h)$. Uniformly for large $Y$,
$$
 |B(Y,h)|\asymp_\epsilon Y^{4/5},\qquad
 \frac{|F\cap B(Y,h)|}{|B(Y,h)|}
 \asymp_\epsilon
 \frac{|F\cap V(h)|}{|V(h)|}. \tag{1}
$$
The comparison of proportions means two inequalities with strictly positive constants, including when both counts vanish. It holds for any set whose indicator is constant along Collatz trajectories.

Each listed start reaches a member of $V(h)$ by ordinary Collatz in $O_\epsilon(\log Y)$ steps. All gaps between successive odd states on that segment are bounded. In fact for some $c>0, \rho>1$ depending only on $\epsilon$, **every** pair of odd states $s,t$ in that order, separated by $m$ accelerated odd steps on the segment, satisfies $s\ge c\rho^m t$. This allows short increases.

By [Mazur's predecessor-density theorem as checked in N3190](https://research-crafter.com/p/collatz/map?step=N3190), a single ordinary failure would force $|F\cap V(h)|\gg h$ at every sufficiently large $h$. To see the interval and residue restriction explicitly, take a fixed odd failure $a$ prime to three by stripping powers of two and, if needed, taking one accelerated odd step. The cited theorem gives $\gg_a X$ predecessors below $X$. Apply the [bounded-multiplicity construction](Local.md) with one row A, $K=\lceil(h+5)/4\rceil$, window parameter $1/2$, and $X$ a sufficiently small constant times $K$. Its outputs $4x-5$ are $535\bmod576$, between $h$ and $2h$, and reach $a$. This gives the assertion. The implied constant can depend on the fixed failure.

Consequently **a vanishing failure proportion on these lists along any unbounded sequence of $Y$ suffices for ordinary Collatz**, including exclusion of nontrivial cycles. Equivalently it suffices that $o(Y^{4/5})$ listed starts are still missing one after some finite time chosen per list. Conversely if all integers converge we can take each time to be the largest hitting time on that finite list.

This isolates an explicit family of starts on which to seek an upper bound. By (1), proving the remaining vanishing proportion is as hard as proving the corresponding vanishing proportion on $V(h)$. Shrinking the list alone does not control this proportion, and (1) gives no power saving on all of $A(Y)$.

## Choosing the exponent

Let $N=\lceil\log_2 Y\rceil$, $L=\lfloor\log_2 h\rfloor$ and
$$
 \beta=\frac{4N-5L}{5(N-L)},\qquad 3/5\le\beta\le4/5.
$$
Then $L+\beta(N-L)=4N/5$ and
$$
 h(Y/h)^\beta\asymp Y^{4/5}. \tag{2}
$$
For example $h=Y^{1/5}$ at suitable powers of two gives $\beta=3/4$. From each $v\in V(h)$ we will construct $\asymp_\epsilon(Y/h)^\beta$ paths leading back to that root. We control the multiplicity of all outputs simultaneously, without assuming that any root is acyclic.

## A rule for distributing mass

For odd $v\ge5$ prime to three, take the children
$$
 u=(2^j v-1)/3,\qquad 1\le j\le14,\quad 2^j v\equiv4,7\pmod9.
$$
These integers are odd, prime to three and at least five. One accelerated odd step takes $u$ to $v$, with gap $j=\nu_2(3u+1)$. Add one more child, called the long child, using the unique $15\le j\le20$ with $2^j v\equiv4\bmod9$.

Use positive integer weights $2000\le w(v)\le72000$ on unit classes modulo $3^7$ satisfying
$$
 w(v)\le\sum_{\text{original children }u}(3/2^j)^{4/5}w(u). \tag{3}
$$
This is the finite type of certificate used by [N4410](https://research-crafter.com/p/collatz/map?step=N4410). The [standalone check](check_pruned.py) regenerates suitable weights from the constant table by 21 iterations. It verifies (3) independently for every one of the 4,374 unit residues modulo $3^8$ by using integer lower approximations to the coefficients. This finite certificate is the only input to the size comparison (1).

Set $r=5\beta/4\le1$ and $P(v)=w(v)^r/v^\beta$. Since $u<2^jv/3$, (3) raised to $r$ and $(\sum a_i)^r\le\sum a_i^r$ imply $P(v)\le\sum P(u)$ over the original children. For a rational version let
$$
 D=2^{50},\qquad p(v)=1/\lceil D/P(v)\rceil .
$$
The ceiling is computable by comparing integer powers. We have $(1-2^{-30})P(v)/D\le p(v)\le P(v)/D$ since $P(v)\le72000$. With $u_*$ the long child, write $R=p(u_*)/p(v)$ and $S=\sum_u p(u)/p(v)$ over all children including $u_*$. Then
$$
 2^{-22}\le R\le1/2,\qquad 1\le S\le256 .
$$
Indeed before rounding the long ratio lies between $(3/2^{20})^{4/5}/36$ and $36(3/(2^{15}-1))^{3/5}$. These bounds leave room for rounding and the extra child compensates for the rounding loss on the original sum. For $S$ the first term at $j=1$ is at most $36\cdot3^{4/5}$ before rounding. For $j\ge2$ use $36\cdot 2^{-3(j-2)/5}$ since $(2^j-1)/3\ge2^{j-2}$. Their sum leaves room for the same rounding.

Give each root initial mass $q(v)=p(v)$. Treat different path occurrences separately. At any occurrence with $t=q(v)/p(v)$ use this deterministic rule.

* If $t\le R$, keep only the long child and give it all the mass.
* Otherwise keep every child and split the mass proportionally to $p(u)$.

At every retained occurrence,
$$
 2^{-30}\le q(v)/p(v)\le1 . \tag{4}
$$
In the first case the new ratio is $t/R\ge2t$, still at most one. In the second it is $t/S>2^{-22}/256$. This proves (4).

There are at most 30 consecutive single-child steps. Every full split reduces the mass along any one path by a factor at most $1-2^{-30}$. Indeed the long child receives fraction $R/S\in[2^{-30},1/2]$. If $u$ is $m$ retained edges below $v$ then
$$
 q(u)\le(1-2^{-30})^{\lfloor m/31\rfloor}q(v).
$$
By (4) and the weight bounds, $q(x)\asymp x^{-\beta}$ uniformly. Hence $u\ge c_0\rho_0^m v$ for absolute $c_0>0,\rho_0>1$. The constants are weak, but apply on every subpath.

## Stop and count

Set $X=\lfloor 2^{-B}Y\rfloor$ for a sufficiently large constant integer $B$ depending only on $\epsilon$. At each root stop each retained path on first reaching $x\ge X$ in backward order. Eventually $X>2h$. All paths stop in $O(\log Y)$ edges by exponential growth and $X\le x\le2^{20}X$. Each terminal occurrence has mass $\asymp X^{-\beta}$. Conservation of mass therefore gives $\asymp_\epsilon(Y/h)^\beta$ terminal occurrences per root.

A given terminal $x$ has bounded multiplicity even across all roots. For any fixed depth its forward accelerated path uniquely recovers the root and every edge. If depths $m\ge l$ occur, the states at steps $l,m$ of that forward path both lie in $[h,2h)$. Applying the growth bound on this part of the longer path gives $c_0\rho_0^{m-l}<2$. Thus the number of depths is bounded. This handles cycles too.

## Place every terminal in the required progression

We give details to ensure that this last operation has **bounded** cost. For $X\le x\le2^{20}X$, choose $0\le j\le J_\epsilon$ and $H$ so that
$$
 (1+\epsilon/3)Y < \frac{2^H x}{81\cdot3^j}
 < (1+2\epsilon/3)Y .
$$
As in [the interval construction](Local.md), the first sufficiently many multiples of $\log_2 3$ modulo one meet every arc of the fixed positive logarithmic width in this formula. Indeed a small nonzero rotation in either direction is obtained by pigeonholing and irrationality. Successive multiples of that rotation give the required finite covering. For rational $\epsilon$ one can check such a covering by sorting $3^j$ reduced by powers of two to $[1,2)$ and comparing consecutive ratios, including wraparound. Choose the least suitable $j$ and corresponding $H$. We have $H=B+O_\epsilon(1)$.

Take $j$ further inverse odd steps from $x$, each with exponent $s$ chosen in $[L_0,L_0+5]$ by $2^s v\equiv4\bmod9$ at the current state $v$. Choose $L_0$ so $J_\epsilon 2^{-L_0}<\epsilon/100$. If $D_0$ is the sum of the exponents and $W$ the resulting state, then
$$
 (1-\epsilon/100)2^{D_0}x/3^j\le W\le 2^{D_0}x/3^j
$$
by multiplying the factors $1-1/(2^s v)$. Increase $B$ so $G=H-D_0$ always exceeds 491 and $(2^{491}+57)/2^G<\epsilon/100$. Select $6\le e\le491$ so that
$$
 2^e\equiv2^G W-381\pmod{729},\qquad
 z=\frac{2^G W-2^e-57}{81}.
$$
The right side of the congruence is prime to three and two has order 486 modulo 729. Thus $z$ is integral, $4\bmod9$ and $23\bmod64$, giving $z\equiv535\bmod576$. The two relative errors are below $\epsilon/100$, so $Y<z\le(1+\epsilon)Y$.

The first three odd inputs under the shortcut rule give $(27z+19)/8=2^{e-3}U$ with $U=(2^{G-e}W-1)/3$ a positive odd integer. A fourth accelerated odd step reaches $W$. Thus $4+j$ accelerated odd steps from $z$ recover $x$, giving at most $J_\epsilon+1$ possible terminals per $z$. These steps have bounded exponents since $B$ is fixed. They change only the constant in the subpath growth estimate.

Take $B(Y,h)$ to be the distinct outputs $z$. Every output inherits the status of its root. The two multiplicity bounds and (2) prove (1).

## Testing one candidate without generating the rest

For rational fixed $\epsilon$ the untrimmed test (1) admits a membership decision in polynomial time in the bit length of an integer $Y$, with $h$ supplied. Try each $j\le J_\epsilon$, recover $x$ by $4+j$ accelerated odd steps from $z$, check the terminal size range and rerun the placement calculation. From each matching $x$ follow its forward accelerated path. At every visit to $V(h)$ replay the proposed inverse path in reverse chronological order starting at that root, checking the mass decisions and first crossing. Accept exactly when one replay succeeds.

Only $O(N)$ forward steps from $x$ need be tried. Indeed (4) gives $q(x)/q(v)\ge 2^{-48-N}$ for a valid root $v$ since $x\le Y$. As $(1-2^{-30})^{2^{30}}<1/2$, the bound on mass loss gives depth less than $31\cdot2^{30}(N+49)$. This large constant is for the complexity statement. A forward accelerated step increases bit length by at most one. All tested states thus have $O(N)$ bits. The powers needed for each ceiling have integer exponents $O(N)$ after clearing denominators. Each capacity and sum of a bounded number of capacities has $O(N)$ bits in numerator and denominator. Accumulating ratios over $O(N)$ steps costs polynomially many bits. No convergence test is part of this decision.

## An optional version with exactly equal proportions

The lists can even preserve the failure proportion of $V(h)$ **exactly** while still having size $\asymp_\epsilon Y^{4/5}$. This also makes each assigned root the first visit to $V(h)$.

For each $v\in V(h)$ first take a single inverse odd step to $w_*=(2^\ell v-1)/3$ with $87\le\ell\le92$ chosen by $2^\ell v\equiv4\bmod9$. Start the mass rule at $w_*$ instead. We still have $w_*\asymp h$, so eventually $w_*<X$. For any retained descendant $u$, (4) gives
$$
 2^{-31}u^{-\beta}/D\le q(u)\le q(w_*)\le 2^{17}w_*^{-\beta}/D .
$$
Consequently $u\ge2^{-80}w_*>2h$ since $\beta\ge3/5$. Between $z$ and the terminal $x$ each odd state is $\gg_\epsilon Y$ since it takes only boundedly many accelerated steps to reach $x\ge X$, and one such step grows by at most a factor two. Thus an output first visits $V(h)$ at the prescribed $v$, and outputs from different roots are disjoint. The bounded multiplicity proof still applies because the new roots $w_*$ all lie within one fixed size ratio.

The number of distinct outputs at each root is still $\asymp_\epsilon(Y/h)^\beta$. Find the minimum of these finite list sizes and retain exactly that many distinct outputs per root, taking the smallest values. The resulting proportion is exactly $|F\cap V(h)|/|V(h)|$ by disjointness. Equalizing the lists requires counting their outputs, whereas (1) requires no such operation.

## Exact samples

[The arithmetic checks](check_pruned.py) use $\epsilon=1$, $Y=2^{780}$, $h=2^{156}$, $B=620$, $L_0=12$, $J_\epsilon=5$ and $\beta=3/4$. From six roots in $[h,h+18)$ they verify exact flow conservation and 921 distinct outputs in the required interval and class. An extra check initializes the same roots at the smallest allowed fraction in (4) to exercise the single-child rule. These finite checks concern the construction. They make no assumption about whether the sampled roots eventually reach one.
