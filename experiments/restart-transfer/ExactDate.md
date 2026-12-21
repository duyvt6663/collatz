# One exact first-entry date and one odd count

**Written proof with finite certificates, for independent review under [N4611](https://research-crafter.com/p/collatz/map?step=N4611).** Use the shortcut step $T(x)=x/2$ for even $x$ and $(3x+1)/2$ for odd $x$. Put $L=\log_2 Y$ and take **any** $H=H(Y)\to\infty$ with $H\le Y^{1/20000}$. For example take $H=\lceil L\rceil$. Write $\tau_H$ for first entry at or below $H$. A failure means never reaching one.

## A test fixed before seeing the trajectories

For every sufficiently large $Y$ pick **any one integer**
$$
                 2.03L\le t\le 3.17L .
$$
For example take $t=\lceil2.03L\rceil$. Choose the unique integer $k$ with
$$
    \frac98\le Q=\frac{2^t H}{3^kY}<\frac{27}8 .
$$
Keep only $Y<z\le2Y$ with $z\equiv535\pmod{576}$, first entry **exactly** at $t$, **exactly** $k$ odd inputs before that entry, and landing value $v=T^t z$ in the following band.

| Condition | Band for $v/H$ |
|---|---|
| $Q\le2$ | $[0.91,0.94]$ |
| $Q>2$ | $[0.53,0.56]$ |

**If there is even one ordinary Collatz failure,** the number of failures passing this test is
$$
 \gg (Y/H)^{0.8001} H^{2113/2384}
 \ \ge\ Y^{0.8001}
$$
uniformly over the chosen dates. Thus $O(Y^{4/5})$ failures on just this test along any unbounded sequence would prove Collatz. This conclusion includes nontrivial cycles. **We have no such upper bound.**

In fact, for every permitted landing label $v$ prime to three we construct $\gg(Y/H)^{0.8001}$ starts with that exact label, date and odd count. Even this single-label lower bound grows faster than $Y^{4/5}$ since $0.8001(1-1/20000)=0.800059995$. A label that fails passes its failure to all its starts. For the displayed stronger bound, fix an odd failed target prime to three on any failed orbit. The [timed predecessor bound](Pressure.md) applied to each of the two fixed bands at scale $H$ supplies $\gg H^{2113/2384}$ failed labels, with constants independent of the date. No density input is necessary.

**Why this is relevant to an upper bound.** Successful labels also have many starts. A count using just speed, the initial residue, the landing band and the parity budget must contend with these same families. With the example date $\lceil2.03L\rceil$, [the upper certificate](Boundary.md) bounds *all* starts passing the test by $O(Y^{0.81162615})$. Distinguishing failures is essential even on this much narrower set.

## Prescribing a label, date and odd count

More generally fix $0<\epsilon\le1$, $0<\eta<\epsilon/2$. Take **any** integer $H/2<v\le H$ prime to three, possibly even. Suppose the integers $t,k$ satisfy
$$
 c=\frac{t}{\log_2(Y/H)}\in[2.03,3.2],\qquad
 1+\eta\le\frac{2^t v}{3^kY}\le1+\epsilon-\eta. \tag{1}
$$
We prove the same per-label lower bound for the shorter interval $(Y,(1+\epsilon)Y]$. All constants may depend on $\epsilon,\eta$. The test above satisfies (1) with $\eta=0.02$, since $3.17/(1-1/20000)<3.2$ and both bands give the stated margins.

**Budget for each odd step.** Write $\alpha=\log_2 3$ and $f=\alpha c/(c-1)$. Then $kf=t+O(1)$ by (1), since $v/H\in(1/2,1]$. We may simply take $f_i=f$ for $1\le i\le k$. In fact the same proof works with any prescribed pattern
$$
 f_-=\frac{3.2\alpha}{2.2}\le f_i\le\frac{2.03\alpha}{1.03}=f_+,
 \qquad \sum_{i=1}^k f_i=kf .
$$
Count inputs backwards from the landing value. The time back to the $i$-th odd input will differ from $\sum_{a=1}^i f_a$ by a bounded amount for **all** $i$ simultaneously.

**An initial inverse edge.** Use the [fixed-depth estimate](Clock.md#prescribing-the-time-pattern) with its uniform constant $M$. Choose a sufficiently large fixed $j_0$ and some $j\in[j_0,j_0+5]$ with $2^jv\equiv4,7\bmod9$. This makes $r=(2^jv-1)/3$ an odd unit, meaning an odd integer prime to three. It reaches $v$ in $j$ steps with one odd input and no earlier visit to $[1,H]$, since $2v>H$ and $r>H$. Take $j_0$ so large that $r\,2^{-M-1}>H$.

**The long part of the path.** Reserve a large constant integer $p\ge4$ for the last part of the inverse construction. For large $Y$ we have $k>p+1$. At root $r$, prescribe $f_2,\ldots,f_{k-p}$ for $m=k-p-1$ inverse odd steps. Put $P=\sum_{i=2}^{k-p} f_i-\alpha m$. Since $t-\alpha k=\log_2(Y/H)+O(1)$, we have $P=\log_2(Y/H)+O_p(1)$. [Clock](Clock.md#counting-at-fixed-depth) supplies
$$
        \gg 2^{0.8001P}\gg_p(Y/H)^{0.8001}
$$
distinct odd units $w\asymp_p Y$ reaching $r$. Every intervening odd state is at least $r\,2^{-M-1}>H$ and each intermediate even value exceeds the following odd state. Write $s$ for the total time from $w$ to $v$ and $\ell=m+1=k-p$ for its odd count. By the same estimate up to $r$ and the single odd update from $r$,
$$
 G=t-s=\sum_{i=k-p+1}^k f_i+O(1),\qquad
 F=\frac{2^s v}{3^\ell w}=1+O(1/H),\qquad
 \frac{2^G w}{3^p Y}=\frac{2^t v}{3^k Y F}.
$$
Crucially the error in the formula for $G$ is independent of $p$.

**Fill the missing odd steps.** The steering inequality in [Clock](Clock.md) supplies a legal inverse edge $y\mapsto(2^d y-1)/3$ with $1\le d\le12$ and
$$
 d+\phi((2^d y-1)/3)-\phi(y)\le 11/5,\qquad 0\le\phi\le36/5.
$$
Apply it $p-4$ times starting from $w$, producing an odd unit $W$ with total cost $D\le(11/5)(p-4)+36/5$. We can fix $p$ large enough to have $A=G-D\ge492$ uniformly, since $G\ge p f_- -O(1)$ and $f_->11/5$. There are now just a bounded number of extra steps, so $W=2^D w/3^{p-4}+O_p(1)$ and all added states are $\gg_p Y$.

**Spend the remaining time and exactly four odd inputs.** Since two has order $486$ modulo $729$ and $2^A W-381$ is prime to three, there is an $e\in[6,491]$ with
$$
 2^e\equiv 2^A W-381\bmod729.
$$
Define
$$
 U=(2^{A-e}W-1)/3,\qquad z=(2^A W-2^e-57)/81 .
$$
The congruence gives integral $U,z$ and $z\equiv4\bmod9$ since $381-57=4\cdot81$. Also $U$ is odd and $z\equiv23\bmod64$, so $z\equiv535\bmod576$. The identities
$$
               27z+19=2^e U,\qquad 3U+1=2^{A-e}W
$$
mean three odd steps then $e-3$ halvings to $U$, then one odd step and $A-e-1$ halvings to $W$. All these states are again $\gg_p Y$. This gives
$$
 z=\frac{2^G w}{3^p}+O_p(1)
   =Y\frac{2^t v}{3^k Y F}+O_p(1).
$$
The margin in (1) and $H\to\infty$ put $z$ in the required interval. We have first entry at $v$ with time $G+s=t$ and odd count $4+(p-4)+\ell=k$. The odd state $w$ is recovered from $z$ by advancing to the next odd state $p$ times, so the count is preserved. The first inverse edge and the final $p$ inverse edges have bounded total cost. The middle part tracks every partial sum by [Clock](Clock.md), proving the assertion about the entire pattern.

[Arrival.lean](Relaunch/Arrival.lean) proves the exact shortcut and odd-count identities for concatenation given the two arithmetic identities and residue. [The small checker](check_arrival.py) verifies the congruences, date margins and examples. The time estimate, construction and count are written arguments using the [integer verifier](check_clock.py).

## What a finite test would actually certify

Write $D(x)$ for the time to one, possibly infinite. For any integer $b\ge0$, among starts in the test let $N_b$ count those still missing one after $t+b$ steps. If $M_b$ counts the selected labels prime to three with $D(v)>b$, then
$$
                 M_b\ll N_b(H/Y)^{0.8001}.
$$
This follows by summing the disjoint per-label constructions and using $D(z)=t+D(v)$. The same inequality holds when both counts refer to permanent failures. Thus even $N_b=O(Y^{4/5})$ implies $M_b=0$ for all sufficiently large tested $Y$. Conversely if $M_b=0$, then $N_b=0$. In particular, permitting $Y^{4/5}$ exceptions at the start does **not** permit even one bad label. This explains the difficulty of a failure-only upper bound.

The implication extends to **every odd unit $1<a\le H/K$** for an absolute constant $K$. In fact, the band contains $\gg(H/a)^{2113/2384}$ labels reaching $a$. To see uniformity, use one of the two inverse edges of cost 3 through 8 to choose a nonperiodic odd unit root $r\asymp a$ reaching $a$. At most one lies on the cycle of $a$. Grow the [pressure tree](Pressure.md) at scale $X$ a fixed small multiple of $H$ for placement in the band. Taking $K$ large puts $r$ below the stopping threshold. Keeping the root factor, the lower discounted sum is $\gg(H/a)^{0.875}$ at discount $0.005$ and the upper is $\ll(H/a)^{0.2}$ at discount $0.303$. Hölder, with no time cutoff, and bounded placement multiplicity give the asserted label count. No visit to one can precede an odd target above one. Since a step shrinks by at most two, the finite upper bound would therefore give
$$
              D(a)\le b-\lceil\log_2(0.53H/a)\rceil .
$$

Two further restrictions are available.

* **Control every intermediate time.** Taking $f_i=f$, one may require
  $|(j-i)-c\log_2(T^i z/T^j z)|\le f(Y)$ for all $0\le i<j\le t$, for any fixed function $f(Y)\to\infty$. [Clock](Clock.md) controls the middle part by an absolute constant. The other parts have bounded length, and one step changes the log by at most one. Thus the entire construction passes this additional test eventually.
* **Use a narrower starting interval.** For arbitrary fixed $0<\epsilon\le1$, a single date can be chosen within a bounded number of steps of $\lceil2.03L\rceil$. Take $v_0=3H/4$ as a real reference value. Choose $t,k$ so $2^t v_0/(3^kY)$ lies strictly between $1+\epsilon/3$ and $1+2\epsilon/3$. This takes only a bounded forward shift because multiples of the irrational $\log_3 2$ are dense modulo one and finitely many translates of the open interval in log scale cover the circle. The band $0.75\le v/H\le0.75+0.02\epsilon$ then satisfies (1) with $\eta=\epsilon/4$. The results apply with constants depending on $\epsilon$.
