# A uniform length bound for intervals of opposite outcomes

**Unconditional proof for independent review under [N5011](https://research-crafter.com/p/collatz/map?step=N5011).** The shortcut $T$ halves an even number and sends an odd $x$ to $(3x+1)/2$. A positive integer succeeds if it reaches one. Suppose on a consecutive interval of positive integers of length $L$ we have
$$
        X\ \text{succeeds},\qquad 3^G X-1\ \text{fails permanently}
                  \quad\text{for every }X\text{ in the interval}.       \tag{1}
$$
Here $G\ge1$ is fixed across the interval. No extra powers, image offsets or distributional assumptions are required.

* [Lean](Relaunch/Interval.lean) checks $L<16^G+6^G$ for **all** $G\ge1$.
* An [exact finite certificate](interval_cost.cpp) and the argument below improve this. Put $t=\min(4G-2,\lfloor(17G+66)/8\rfloor)$. Then
$$
               \boxed{\quad L\le 2^t+2^{t-G}-\left\lceil(2^t-1)/3^G\right\rceil-1
                   =O(2^{17G/8}).\quad}      \tag{2}
$$
  This is a bound for every height with an absolute implied constant. The stronger estimate is a written proof with an integer check. Only the first estimate is formalized in Lean.

Both estimates also hold if the two outcomes are exchanged. More generally they apply whenever all starts in the interval share one invariant label and all their partners share a different one. In particular no **fixed** $G$ permits arbitrarily long intervals. In N5011, $G$ grows and its guaranteed interval length can be as small as $2^{cG}$ with a small fixed $c>0$. Ruling out that range remains open.

## A forced contact at the same date

Take $t$ as in (2), or $t=4G$ in the simpler construction. Put $M=2^t$. There is a unique $1\le r<M$ with
$$
               3^G r=Mw+1,
$$
since three is odd. Here $w>0$ and $3\nmid w$. The second arm from $r$ reaches $w$ after exactly $t$ halvings. We construct $1\le v<r$ for which the first arm also reaches $w$ at date $t$, with exactly $G$ odd departures.

For a unit $z$ modulo three, an inverse update of cost $d\ge1$ is
$$
                z'=(2^d z-1)/3
$$
with $z'$ a positive integer. Require $z'$ prime to three except on the last update. It is odd. From $z'$ the first step goes to $2^{d-1}z$ and the next $d-1$ steps to $z$, with just one odd departure. Starting at $w$ make $G$ such inverse updates with cumulative costs $s_1,\ldots,s_G\le t$. The budgets are proved below. Double the final result $t-s_G$ times to get $v$. Direct substitution gives
$$
  0<r-v=3^{-G}+2^t\sum_{i=1}^G 3^{i-1-G}2^{-s_i}
     \le 3^{-G}+2^t(2^{-G}-3^{-G})<2^{t-G}.                            \tag{3}
$$
We used $s_i\ge i$. For every integer $q\ge0$, the low $t$ bits and hence all first $t$ parities of $v+Mq$ are unchanged. Therefore
$$
           T^t(v+Mq)=w+3^Gq=T^t(3^G(r+Mq)-1).                           \tag{4}
$$
In an interval starting at $B\ge1$, take the least $v+Mq\ge B$. It lies in the first $M$ positions. The other index is at most $2^{t-G}-\lceil(2^t-1)/3^G\rceil$ positions further right by (3) and integrality. This proves (2). The two indices in (4) are different. No assertion of a meeting for the two arms from one particular index is necessary.

For example, take $G=2$ and $t=6$. Then $r=57$ and $w=8$. The two inverse updates $8\mapsto5\mapsto3$ cost one each. Four doublings give $v=48$. For every $q\ge0$,
$$
    T^6(48+64q)=8+9q=T^6(9(57+64q)-1).
$$
Thus any 73 consecutive positive integers contain such a pair.

## Four steps per update

For $z\bmod9$ equal to $1,2,4,5,7,8$ respectively, take $d=2,1,2,3,4,1$. In every case $2^d z\bmod9$ is four or seven. This proves the $4G$ budget. On the last update $d=1$ for $z\equiv2\bmod3$ and $d=2$ for $z\equiv1\bmod3$ always suffice, since we no longer need the output to be a unit. This gives $4G-2$.

Lean pads to four steps after **each** inverse update, which also works. The padded unit $u$ has $T^4u=z$ with one odd departure and $3u<16z\le3u+8$. Iteration gives
$$
          3^Gv\le16^G w<3^Gv+16^G.
$$
This guarantees $v<r$ and $r-v\le6^G$. See `interval_back_four`, `interval_back`, `interval_contact`, `interval_meet` and `interval_length`. The file separately proves the elementary $G>2r$ obstruction for the larger families in N5011 using `interval_corner` and `interval_box`, where $r$ there denotes the radius exponent.

## An amortized cost of 17 steps per eight updates

Let $m=3^{14}$. The finite assertion is that a function $P$ on residues modulo $m$, taking integer values in $[0,67]$, satisfies the following. For **every** $z$ prime to three there is a $1\le d\le10$ with $2^d z\bmod9\in\{4,7\}$ and
$$
          8d+P((2^d z-1)/3)\le17+P(z).                                \tag{5}
$$
The arguments of $P$ are reduced modulo $m$. The left side is determined by $z\bmod 3m$, including the division by three. The direct verification tries the ten possible costs for each of the $9{,}565{,}938$ unit residue classes modulo $3^{15}$. The largest intermediate product in this verification is below $2^{34}$ and uses a signed 64-bit integer. Summing (5) for the first $G-1$ updates and allowing two steps for the last gives $8s_G\le17(G-1)+67+16=17G+66$. This proves the other budget in (2) for all gaps.

For reproducibility, [the checker](check_interval_cost.py) builds and runs [the certificate](interval_cost.cpp). Starting with zero prices, the generator raises each price to cover the worst of its three lifts modulo $3m$, using the cheapest available next update on each lift. It scans in reverse order of powers of two for speed. The candidate stabilizes on sweep 302. A separate verification iterates through the ordinary integer residues in order and checks (5) directly. Only the range of the final prices and (5) are used by the proof, so correctness does not depend on a convergence theorem or on the search procedure finding optimal prices.

For comparison, [two runs of powers](IntervalGap.md) and [two independent offsets](BoxBarrier.md) use stronger requirements from N5011 to reduce the remaining range further.
