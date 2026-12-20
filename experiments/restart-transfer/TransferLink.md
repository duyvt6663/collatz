# The arithmetic of changing the starting return

Use the two rows A and B with respective widths 2 and 8. The digit at a node $(b,P)$ is the unique $h$ in the chosen width for which $b+Ph$ is odd in A or divisible by eight in B. The new node is $((3(b+Ph)-1)/2,3P)$ or $(9(b+Ph)/8,9P)$. All paths start at $(13,27)$ and satisfy $2\le b<P$.

Let $q$ begin at position $d$ of $p$, where $d=0$ or the preceding two rows are BA. Use $(b_j,P_j)$ for $p$ and $(a_i,Q_i)$ for $q$. They read the same rows at $j=d+i$. Call their digits $h_{d+i}$ and $k_i$, and the common width $w_i$.

## Exact transfer

There is a unique positive multiplier $m$ and a unique sequence $0\le c_i<m$ such that
$$
P_{d+i}=mQ_i,\qquad b_{d+i}=a_i+Q_i c_i,
\qquad w_i c_{i+1}+k_i=c_i+m h_{d+i}.
$$
Here $m=3^E$ with $E$ equal to the number of As plus twice the number of Bs before the restart. In particular $3^d\le m\le9^d$.

**Proof.** After B the base and the scale are divisible by nine, since the scale is multiplied by nine and the new base is nine times an integer. The next A thus gives $2b_d+1\equiv0\pmod{27}$ and $27\mid P_d$. It follows that $b_d=13+27c_0$ and $P_d=27m$. This also holds at date zero. Each common row multiplies both scales by the same factor.

Suppose the base relation holds at $i$. The original row applies its step to $a_i+Q_i(c_i+mh_{d+i})$. Because $Q_i$ is odd, the residue class of $c_i+mh_{d+i}$ modulo $w_i$ must be $k_i$. The quotient is $c_{i+1}$. Substitution gives $b_{d+i+1}=a_{i+1}+Q_{i+1}c_{i+1}$ and the scale bound forces $c_{i+1}<m$. Uniqueness follows by cancellation.

## Why transfer changes jump sizes

Put $r_j=b_j/P_j$ and $s_i=a_i/Q_i$. The base identity says $mr_{d+i}=c_i+s_i$. Thus $s_i$ is the fractional part of $mr_{d+i}$, and
$$
 m(r_{d+i+1}-r_{d+i}) = (s_{i+1}-s_i)+(c_{i+1}-c_i).
$$
One cannot discard the integer change of carry. In particular, whenever $h_{d+i}=0$, the restart digit $k_i$ is simply the residue of $c_i$ modulo $w_i$, with $c_{i+1}=\lfloor c_i/w_i\rfloor$. This can trigger a jump on the restart while consuming only the previous carry.

## Three readings of one path

A second restart from $q$ after $e$ further rows contributes multiplier $n$ and carries $f_i$. The direct restart from $p$ at $d+e$ has multiplier $mn$ and carries
$$
 n c_{e+i}+f_i.
$$
This follows by substituting the later pair of base and scale equations into the earlier pair. Consequently multiplying the normalized jump backwards through many restarts accumulates one exact mixed-radix carry. Intermediate readings cannot be counted as independent evidence of a large jump in the first reading.

## How far back a jump can be forced

Write $W_i$ for the product of widths strictly before original edge $i$. If a restart jumps by at least $1/24$ at age $j$, put $t=d+j$. Take **any** $i\le t$ with $P_i\ge113$ and $W_t/W_i\ge2m$. Then the original reading must jump by at least $1/24$ at some edge in $[i,t]$. The scale requirement holds for every $i\ge2$. See [`Link.backward`](Relaunch/BackJump.lean).

Suppose instead that every original edge from $i$ through $t$ is quiet. For each edge let $a=7h$ on A and $a=h$ on B. With $r,r'$ the two ratios, direct substitution gives
$$
 |21r-3a|<2,\qquad |21r'-3a|<1.
$$
Two adjacent quiet edges thus have identical $a$ since distinct multiples of three are separated by at least three. See [`tiny_center` and `same_center`](Relaunch/DigitLift.lean).

For this common $a$ define $E=|7b-aP|+7$. The first edge has $3E<2P$. In row A, quiet implies $|7b-aP|<7P/12+7/3$, so $P>112$ suffices. On B it gives $|7b-aP|<P/3$. The row formulas give $wE'\le fE$, with $f=3$ or $9$. Iteration up to the input of edge $t$ gives
$$
 3(W_t/W_i)E_t<2P_t.
$$
As $P_t=mQ_j$, the width assumption gives $3E_t<Q_j$.

Now $k=ma-7c_j$ is an integer with $|7s_j-k|<1/3$, so $0\le k\le7$. By the carry equation, on B the restarted digit is $k\bmod8$, hence $k$ itself. On A, $k$ is a multiple of seven and the carry equation modulo two identifies $k/7$ as the restarted digit. On B the normalized jump is $|7s_j-k|/8<1/24$. On A it is at most $|7s_j-k|/14+1/(6Q_j)<1/24$ since $Q_j\ge27$. Either contradicts the restarted jump.

For a fixed offset, after the initial scale requirement is met, a lookback of $\lceil\log_2(2m)\rceil$ edges suffices. This gives [`Restart.pull_recurrence`](Relaunch/BackJump.lean). For varying offsets, it suffices that $W_t/m$ be unbounded on restarted jump dates, by taking $i$ arbitrarily late in the theorem. There is also a sufficient condition depending only on the two dates. Since $f/w\le3/2$ and each width is at least two,
$$
 \frac{W_t}{m}\ge\frac{2^t}{3^d}.
$$
[`Path.transfer`](Relaunch/BackJump.lean) proves this version for positive restart offsets.

[check_transfer_link.py](check_transfer_link.py) checks the carry identities and composition on all 16,384 words of length 14. [check_backjump.py](check_backjump.py) tests 205,298 restarted jumps. At 15,714 aligned dates the original is quiet. In 29 of those cases a lookback satisfies the width test and recovers a previous original jump.
