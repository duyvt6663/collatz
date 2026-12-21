# Accounting for the signs and for meetings together

This section strengthens [the shared-shift bound](ShiftBarrier.md) using [N3330](https://research-crafter.com/p/collatz/map?step=N3330). In the same notation, write $z=(G-3r)_+/\sqrt w$. Then
$$
    \Pr(s\text{ good})\le
       \Phi(\sqrt\mu\,z)+\Phi(\sqrt{13/4}\,z)-1+o(1).                \tag{3}
$$
In particular the upper bound tends to zero if $G\le3r+o(\sqrt w)$. The same proof with $2r$ in place of $3r$ dispenses with the lattice lemma.

Use the two chosen arms after $t$ prescribed steps in that proof. Given the fractional part and the low residue, $n=w+1-t$ fair bits remain. The left current value has odd slope in the unexposed quotient and is uniform modulo $2^n$. The other value is $3^g$ times the left value plus an integral offset $b$ with $\log(2+|b|)=O(\sqrt n)$, where $g=G-r-t\ge0$. This follows by inserting the two permitted offsets in the odd and even prefix formulas, as in [BoxBarrier](BoxBarrier.md). We claim that the probability these two arms have opposite labels is at most
$$
                2\Phi\left(\sqrt{13/4}\,g/\sqrt n\right)-1+o(1).   \tag{4}
$$

## The time needed for the gap to move

Use the [N3330 gap walk](https://research-crafter.com/p/collatz/map?step=N3330) until its first visit to zero. At a positive gap $k$ the right value is $3^k$ times the left plus $c$. An odd offset gives an immediate fair move to $k+1$ or $k-1$ with respective new offsets
$$
                  (3c+1)/2,\qquad (c-3^{k-1})/2.
$$
With $s(k)=\nu_2(3^k-1)$, the conditional waiting time through the next move has mean at most $s(k)+2$ and second moment $O((s(k)+1)^2)$. Indeed at valuation below $s(k)$ every agreement lowers the valuation by one. At or above $s(k)$ the wait to reach valuation $s(k)-1$ is geometric of mean two, by the two equally likely agreement updates. Use extra independent bits for the clock estimate only.

Two savings apply at successive moves. They depend on the incoming direction, which is a fresh fair sign just before the departure from the previous level.

* From an even level, exactly one of the displayed offsets is odd. This follows since their doubled difference is $2c+1+3^{k-1}\equiv2\pmod4$. On that sign the next wait at the odd level is one, saving two relative to $s(k\pm1)+2=3$.
* From an odd level, the first displayed offset minus three times the second is $(1+3^k)/2$, of valuation one. Either both offsets are odd or one has valuation exactly one and the other has valuation at least two. Thus at least one choice gives a next wait of at most two, saving at least three at the positive even level, where $s(k\pm1)\ge3$. If the choice ends at zero there is no next wait.

For a fixed $p\asymp n$ let $k_j$ be the gap after $j$ moves, with fresh fair signs appended after absorption. Stop counting actual waiting time at absorption. We show that the first $p$ moves, or the earlier absorption, consume at most
$$
                         (13/4)p+o(p)
$$
bits except with probability $o(1)$. First, the total of the baseline means is at most $(9/2)p+o(p)$. For this bound on the padded walk use
$$
 \widetilde s(k)=1+\mathbf1_{2\mid k}
            +\sum_{l\ge1,\,2^l\le 2p}\mathbf1_{2^l\mid k}.
$$
It agrees with $s(k)$ for every positive visited level, since $g+p\le2p$ eventually, $s(k)=1$ on odds and $s(k)=2+\nu_2(k)$ on evens. Exactly half the levels are even up to rounding. The sum of the divisibility terms over $j<p$ is at most $p+o(p)$ with high probability. Indeed for each power $q=2^l\le p^{1/4}$, the function $a(q-a)/q$, $a=k\bmod q$, has mean increment $\mathbf1_{q\mid k}-1/q$ and bounded increments. The martingale bound gives at most $p/q+q+p^{2/3}$ visits to multiples of $q$ simultaneously, except with probability $o(1)$. For larger powers use the bound for the largest small power, repeated $O(\log p)$ times. Summing proves the assertion.

Select one favorable sign before each move, using the two savings above, and choose arbitrarily on padded moves. The indicators of choosing that sign are fresh fair bits. Thus on arrivals indexed by $1,\ldots,p-1$ the total saving is at least $(2+3)p/4-o(p)$ with high probability, since the departure parity alternates. Even on padded steps the baseline minus its assigned saving remains nonnegative and so dominates the actual waiting time zero. Finally the sum of the waits minus their conditional means at the respective arrival times has second moment $O(p\log^2 p)$ by martingale orthogonality and the clock moment bound. Hence it is $o(p)$ with high probability. This proves the claimed time estimate.

## Returning to the original labels

Fix $0<\eta<1/4$ and take $p=\lfloor(1-2\eta)n/(13/4)\rfloor$. Thus the chance of no visit to zero by date $\lfloor(1-\eta)n\rfloor$ is at most the survival probability through $p$ simple random walk moves plus $o(1)$. By reflection and the normal approximation this is $2\Phi(g/\sqrt p)-1+o(1)$. For $g=0$ there is already a visit.

At the first such visit, except on probability $o(1)$, the current offset has log size $O(\sqrt n)$. Indeed for each trajectory all prefix slopes and additive terms are at most $n^{10}$ outside probability $O(n^{-4})$, by the square-root moment estimate of [N4804](AcrossScales.md). At zero gap the initial linear terms cancel, leaving at most $n^{10}(|b|+2)$ in absolute value. Check these bounds only through the stopping date. By N3330, restarting at gap zero with at least $\eta n$ bits still available costs $O_\eta(n^{-1/4})$ for nonmeeting. The calculation with padded signs was just a bound on the probability of no early visit. No restriction on future signs is imposed at the restart. Letting $\eta$ decrease to zero proves (4).

Finally the probability of a positive difference is half the sum of the absolute disagreement probability and the signed mean. Combine (4) with the signed upper $2\Phi(\sqrt\mu\,g/\sqrt w)-1+o(1)$ from the shared-shift proof, recalling $n=w+O(\sqrt w)$. Let the lattice slack decrease to zero as there. Every good shift gives a positive difference, proving (3).
