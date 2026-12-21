# Two possible dates for the final jump

Suppose one integer $u\equiv9\bmod18$ survives forever under the [partial map](README.md). Put $X=F(u)\ge13$, $x_t=F^{t+1}(u)$, and let the original reading start at $x_0=X$. Write $P_t$ for its scale and $W_t$ for the product of widths strictly before edge $t$. Restart after BA at offset $d$, or at $d=0$. Put $m=P_d/27$.

**Theorem.** Find the unique edge $t\ge d$ with
$$
 27W_t\le12m(X-1)<27W_{t+1}.
$$
The restart jumps by at least $1/24$ at age $t-d$. Its last such jump is at age $t-d$ or $t-d+1$. Thus the row sequence and the original start locate the final jump to within one edge, uniformly over all restarts.

## Proof

For all $i$ the following estimates refer to the same integer orbit.
$$
 P_i(X-1)\le27W_i(x_i-1),\qquad 27W_i x_i\le P_i X.
$$
At zero both are equalities. Each step preserves them because $f(x-1)\le w(F(x)-1)$ and $wF(x)\le fx$, using the width and scale factor of the actual row. This is [`Reads.bounds`](Relaunch/Window.lean).

At any $i\ge d$ the restart scale is $Q=P_i/m$. If $27W_i>mX$ then $x_i<Q$ by the second estimate. The restarted base is exactly $x_i$, since the integer has that base as its residue modulo $Q$. The row therefore uses digit zero. The absolute change is
$$
 \frac{3x_i+1}{6Q}\quad\text{on A},\qquad
 \frac{7x_i}{8Q}\quad\text{on B}.
$$
A jump occurs precisely when $Q\le12x_i+4$ on A or $Q\le21x_i$ on B. This gives two implications, formalized in [`Link.test`](Relaunch/Window.lean).

* If $mX<27W_i\le12m(X-1)$, then $Q\le12(x_i-1)$ by the first estimate. A jump is forced.
* If $27W_i>21mX$, then $Q>21x_i$ by the second estimate. The edge is quiet.

Since $w\le f$, $27W_d\le P_d=27m\le12m(X-1)$. The widths are at least two, so the stated crossing exists and is unique. As $W_{t+1}\le8W_t$,
$$
 27W_t>\tfrac{12}{8}m(X-1)>mX .
$$
This forces the jump at $t$. For every $i\ge t+2$,
$$
 27W_i\ge 2\cdot27W_{t+1}>24m(X-1)>21mX
$$
since $X\ge13$. This proves [`Link.two_dates`](Relaunch/Window.lean). It also proves that **any** restarted jump on an ordinary survivor must satisfy $W_i/m\le21X/27$.

## Finite check and scope

[check_window.py](check_window.py) realizes all 65,536 words of length 16 as ordinary integer prefixes, then follows up to 20 more legal steps. Across the original readings and their BA restarts it observes 29,651 crossings. Where both candidate edges were available, 17,038 had a jump only at the first candidate and 2,180 had jumps at both. These are finite observations. They do not show that either outcome occurs on an infinite survivor.

The theorem gives a specific obstruction to using jump counts alone. For a fixed ordinary survivor the dates move out with $d$, but their width relative to the multiplier stays bounded in terms of $X$. The [delayed transfer](TransferLink.md#how-far-back-a-jump-can-be-forced) would contradict survival if one could force this ratio to be unbounded independently of the assumed integer realization.
