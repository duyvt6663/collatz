# Forcing a jump beyond the two possible dates

[The two-date bound](Window.md) is automatic on a continuing ordinary orbit. A useful contradiction has to come from a second constraint. Here the second constraint is a match between two stretches of the same symbolic reading. This works on a finite prefix and does not require guessing the initial integer that realizes it.

## A test using just three integers

Suppose the same $L$ consecutive rows start at positions $a<b$, counting from zero after the forced A. Put $X=F(u)$ for a proposed ordinary start. If
$$
 \boxed{2^{b+L}\ \ge\ 5376 X\,3^b,}
$$
then this symbolic reading jumps strictly **after both candidate edges**, before the match finishes. Hence these rows cannot come from a single surviving $u$. This is [`Path.past_pair` and `Reads.no_long_match`](Relaunch/Beyond.lean).

For example, suppose $[d,2d)$ has period $r$ with $0<r<d$. Take $a=d$, $b=d+r$, $L=d-r$. A single match with $4^d\ge5376 X\,3^{d+r}$ suffices. Thus for fixed $X$ any period at most $d/4$ on such an interval is impossible for all sufficiently large $d$. The test does not require a BA restart at $d$ or an assumption that these patterns have positive density.

## A finite test

Use the [lift](README.md) from $(13,27)$. In this section all dates are local to the reading under test. Let $V_i$ be the product of the widths before edge $i$, and $P_i$ the scale at that node. Pick $a<b$ and $n>b$. Assume
$$
 q_{a+i}=q_{b+i}\quad(0\le i<n-b),
$$
where $q_i$ denotes the chosen **row**. The words can overlap. For any cutoff $1\le k<n$,
$$
 \boxed{\quad V_n/V_k\ge7P_b\quad\Longrightarrow\quad
 \text{some edge in }[k,n)\text{ jumps by at least }1/24.\quad}
$$

This is [`Path.repeat_forces`](Relaunch/Beyond.lean). The proof below applies to every finite row word, even when it belongs to no single infinite integer orbit.

Now suppose this reading is a restart at physical offset $d$ with multiplier $m$. In the original notation $V_j=W_{d+j}/W_d$. For a candidate integer $u\equiv9\bmod18$ with $X=F(u)$, choose $k$ with
$$
 27W_{d+k}>21mX.
$$
The forced jump violates the ordinary upper bound. If one specifically wants an edge strictly beyond both candidates, take $d+k$ at least two edges after the crossing, which guarantees the strict inequality. [`Link.repeat_excludes`](Relaunch/Beyond.lean) proves the contradiction under the stated row agreement with $u$.

One can also work without a candidate integer. Whenever $P_N^{\rm original}\ge113$ and $W_{d+k}\ge2mW_N$, the match forces a jump of the original reading somewhere in $[N,d+n)$. This is [`Link.repeat_transfer`](Relaunch/Beyond.lean), using [delayed transfer](TransferLink.md#how-far-back-a-jump-can-be-forced). In particular, on a single branch with $V_n/P_b$ unbounded over such matches, jumps occur arbitrarily late. See `WideRepeats.recurrent`.

## Why a quiet ending gives a small signed integer

Suppose every edge $k,\ldots,n-1$ is quiet. On each edge put $c=7h$ for A and $c=h$ for B, with $h$ the lift digit. At scales at least 81 the [center estimates](TransferLink.md#how-far-back-a-jump-can-be-forced) give a common $c\in\{0,\ldots,7\}$ on this interval. Scales already reach 81 at edge 1. Thus $7h_i=(w_i-1)c$ on the whole quiet interval. This includes the intermediate centers possible on a run of B.

Put $e_n=-c$ and work backward by $e_i=7h_i+w_i e_{i+1}$. Then $e_k=-c$. Since $0\le h_i<w_i$,
$$
 -7V_k\le e_0\le7V_k-7.
$$
At every node define the signed integer $z_i=7b_i+P_i e_i$. The edge identities cancel the digits and give
$$
 2z_{i+1}=3z_i-7\text{ on A},\qquad 8z_{i+1}=9z_i\text{ on B}.
$$
In particular $z_0=91+27e_0\equiv10\bmod27$ and $|z_0|+7\le189V_k$. This is [`Path.quiet_model`](Relaunch/Beyond.lean). Introducing the factor seven lets the same signed calculation handle every center.

## The contradiction from a match

The initial residue puts $z_0$ strictly above seven or strictly below zero. Every legal step preserves that side and strictly increases the absolute value. Thus
$$
 0<|z_b-z_a|\le|z_b|.
$$
Over the matching words the affine translations cancel. Their common slope has denominator $V_n/V_b$ and numerator a power of three. Since both endpoints are integers, $V_n/V_b$ divides $z_b-z_a$.

On a row of scale factor $f$ and width $w$ one has $w(|z_{i+1}|+7)\le f(|z_i|+7)$. Telescoping to $b$ gives
$$
 V_n\le V_b|z_b|<V_b(|z_b|+7)
 \le(P_b/27)(|z_0|+7)\le7P_b V_k.
$$
This contradicts the width hypothesis. The supporting lemmas are `Adjusted.strict`, `Adjusted.matches` and `Adjusted.height`.

## Getting the explicit constant

The stronger width bound above yields the three-integer test without measuring the widths of the matched rows. Since $f/w\le3/2$ and each row has width at least two,
$$
 2^b P_b\le 27\cdot3^b V_b,\qquad V_{b+L}\ge 2^L V_b.
$$
It suffices that $2^{b+L}\ge 7\cdot27 V_k\,3^b$. That inequality also forces $k<b+L$. At the original crossing $t$, $27V_t\le12(X-1)$. Choose $k=t+2$. Each of these two widths is at most eight, so
$$
 7\cdot27 V_{t+2}\le7\cdot64\cdot12 X=5376 X.
$$
This proves the test. Formally `Path.past_pair` needs only $27V_t\le12X$ and the match. Its conclusion is a jump in $[t+2,b+L)$ on the same reading. The survivor hypothesis enters when `Reads.no_long_match` invokes the two-date theorem to rule out that jump.

## Scope and checks

[check_repeat.py](check_repeat.py) checks 273,846 pairs of starting positions and 9,108 qualifying cutoffs, covering all eight quiet centers. It also tests 315 symbolic paths with a restart, a prescribed candidate height, and a forced jump beyond that candidate's cutoff. These are tests of the implication. An actual legal orbit meeting both premises is precisely what the proof forbids.

The [extension to several separated intervals](Pieces.md) uses the Subspace Theorem and is a written argument. [Finite ordinary examples](BeyondWindow.md) show why the mere passage of time after earlier windows cannot replace the structural hypothesis. Neither result proves that every infinite candidate must have a sufficiently long match or a sufficiently economical decomposition.
