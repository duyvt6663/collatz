# Multiple restarted jumps at the same date

A large jump on a restart can be detected in the base-three digits of the original integer. Many distinct restarts can give evidence involving just **two adjacent states**.

## Single-date theorem

Suppose one integer $u\equiv9\bmod18$ survives. Write $x_j=F^j(u)$ and $r_i$ for the dates of its consecutive returns to this residue class, including $r_0=0$. Restart $i$ begins at the state $x_{r_i+1}$ after its first odd step. Use $t$ to index the edge from $x_{t+1}$ to $x_{t+2}$.

For each pair of positive integers $L,k$ there exist positive integers $D,B$ with the following property. Take **any** $a,n$ with $n\ge B$ and
$$
r_{a+n}-r_a\le Ln.
$$
At some $r_a\le t<r_{a+n}+D$, more than $k$ distinct restarts from this interval jump by at least $7/100$ on that same physical edge, each at age less than $D$.

Each such restart identifies a three-digit ternary window in each of $x_{t+1}$ and $x_{t+2}$. At least one of its two windows is neither 000 nor 222. In either integer, the windows of the different restarts are pairwise disjoint and lie within the lowest $2D+3$ ternary digits. Consequently more than $k$ such disjoint witnesses occur in the pair, and at least $\lceil(k+1)/2\rceil$ lie in one integer.

This requires an upper bound on average spacing only on the tested interval. It imposes no fixed upper bound on individual gaps. If the return times have positive upper Banach density, intervals meeting a common bound $L$ occur arbitrarily far out with arbitrarily large lengths, so these simultaneous counts are unbounded.

## Why the windows detect jumps

At an edge of a reading with scale $P=27\cdot3^e$, the current base is the remainder of the physical integer $x$ modulo $P$. This follows by following the actual quotient in the lift. The restart link gives the same identity for the original lift's base, even before assuming an ordinary survivor. Thus
$$
\left\lfloor27\frac{x\bmod P}{P}\right\rfloor
=\left\lfloor x/3^e\right\rfloor\bmod 27.
$$
This is the three-digit ternary window beginning at position $e$, numbering from zero. The analogous formula uses scale $3P$ or $9P$ after the edge.

If both windows are extreme then the normalized bases both lie in $[0,1/27)$ or both lie in $[26/27,1)$. Switching between these two intervals would require a jump larger than $25/27$, whereas the row formulas bound every jump by $7/8$. In the same interval the change is below $1/27<1/24$. Thus any jump of at least $1/24$ gives a witness. Also the single input window 111 forces a jump of at least $1/24$ on its own. Indeed then the ratio $r$ lies in $[13/27,14/27)$. In row B the change is $|d-7r|/8\ge (10/27)/8>1/24$. In row A it is at least $13/54-1/(6P)>1/24$.

Every intervening BA contributes at least three to the ternary exponent. This separates the windows of two return readings, as they follow exactly the same subsequent rows. The exponent increases by one or two per row, establishing the claimed bound on digit positions. See [Trits.lean](Relaunch/Trits.lean) and [Aligned.lean](Relaunch/Aligned.lean).

## Why many jumps occur on one edge

The earlier uniform result for consecutive returns gives a finite horizon $D$ by which at least half of the $n$ readings have $2((L+1)k+1)$ jumps of size at least $7/100$, once $n$ is large enough. Enlarge the lower bound on $n$ to include $D$. There are at most $Ln+D\le (L+1)n$ available edges. Counting pairs of readings and edges shows that one edge has more than $k$ such jumps. See [Coincidence.lean](Relaunch/Coincidence.lean), theorem `Frequent.simultaneous`. The integrated witness statement is `single_date` in Aligned.lean.

The [finite check](check_trits.py) follows all 1,024 row words of length ten and six longer examples as ordinary integer prefixes. It tests 61,598 aligned edges and finds a finite case with 120 simultaneous jumps of size at least $7/100$.

These witnesses concern low digit windows with different scales. They can all coexist with a tiny normalized jump at the original, much larger scale. Nothing here rules out either the sparse-return case or that remaining discrepancy of scales.

## Where the uniform horizon comes from

For completeness, [`actual_series`](Relaunch/Returns.lean) constructs the consecutive readings of a survivor and proves `Frequent`. The main steps are as follows.

1. In a sufficiently long interval without $7/100$ jumps, the candidate centers either repeat or alternate. The alternating case forces divisibility by growing powers of two and has a bounded length. Repeated centers persist, and a long enough persistent run must be at an endpoint. [JumpHorizon](Relaunch/JumpHorizon.lean) makes this quantitative.
2. Endpoint digits give a signed coordinate, $b$ for zero digits or $b-P$ for maximal digits. Two widely separated readings that stay in this regime for a sufficiently long overlap would have equal signed coordinates by divisibility. Their magnitudes are incompatible by growth. See [Overlap](Relaunch/Overlap.lean).
3. The same growth and divisibility estimates bound the distance to the next BA inside such a quiet segment. This turns separation in physical time into a bound on how many quiet readings can lie in each block of consecutive returns. See [RestartBA](Relaunch/RestartBA.lean) and [Separate](Relaunch/Separate.lean).
4. To go from $k$ jumps to $k+1$, discard the readings failing the earlier deadline and those remaining quiet on a new interval starting at that deadline. Each discarded fraction can be made arbitrarily small, uniformly in the start of the block. [Few](Relaunch/Few.lean) supplies the induction.
