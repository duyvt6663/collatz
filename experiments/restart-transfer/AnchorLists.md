# How many survivors can one last return explain?

**For independent review under [N4393](https://research-crafter.com/p/collatz/map?step=N4393).** There are two counts. Keeping only actual predecessors brings the upper bound down from quadratic to linear in $\log K$. Both orders are attained, even after a deletion, for every sufficiently large $K$ at the depths specified below. All the examples we construct eventually stop. A constant bound at some greater depth remains open.

Use the partial map $F$ with rows A, $x\mapsto(3x-1)/2$ for odd $x$, and B, $x\mapsto9x/8$ for $8\mid x$. It stops on the three other even residue classes modulo eight. A return means an integer $9\bmod18$. Set
$$
 c=8/5,\quad X=K^c,\quad L=\log_2 K,\quad
 \beta=\log_2 3,\quad\alpha=\beta-1,\quad\theta=\alpha/\beta .
$$
Take an integer $K\ge2$ and a return $K<y\le X$ completing $n$ rows. The **rounded list** counts distinct returns completing $n$ rows of the form
$$
 x=\lceil y/\lambda\rceil,\quad
 \lambda=3^E/2^D\le(y-1)/K,\quad
 E=a+2b,\quad D=a+3b,\quad a,b\in\mathbb N_0 .
$$
The **genuine list** keeps only entries that reach $y$, including $y$ itself. In either list allow deletion of one arbitrary $[R,RK^\tau]$, where $\tau=3/320$, or take $\tau=0$ for no deletion or deletion of one point. The choice may depend on the list.

## Why one path matters

Every step above one strictly increases the state. By [the weighted argument](Weights.md), even one permanent survivor above one forces, for every sufficiently large $K$, a last return $y$ in the band with a count of **genuine** entries tending to infinity as $K$ grows, uniformly over depths and deletions. Indeed the proof there uses only returns on this same path. Thus one fixed cap on all genuine lists at one chosen depth per $K$, along any unbounded sequence of $K$, would exclude every such survivor. This concerns the shortcut blocks $1,110$. [An unrestricted inverse search](Inverse.md) explains where other Collatz histories can first do better. [A separate counting argument](Local.md) shows how one hypothetical survivor would force many ordinary predecessors outside this entire list.

* There are $O(L^2)$ rounded entries since $\lambda\ge(9/8)^{a+b}$. [Long runs](Heavy.md) give sharper bounds for entries with a high power of two in $x-1$ or three in $x$.
* Invert A at $z\equiv1\bmod3$ and B at $9\mid z$. The images are disjoint. Follow this single chain down from $y$ until the rule fails or the chain leaves the band. By [rounding](Relaunch/Anchor.lean) this gives exactly the genuine list upon retaining returns. Every earlier entry inherits $n$ rows from $y$. For $q$ genuine entries before deletion,
$$
 (27/16)^{q-1}K\le y-1 .
$$
  Two consecutive returns require at least an A and a B, each increasing the state minus one by at least its slope factor. [ChainCap](Relaunch/ChainCap.lean) verifies injectivity and the inequality for linked entries. [The refined bound](Predictions.md) subtracts a quantity tending to infinity from the resulting worst-case logarithmic ceiling. It also shows that a fixed bound just on errors of a finite-state predictor would suffice.

## A necessary depth even for genuine lists

Put $V=(c-\tau/\theta)L-n$. For any positive integer $n$ with $V$ sufficiently large, there is a last return
$$
 7X/8<y<15X/16
$$
that completes **exactly** $n$ more rows and has at least $\lfloor V/20\rfloor+1$ genuine entries remaining after **any** allowed deletion. Its first step leaves the band. The constants are uniform in $n,K$.

Consequently, along any unbounded sequence on which a fixed cap works for every anchor, the chosen depth must satisfy
$$
 n(K)\ \ge\ (c-\tau/\theta)\log_2 K-O(1).
$$
Depth zero is also excluded for large $K$ since the examples at depth one qualify. The coefficient is $1.6$ without deletion and about $1.57459833$ with the allowed interval. This lower bound makes no assertion of sufficiency at or beyond that depth.

### Prescribe the past and the exact end

Set $m=\lfloor V/20\rfloor$ and $a_*=\lceil\tau L/\alpha\rceil+1$. Prescribe $2m+1$ blocks $A^a B$ ending at $y$. The middle block uses $a_*$, while each of the other $2m$ exponents may independently be one or two. Require the initial state to be a multiple of nine.

A sufficient congruence for the endpoint is a single class modulo $3^{E_*}$, where
$$
 E_*=2+\sum_{\rm blocks}(a+2)\le8m+a_*+4 .
$$
Indeed from multiples of nine each A selects one of two indices in the current progression and multiplies its stride by three. Each B selects one of eight and multiplies the stride by nine. Equivalently prepend one B and apply [the backward history lemma](Relaunch/Past.lean). All inverse states of a positive endpoint are positive. Choose also
$$
 y\equiv1+2^n(3^n\bmod4)\pmod{2^{n+2}}.
$$
For $y=1+2^nt$ this gives $j$ steps of A ending at $1+3^j2^{n-j}t$ for $j\le n$, with the final state $2\bmod4$. The combined modulus by the Chinese remainder theorem has base-two logarithm at most
$$
 n+\tau L/\theta+8\beta m+O(1)
 \le cL-(1-8\beta/20)V+O(1).
$$
Hence it fits strictly inside the interval of length $X/16$. The finite congruence and exact stopping assertions are checked in Lean by `past_class`, `exact_stop` and `prescribe`.

Each block boundary is an odd multiple of nine, including $y$ since $n\ge1$. The total slope is at most
$$
 (81/32)^{2m}(9/8)(3/2)^{a_*}
 \le 2^{(\tau+(2c/20)\log_2(81/32))L+O(1)}
 \le 2^{0.23 L+O(1)}.
$$
The first block boundary is at least $y$ divided by this slope, hence exceeds $K$. If $x,x'$ bound the middle block, then
$$
 x'\ge1+(27/16)K^\tau(x-1)>K^\tau x .
$$
One interval cannot intersect the spans of both groups of $m+1$ boundaries. One group lies entirely on one side of the deletion. Each group reaches $y$, and every exhibited path terminates.

### Removing common run pairs still leaves many entries

At the start of an ordinary block other than the first, the [pair of run lengths](Predictions.md) is $(1,a)$. Indeed the preceding B acted on an A output prime to three, and the current A run has length exactly $a$. In each group take the last $M=m-1$ ordinary block starts. Their labels can be any binary word on $(1,1),(1,2)$.

For any state budget $s\ge1$ with $s\log(s+1)=o(M)$, for all sufficiently large $M$ these two words can be chosen so that **every** deterministic predictor with at most $s$ states makes more than $M/4$ errors on each intact word, even if chosen afterwards. On binary inputs replace any other output by a fixed binary one, which cannot increase the number of errors. Pad to $s$ states. There are at most $s\,2^s s^{2s}$ choices of initial state, outputs and transitions on binary inputs. From the machine and the positions of errors we can reconstruct the word. Thus at most
$$
 s\,2^s s^{2s}\sum_{j\le M/4}\binom Mj=o(2^M)
$$
words admit so few errors, using $\sum_{j\le M/4}\binom Mj\le 3^{M/4}(4/3)^M$. One group survives intact, so this also works with a restart after deletion. It includes the strategy of removing every occurrence of the most frequent pair. This counting argument does not cover all growing state budgets.

## The rounded list can fill a two-dimensional grid

Fix any $0<\sigma<c-\tau/\theta$. At depth $n=\lfloor\sigma L\rfloor$, for **every** sufficiently large $K$, one last return has both $\Omega(L^2)$ rounded entries and $\Omega(L)$ genuine entries after **any** allowed deletion. This matches both upper bounds in order. Even imposing both rounding identities from [N4393](Weights.md) does not improve the first order. Again, all exhibited paths stop.

### Choose a block and an anchor

For a large fixed integer $h$ write
$$
 d_0=h+3,\quad e_0=h+2,\quad
 \ell=\log_2((3/2)^h\,9/8),\quad \theta_h=\ell/(\beta e_0).
$$
Choose $h$ and positive constants $u,w$ with
$$
 \tau<u\theta_h<c-1,\qquad w(h+1)/d_0>\sigma,\qquad u+w<c .
$$
This is possible since $\theta_h\to\theta$ and $(h+1)/d_0\to1$. Set $E_*=\lfloor uL/\beta\rfloor$, $r=\lfloor wL/d_0\rfloor$, $N=rd_0$. The affine fixed point of $A^h B$ is $P/Q$, with
$$
 P=9(3^h-2^h),\qquad Q=P+2^h .
$$
Here $0<P<Q$ and $Q$ is prime to six. For an integer $x$ with $Qx=P+2^{d_0}t$, $t$ a positive integer, the block is legal and
$$
 QF^{h+1}(x)=P+3^{e_0}t .
$$
Indeed $Q(x-1)=2^h(8t-1)$ allows $h$ odd steps. The resulting state multiplied by $Q$ is $8(3^h-2^h+3^ht)$, allowing B. See [the Lean block identities](Relaunch/Blocks.lean).

Choose a positive integer $H$ such that
$$
 y=\frac{P+2^N3^{E_*}H}{Q}\in(7X/8,15X/16)
 \quad\text{is integral},\qquad
 P+3^{E_*+re_0}H\equiv2Q\pmod4 .
$$
These conditions on residues specify one class of $H$ modulo $4Q$. The step in $y$ is $4\cdot2^N3^{E_*}=o(X)$. Thus $y$ exists, is an odd multiple of nine and leaves the band at its first A. It completes $r$ blocks, hence at least $n$ rows, then stops at a state $2\bmod4$.

### Populate the grid

Use pairs $a,b\ge0$ both multiples of the fixed integer $J=2d_0\varphi(Q)$, with $E=a+2b\le E_*-2$ and $D=a+3b$. Then $2^D\equiv3^E\bmod Q$. Consequently
$$
 x=\frac{P+2^{N+D}3^{E_*-E}H}{Q}
$$
is an integer return. For $\lambda=3^E/2^D$,
$$
 x-y/\lambda=(P/Q)(1-1/\lambda),\qquad
 x=\lceil y/\lambda\rceil=1+\lfloor(y-1)/\lambda\rfloor .
$$
We will select only slopes with $\log_2\lambda/L$ bounded strictly below $c-1$, so $\lambda\le(y-1)/K$ and $x>K$. Distinct pairs give distinct entries by uniqueness of the exponents of two and three. Each $x$ completes $r+D/d_0$ blocks. At that time the state multiplied by $Q$ is
$$
 P+3^{E_*-E+(r+D/d_0)e_0}H .
$$
This agrees with the anchor's terminal numerator modulo four, since both $E$ and $D/d_0$ are even. Thus this path also stops. It reaches $y$ precisely when $(a,b)=(hi,i)$ for an integer $i\ge0$. Only block boundaries can be returns, since A outputs are prime to three. After $i$ blocks, comparing $Qx-P$ transported to that boundary with $Qy-P$ forces $D=id_0$ and $E=ie_0$, which are also sufficient. [Grid](Relaunch/Grid.lean) checks the finite rounding, continuation and reachability implications.

In coordinates $(a/L,b/L)$ choose two small open boxes about points $(ht,t)$ with $0<t<u/(\beta e_0)$. On this line the normalized log slope is $\ell t$, ranging from zero to $u\theta_h$. Choose the boxes with slope ranges separated by strictly more than $\tau$, preserving strict margins in $E/L<u/\beta$ and $\log_2\lambda/L<c-1$. Each box contains $\Theta(L^2)$ grid sites and $\Theta(L)$ sites on the line, since $J$ is fixed. The two sets of values $x$ are separated by a factor greater than $K^\tau$ for large $K$ by the strict slope gap and rounding error below one. One deletion leaves a whole box untouched.

## Reproducible checks and remaining question

[Exact examples](check_anchors.py) include all 256 choices of eight ordinary exponents in the first construction. Two larger examples are below. These count explicitly constructed subsets. The finite tests use direct congruences and need not use the conservative spacings of the asymptotic proofs.

| $K$ | Rows tested | Entries exhibited | Genuine among them | Least genuine left after one deletion |
|---|---:|---:|---:|---:|
| $2^{960}$ | 192 | 1,134 | 100 | 94 |
| $2^{32000}$ | 50,240 | 22 | 22 | 11 |

In the first example at least 1,074 of the 1,134 remain after any deletion. Neither construction gives a fixed integer passing all depths. One remaining target is to bound, at greater depths, the number of changes away from a dominant run pair on the **actual** backward chain. Another is to force a condition linking successive bands on the **same** orbit, since the finite examples choose their anchor anew in each band.
