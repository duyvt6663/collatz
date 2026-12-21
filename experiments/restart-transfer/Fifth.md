# Can one fixed budget pass forever?

**Partial answer for [N4293](https://research-crafter.com/p/collatz/map?step=N4293).** For every nonnegative integer budget
$$
 B\le 867\,009\,359\,805\,755\,653\,987\,963
$$
the test fails at **every length from 109 rows onward**. The cutoff is exact at that upper budget. A test of length 108 passes. The large exclusion uses a written counting bound and a finite computation. A smaller range, $B\le174764$ from 29 rows onward, is proved entirely in Lean.

The general question remains open. We can remove the modulus, reduce each test to a finite set of ordinary integer starts, and replace the **universal** assertion by a single sum on each start. The missing step is an unbounded lower bound on the least cost of a surviving prefix. Ruling out this class of paths would rule out escape with shortcut blocks $1,110$ only.

**Consequence for a single integer.** The same exhaustive run tests the ordinary map directly. In particular every $u\equiv9\pmod{18}$ with $u\le3\cdot2^{76}$ reaches $2,4$ or $6\bmod8$ after at most 111 legal steps. Each such $u$ is among the tested multiples of three. The budget and the original starting integer measure different things.

[W1663](https://research-crafter.com/p/collatz/docs/W1663) analyzes the limits of transferring jumps between restarted readings. Here the start stays fixed in the ordinary integer dynamics after the initial B. No step requires a jump beyond the original crossing.

## 1. No search over moduli, residues or row words

Count $n\ge1$ rows **including** the initial B. In Lean this is `Packet.Passes B (n-1)`. The original [one-fifth test](Irregular.md) allows any row word beginning with B and any $H,T,r_i$ meeting the room, height and congruence conditions. Its pass threshold is $5^n$ out of $5^{n+1}$ coefficient vectors. All weights are in $\{0,1,2,3,4\}$.

Here is an equivalent finite test at exactly the same budget and length.

1. Try the integers $k\ge1$ with $8k\le3(B+1)$. Set $X_0=8k/3$ and $X_1=3k$. The initial B is a formal affine step. A fractional $X_0$ is possible.
2. From $X_1$ take $n-1$ ordinary steps. Use A for odd $x$ with $F(x)=(3x-1)/2$, B for multiples of eight with $F(x)=9x/8$, and reject the start if neither applies. Put $M=\prod f_i$ and $W=\prod w_i$ over all $n$ rows, with $(f,w)=(3,2)$ on A and $(9,8)$ on B.
3. Put $H=\lfloor BM/W\rfloor$. Count choices for which $\sum c_i X_i$ is an **integer** in $[1,H]$. A test passes exactly when some start gives at least $5^n$ choices. The integrality restriction means $c_0\in\{0,3\}$ if $3\nmid k$.

**Why this works.** At density one fifth the [coordinate argument](Relaunch/Extract.lean) gives positive integers $z_i\le3H$ satisfying $3r_i\equiv z_i\bmod T$ and $w_i z_{i+1}=f_i z_i-3\delta_i$, where $\delta_i$ is one on A and zero on B. Every passing residue $s$ obeys $\sum c_i z_i=3s$, since these integers agree modulo $T$ and their difference is smaller than $T$. The first equation $9z_0=8z_1$ gives $(z_0,z_1)=(8k,9k)$. Every later $z_i$ is a multiple of three and the equations enforce the ordinary domains. The growth bound $M(z_0-3)\le W(z_n-3)$ yields the stated range of $k$. Increasing $H$ to its budget maximum can only add choices in the exact integer count.

Conversely, put $z_i=3X_i$, $T=3(15(n+1)+54)H+1$ and $r_i=3^{-1}z_i\bmod4T$. The inverse exists. These residues satisfy the required equations, and every counted integer score gives exactly that residue. See [`exact_iff`](Relaunch/Normalize.lean) and [`passes_iff_seeds`](Relaunch/Seeds.lean). This equivalence uses the threshold. It does not assert that every modular input below threshold has an ordinary realization.

## 2. One reflected pair replaces the count at fractional starts

Write $S=\sum_{i=1}^n X_i$, $C=2S+4k$, and $U(d)=\sum_{i=1}^n d_i X_i$ on the $5^n$ tail choices. The following condition suffices for any $k$ and is necessary when $3\nmid k$.
$$
 \boxed{\quad \exists d,\qquad 2C-H\le U(d)\le H.\quad} \tag{1}
$$
Indeed pair the choices $(0,d)$ and $(3,4-d)$. Their scores are $U(d)$ and $2C-U(d)$. There are $5^n$ pairs. Including zero, more than half their members have scores at most $H$ precisely when some pair has both scores at most $H$. One direction is pigeonholing. In the other direction, such a pair implies $H\ge C$, so every pair has at least one member below or at the cutoff. Removing the unique zero leaves the required $5^n$ hits. If $3\nmid k$ these pairs exhaust the integral scores. Lean checks this in [Reflect](Relaunch/Reflect.lean) and [Center](Relaunch/Center.lean).

In particular the least eligible height at a fractional start is exactly
$$
 C+\min_d |U(d)-C|\quad\in[C,C+k].
$$
For the upper bound take $d_1=3$ and all the other digits two. Its score is $2S+3k=C-k$. Thus $H\ge2S+5k$ is a sufficient test for **all** starts. Using just the midpoint without checking the distance can lose a choice, which matters at this threshold.

## 3. A single failed depth and the remaining universal gap

For every live prefix, summing the step inequalities gives $S+8X_1\le9X_n$ and $X_n\le(8k/3) M/W$. In particular
$$
 (2S+5k)W\le48kM.
$$
A pass at budget $B$ and length $n$ supplies a live $k$ with $8k\le3(B+1)$. Its prefix of **every** length $1\le m\le n$ therefore passes at budget $18(B+1)$, by the explicit pair in §2. This is a transfer between budgets. No monotonicity in length at unchanged budget is assumed.

Consequently these three assertions are equivalent, as proved by [`one_depth` and `scalar_criterion`](Relaunch/Budget.lean).

* At every fixed budget all sufficiently long tests fail.
* At every fixed budget there is at least one length at which every test fails.
* For every $B$ there is one length at which **every** live $k\ge1$ satisfies $(2S+5k)W>BM$.

The third assertion involves neither a modular lift nor a count of coefficient vectors. It is enough to make its minimum arbitrarily large. An upper estimate on the number of exceptional starts that permits even one bounded $k$ cannot finish the proof. The [one-path quantile analysis](Quantile.md) and [classification above one seventh](Stability.md) give more constraints, including the role of rational examples below the one-fifth threshold.

## 4. The last possible depth in the tested range

**Lean alone.** [Tree](Relaunch/Tree.lean) splits a progression $x+st$ with $s$ odd and $0\le t<r$. The A branch requires $t\equiv x+1\bmod2$. The B branch requires $t\equiv -xs\bmod8$ because $s^2\equiv1\bmod8$. The two surviving progressions have strides $3s$ and $9s$. Kernel reduction of this finite tree verifies that every $3k$ for $1\le k\le2^{16}$ fails before completing 28 steps. Together with the range of $k$ this proves `small_cap_fails`.

**Larger computation.** The [full sieve](Records.md) checks every $3k$ for $1\le k\le2^{76}$ and lists every input reaching 96 ordinary steps. The [40-digit bound](Quantile.md) ensures that at $B\le B_{\max}=867009359805755653987963$ every pass of at least 40 rows must use that range. Explicitly, with $Y=3\cdot2^{76}$ the chosen cap is
$$
 B_{\max}=\left\lfloor(8/9)\cdot4.30304\left(9(\lfloor Y/9\rfloor+1)-1\right)\right\rfloor.
$$

Only two starts reach 107 ordinary steps from site one.

| $X_1$ | Legal steps from site one | Total rows including the initial B |
|---:|---:|---:|
| 121170404662665412828065 | 107 | 108 |
| 203364080531851927314033 | 111 | 112 |

On the first trajectory the sufficient bound $H\ge2S+5k$ holds from budget $704007688862702915346962$ at length 108. Thus this length genuinely passes.

On the second trajectory, drop all but the last twelve digits. Every passing vector must give a terminal sum at most $\lfloor B_{\max}M/W\rfloor$, since all terms are nonnegative. At least $5^{11}=48828125$ terminal choices are necessary. The [exact counts](check_cutoff.py) come from splitting into two lists of $5^6$ sums and counting compatible pairs by binary search.

| Total rows | Possible terminal choices, including zero |
|---:|---:|
| 109 | 47,398,104 |
| 110 | 23,232,849 |
| 111 | 32,539,463 |
| 112 | 16,145,519 |

None suffice, and longer paths are excluded by the sieve. Thus the longest passing test has exactly 108 rows throughout the integer budget interval $[704007688862702915346962,B_{\max}]$. This makes no claim that $B_{\max}$ is the largest budget with this property.

The standard [check script](check.sh) checks the two paths, terminal counts, quantile certificate, small ranges and Lean files. The separate [full run](sieve_full.py) is required to verify that the list of long inputs is complete. Lean verifies the smaller exclusion and selected record trajectories, leaving the large exhaustive search and the 40-digit calculation outside the kernel.
