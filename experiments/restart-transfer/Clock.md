# Many ordinary predecessors with a prescribed travel time

**Written proof with an integer certificate, for independent review.** A fixed
number of dates suffices for the lower bound below. The proof controls every
part of the trajectory as well. This is a supply of predecessors, leaving the
upper bound on failures open.

Write $T(x)=x/2$ at even inputs and $T(x)=(3x+1)/2$ at odd inputs. An odd unit
is a positive odd integer prime to three. Put
$$
 \alpha=\log_2 3,\qquad \beta=0.8001,\qquad 2.03\le c\le 3.20 .
$$

## Bounded time error

There are absolute constants $r_0,C,A>0$ with the following property. For
**every** odd unit $r\ge r_0$, real $X>r$ and allowed $c$, at least
$A(X/r)^\beta$ distinct odd units
$$
 X\le v<2^{64}X
$$
reach $r$ along paths whose gaps between consecutive odd states are at most
64 shortcut steps. On **every** subsegment $x\to y$ of each such path, including
segments whose endpoints are even, let $t$ be its number of steps and $n$ the
number of odd inputs to those steps. Then
$$
 |t-c\log_2(x/y)|\le C,\qquad
 0\le t-n\alpha-\log_2(x/y)\le C/r .
$$
In particular the full path has
$t=c\log_2(X/r)+O(1)$ and $n=(c-1)\log_2(X/r)/\alpha+O(1)$.
All constants are uniform in $r,X,c$. Periodic roots are allowed.

## Prescribing the time pattern

The following stronger assertion allows the desired time per odd input to
change at every odd step. Count odd inputs in reverse order, starting from
the root $r$. Fix any sequence
$$
 f_-:=\frac{3.20\alpha}{3.20-1}\le f_i\le
 \frac{2.03\alpha}{2.03-1}=:f_+,\quad
 S_n=\sum_{i=1}^n f_i,\quad P_n=S_n-\alpha n.
$$
There is an absolute $M$ such that for every integer $N\ge0$ and odd unit
$r\ge r_0$, at least $A2^{\beta P_N}$ distinct odd units $v_N$ have an odd
path $v_N\to v_{N-1}\to\cdots\to v_0=r$ with all gaps at most 64. Writing
$t_n$ for shortcut steps from $v_n$ to $r$ along that path, we have
$$
 |t_n-S_n|\le M,\qquad
 0\le t_n-\alpha n-\log_2(v_n/r)\le C/r\qquad(0\le n\le N).
$$
Thus one can prescribe an entire pattern of travel times with bounded
error, including arbitrary changes between the extreme rates.

## A family of finite inequalities

From an odd unit $v$ take an inverse step to
$$
 u_j=(2^jv-1)/3,\qquad 1\le j\le64,\qquad 2^j v\equiv4,7\pmod 9 .
$$
These are odd units and $T^j(u_j)=v$, with only even intermediate values.
Sums over $j$ below use these admissible indices.
For $0\le q\le6$ and any allowed $f=\alpha c/(c-1)$ put
$$
 s=q+\frac{q-\beta}{c-1}=\beta+(q-\beta)f/\alpha .
$$
Then
$$
 2^{-\beta(j-\alpha)-(\beta-q)(f-j)}=3^s 2^{-qj}.
$$

The certificate below gives positive weights $W_q(v)$ on units modulo $3^{13}$,
continuous in $q$ and independent of $c$, such that
$$
 \sum_j 3^s2^{-qj}W_q(u_j)>W_q(v). \tag{1}
$$
At $q=0$ the weights are one and (1) holds using only $6\le j\le17$.
At $q=6$ they are $2^{-6\phi(v)}$ for a function
$0\le\phi\le36/5$ of $v\bmod 3^{11}$. In each row at least one admissible
$j\le12$ satisfies
$$
 j+\phi(u_j)-\phi(v)\le 11/5. \tag{2}
$$
Any such edge by itself gives (1), since at $q=6$,
$3^s2^{-6\cdot11/5}>1$ even at the minimum $s=6+(6-\beta)/(3.20-1)$.
Every strict inequality here has a uniform positive margin in the ratio of
the two sides, by finiteness and compactness.

## Keeping the time error bounded

Start at $r$ and extend inverse paths. At depth $n$ with current odd value
$v=v_n$ let $d=S_n-t_n$. A child of cost $j$ has
$d'=d+f_{n+1}-j$. For a sufficiently large absolute constant $M$, retain
only children satisfying
$$
 -M\le d'-\phi(u_j),\qquad d'\le M . \tag{3}
$$
The root satisfies the same conditions. Thus $|d|\le M$ throughout.
We have $11/5<f_-\le f_+<6$ from $1.58<\alpha<1.59$, by integer powers.
If $d\ge M/2$, every admissible $6\le j\le17$ decreases $d$.
If $d\le-M/2$, any edge satisfying (2) increases $d-\phi(v)$ by at least
$f_- -11/5>0$. Neither choice can violate the opposite boundary once
$M/2>64+36/5$. In the middle half all admissible edges are retained.

Take $q_M(d)=6$ for $d\le-M/2$, zero for $d\ge M/2$, and linear between.
Assign each node the mass
$$
 m(v,d)=v^{-\beta}W_{q_M(d)}(v)
       2^{-\int_0^d(\beta-q_M(a))\,da}.
$$
The sum of retained child masses exceeds the parent mass when $M$ is large.
Indeed, with $q=q_M(d)$ and $f=f_{n+1}$, each child-to-parent ratio is at least
$$
 (1-o(1))\,3^s2^{-qj}\frac{W_q(u_j)}{W_q(v)}
$$
uniformly as $M\to\infty$. The size factor is at least
$2^{-\beta(j-\alpha)}$ since $u_j<2^j v/3$. The integral over the increment
differs from $(\beta-q)(f-j)$ by $O(64^2/M)$ since $q_M$ is $6/M$-Lipschitz.
The weights at $q_M(d')$ and $q_M(d)$ have ratio $1+o(1)$ at any fixed child
residue by uniform continuity and a positive minimum. Now use (1) with its
inward subsets and uniform margin. Fix one such $M$. Throughout the tree
the mass is between constant multiples of $v^{-\beta}$.

## Counting at fixed depth

Expanding the inverse steps gives exactly
$$
 v_n=2^{t_n-\alpha n}\left(r-\sum_{i=1}^n 3^{i-1}2^{-t_i}\right).
$$
Since $t_i\ge i f_- -M$ and $f_->\alpha$, the sum is at most
$E=(2^M/3)\sum_{i\ge1}2^{-i(f_- -\alpha)}<\infty$.
Take $r_0>2E$. Then
$$
 0\le t_n-\alpha n-\log_2(v_n/r)\le-\log_2(1-E/r)\ll 1/r,
 \qquad
 r2^{P_n-M-1}\le v_n\le r2^{P_n+M}.
$$
At depth $N$ the total mass is at least its original value $\gg r^{-\beta}$.
Each node has mass $\ll r^{-\beta}2^{-\beta P_N}$, and each value determines
its path by the first $N$ forward gaps between odd states. This proves the
fixed-depth assertion, including when $r$ is periodic.

## Stopping at a prescribed size

For the initial theorem take the constant sequence $f_i=\alpha c/(c-1)$.
On a segment $v_b\to v_a$ with $b\ge a$ put $t=t_b-t_a$ and $n=b-a$.
The error $t-n\alpha-\log_2(v_b/v_a)$ lies in $[0,O(1/r)]$ by subtraction,
since the partial sums in the exact formula increase with depth.
Also $|t-n\alpha c/(c-1)|\le2M$, so
$|t-c\log_2(v_b/v_a)|=O(1)$. Arbitrary endpoints cost only a bounded
extra error in this last estimate since gaps are at most 64 and one step
changes $\log_2 x$ by at most one in absolute value. For the sharper
additive error on a general segment $x\to y$ use the identity
$$
 t-n\alpha-\log_2(x/y)
 =\sum_{w\text{ odd input in the segment}}\log_2(1+1/(3w)).
$$
All terms are positive, so the bound on the full path suffices.

Stop each inverse path at its first $v_n\ge X$. The tree is finite because
$P_n\ge n(f_- -\alpha)$ and $v_n\ge r2^{P_n-M-1}$. Each leaf is below
$2^{64}X$. Summing the masses to the leaves gives $\gg (X/r)^\beta$ paths.
A single leaf value $v$ has only $O(1)$ possible times by the bound
$|t-c\log_2(v/r)|=O(1)$, and at a fixed time its forward trajectory
determines the whole path. This proves the count of distinct values.

## How to check (1) and (2)

Run `python3 check_clock.py` with a C++17 compiler supporting unsigned 128-bit
integers. [The Python driver](check_clock.py) and [the C++ checker](clock.cpp)
use only integer inequalities in the acceptance tests. Floating point is
used to propose candidate weights. No saved table or network is needed.

* For $q\le\beta$ the minimum of $s=q+(q-\beta)/(c-1)$ occurs at $c=2.03$.
  For $q\ge\beta$ it occurs at $c=3.20$. Subdivide at $\beta$. On each
  interval the logarithm of each resulting coefficient is affine in $q$,
  so the smaller endpoint value is a lower bound throughout.
* The driver computes lower bounds for positive powers with base 2 or 3
  and rational exponent. It splits off the floor of the exponent, expands
  the remaining fraction to 64 binary places and drops the nonnegative
  remainder. Repeated integer square roots and products rounded down at
  scale $2^{170}$ give lower bounds at every stage.
* On $[0,0.04]$ the driver checks the constant weights with the restricted
  sum modulo nine. On each following interval it supplies lower coefficients
  $a_j/2^{44+e_j}$. For period $m=3^k$, the checker verifies all unit rows
  modulo $3m$ directly. Given a positive integer vector on units, extended by
  zero to multiples of three, the test sums
  $\lfloor a_j W(u_j)/2^{44+e_j}\rfloor$ and requires a strict excess over
  $W(v)$. Starting with $j=1$ or 2 according to $v\bmod3$, the next integral
  child residue for $j+2$ is $4u_j+1\bmod m$. Stopping at a zero coefficient
  only discards nonnegative terms. The integer sum is safe since a term
  is at most $2^{110+56-44}$ and there are at most 32 terms. The product is
  split at 44 bits before division to avoid overflow.
* For (2) the checker searches for $h=5\phi$ with period $3^{11}$ and checks
  all its lifted rows directly. The driver checks the one-edge factor at
  $q=6$ by the same power bounds.

Finally lift every vector to the common period $3^{13}$. Each closed interval
has a single strict vector, which still works on a slightly enlarged interval
by continuity and compactness in $c$. Around each shared endpoint choose a
small overlap, disjoint from the other overlaps, and interpolate the two
vectors linearly there. At fixed $q,c$ inequality (1) is linear in the vector,
so this preserves strictness. At the right end use the same construction to
interpolate to the steering vector on a small left neighborhood of $6$.
This supplies the claimed continuous family with the specified endpoints.
