# Bounding the mass of escaping components by successive minima

Elementary proof for review. The certificate uses integer and rational arithmetic.
No large external orbit verification is required.

Use the positive shortcut $T(x)=x/2$ for even $x$, $(3x+1)/2$ for odd $x$.
Call two starts equivalent when their paths meet, possibly at different times.
Write $a_C=\min C$ for the least integer in an escaping component $C$. Then

$$
\begin{aligned}
\sum_C\frac{1}{\max(2^{71},a_C)}&<0.004495737921,\\
\sum_{C:\,a_C\ge 2^{71}}\frac1{a_C}&<0.004436998578,\\
\sum_C\frac1{a_C}&<0.079011 .
\end{aligned}
$$

Only the last line uses a descent scan, through $2^{20}-1$.
In [N2795](https://research-crafter.com/p/collatz/map?step=N2795)
the corrected minimum $m_C$ satisfies $m_C\ge a_C$.
Thus the first line also bounds
$\#\{C:m_C\le 2^{71}\}/2^{71}+\sum_{m_C>2^{71}}1/m_C$.
The second line restricts by $a_C$, so replacing its index condition by one on
$m_C$ alone would need additional justification.

## 1. An exact upper bound in terms of finite windows

For $F>0$ put $g_F(x)=1/\max(F,x)$. Allow an arbitrary integer length $b(x)\ge1$
at each positive integer $x$. Then

$$
\boxed{\displaystyle
\sum_C g_F(a_C)
\le\sum_{x\ge1}
  \left[g_F(x)-\max_{1\le j\le b(x)}g_F(T^j x)\right]_+ .}
\tag{1}
$$

For each $C$, start at $z_0=a_C$. Recursively take $z_{i+1}$ to be the
least integer among all *strictly later* states on the orbit of $z_i$.
Every tail has a minimum by well ordering. An unbounded deterministic orbit
has no repeated integer, so $z_i$ strictly increase to infinity.
Consequently $g_F(z_i)-g_F(z_{i+1})$ is bounded above by the summand in (1)
at $x=z_i$. Sum by telescoping. All charged integers are distinct within and
between components. This proves (1) even before establishing convergence.
One can restrict the left side to $a_C\ge F$ and the right side to $x\ge F$.

For a version detecting vanishing, start with $b(x)=\max(1,\lfloor\log_2 x\rfloor)$
and increase every window by $n$. Assign zero to any summand whose window, including
its starting point, contains a repeated state. This leaves (1) valid, because the
charged states escape. The resulting sums decrease and have finite initial sum
by the estimate below. If all orbits are bounded, every term eventually vanishes,
so the sums tend to zero by summable domination. Conversely any escaping component
contributes at least $g_F(a_C)>0$ for every $n$. This replaces cross-date inverse
comparisons by forward windows and a repetition check. It does not identify the
limit with the component mass, since different paths in one component can overlap.

## 2. Controlling the cost of a window

For a parity word of length $b$ write $P_j=3^{K_j}/2^j$, where $K_j$ counts
odd inputs before step $j$. Let $M_b=\min_{1\le j\le b}P_j$ and define

$$
W_b(c)=[1-c/M_b]_+,\qquad E_b(c)=2^{-b}\sum_{\text{words}}W_b(c)
\quad(c\ge1).
$$

At a positive summand of (1) all the states through step $b$ exceed or equal $x$.
For $1\le j\le b$ the finite product identity therefore gives

$$
T^j x=xP_j\prod_{\substack{0\le i<j\\T^i x\ \mathrm{odd}}}
 (1+1/(3T^i x))\le xP_j e^{b/(3x)}.
$$

In particular $\min_{1\le j\le b}T^j x\le x M_b e^{b/(3x)}$.
The map $s\mapsto[1-e^{-s}]_+$ is 1-Lipschitz. Thus the summand at $x$
is at most

$$
g_F(x)\left(W_b(\max(F,x)/x)+\frac b{3x}\right).
\tag{2}
$$

This bound also holds when the summand vanishes. For integer $F$ a positive
summand with $x<F$ requires $T x>F$, hence $x\ge\lceil 2F/3\rceil$.

## 3. Exact recursion for the means

Let $p_l$ count length $l$ words with all nonempty prefix multipliers above 1,
and $q_{l,r}$ count those with all nonempty prefix multipliers below 1 and
exactly $r$ odd steps. Include the empty word in both counts.
Appending each of the two bits and testing the new endpoint computes both tables.
Then

$$
2^b E_b(c)=
 \sum_{t=1}^b\sum_{k=1}^t q_{t-1,k-1}\,p_{b-t}\,[1-c\,2^t/3^k]_+ .
\tag{3}
$$

Indeed, positive weight forces the first step odd. The unique time $t$ attaining
$M_b$ exists since no nonempty segment has multiplier 1. The reversed bits at
positions $t,t-1,\ldots,2$ have every prefix multiplier below 1 by minimality.
The suffix after $t$ has every prefix multiplier above 1. Conversely, adjoining
the first odd bit to the reversal and the suffix recreates exactly such a minimum,
with the bracket selecting the positive weights. This proves (3).

## 4. From means to a certificate

Every $2^b$ consecutive integers realize all length-$b$ words exactly once.
Indeed adding $2^l$ preserves the first $l$ decisions and changes the state at
step $l$ by the odd integer $3^{K_l}$, which switches the next parity.

Let $F=2^f$, $f\ge1$. In $[2^k,2^{k+1})$ for $k\ge f$ use $b=k-d$,
with $0\le d<k$. Split the interval into consecutive blocks of size $2^b$.
On the block starting at $j2^b$ bound $1/x$ by $1/(j2^b)$.
The first part of (2) on this interval thus costs at most

$$
E_{k-d}(1)\sum_{j=2^d}^{2^{d+1}-1}1/j .
$$

Take the best $0\le d\le7$ with $d<k$ through $k=1023$, then use $d=0$.
For $k>1024$ use $E_k(1)\le p_k/(3\cdot 2^k)$ because $M_k\le3/2$.
The inequality $3^{63}<2^{100}$ implies that every surviving word has
$K_k>0.63k$. With $r=17/10$, averaging $r^{K_k}$ over all words gives
$p_k/2^k\le ((1+r)/(2r^{0.63}))^k < 0.967^k$.
The second part of (2) over all $x\ge F$ costs at most
$\sum_{k\ge f} k/(3\cdot 2^k)=2(f+1)/(3F)$.

Below $F$ partition $[\lceil 2F/3\rceil,F)$ from right to left into blocks
$[U-2^b,U)$. At each step take the largest power of two that fits and
does not exceed $2^{f-d}$ for a fixed $d$. For $b\ge1$, since $F/x\ge F/U$,
the first part of (2) on this block costs at most $2^b E_b(F/U)/F$.
Use $1/F$ for a singleton. Minimize over $0\le d\le7$, $d<f$.
The errors here total at most $f/(6F)$ because there are at most $F/3$
points, each at least $2F/3$.

Run the adjacent [charge.py](charge.py) with Python 3.9 or later. It checks (3) against all
parity words through length 14 and checks the below-$F$ block calculation
on actual integer trajectories through $f=12$. All printed decimals round up.
At $f=71$ the upper blocks contribute less than $0.004436998578$ including
their errors. The lower blocks add less than $0.000058739343$ including theirs.
For the last displayed claim, the script checks by descent that all positive
starts below $2^{20}$ reach the $1,2$ cycle, then uses only the upper blocks.

## What is still missing

For $F=2^{71}$ a single component with $a_C\le F$ contributes just $1/F$.
The bound above exceeds that by many orders of magnitude. Even convergence
of the bound to zero as $F$ grows would be consistent with an escaping component.
A useful finite target is to make the right side of (1), with the repetition
check, less than $1/F$ for an unbounded sequence of $F$. This would exclude
all escaping orbits. Nontrivial cycles would remain a separate question.

## 5. A necessary window length even with the repetition check

Let $D_n(F)$ denote the forward sum in §1 with window
$\max(1,\lfloor\log_2 x\rfloor)+n$ and the full repetition check.
The following obstruction applies to **this specific upper bound**.
It does not give a lower bound on the actual escaping mass.

$$
\boxed{\displaystyle
71\le f\le1030,\quad D_n(2^f)<2^{-f}\quad\Longrightarrow\quad n\ge f-5 .}
$$

Because the sums decrease with $n$, it suffices to take $n=f-6$.
Set $M=(3/2)2^n$ and $K=40n$. Consider *auxiliary* independent bits with
odd probability $3/4$. Their likelihood ratio on a length-$k$ word relative
to fair bits is exactly $P_k$. No distribution of infinite integer trajectories
is assumed.

Require the first three bits odd. Stop at the first $k$ with $P_k\ge M$,
discarding paths that first fall below $3/2$ or fail to hit by time $K$.
The retained probability under the auxiliary law is at least $7/32$.

* Indeed, $1/P_j$ is a martingale since
  $(3/4)(2/3)+(1/4)2=1$. Conditional on three odd bits, the probability of
  falling below $3/2$ by $K$ is at most $(3/2)/(3/2)^3=4/9$.
  This follows by stopping the reciprocal at the first such fall or at $K$
  and taking its expectation, a bounded-time operation. Thus the probability
  of the three odd bits and no fall through $K$ is at least $15/64$.
* The chance of $P_K<M$ is at most
  $\sqrt M(\sqrt{3/8}+\sqrt{1/8})^K$
  by the expectation of $P_K^{-1/2}$. This is at most
  $(2\cdot0.967^{40})^n<1/64$ for $n\ge65$.

The stopped words are prefix-free, and $P_k<(3/2)M=(9/4)2^n$ at the hit.
Hence their fair probabilities sum to at least
$(7/32)(4/9)2^{-n}$. Each such word gives one integer
$x\in[2^k,2^{k+1})$. These integers are distinct even across different $k$.
We have $k\ge f$ because $(3/2)^f\le M$. Through step $k$ every positive
iterate is at least $(3/2)x$, and at step $k$ it is at least $Mx$.
The next $n$ steps can reduce it by at most a factor $2^n$. Thus every
positive iterate in the entire window remains at least $(3/2)x$.

No repeated state can invalidate one of these terms. A repeat would give
a cycle of length $q\le K+n\le41984$ with all entries at least $2^{65}$.
If it has $u$ odd steps then $3^u<2^q$, and the product identity gives

$$
1-\frac{3^u}{2^q}
=1-\prod_{\mathrm{odd}\ v}(1+1/(3v))^{-1}
\le \frac{q}{3\cdot 2^{65}} .
$$

Here one bounds $1-\prod a_i$ by $\sum(1-a_i)$ for $0<a_i\le1$.
The adjacent [horizon.py](horizon.py) checks the strict opposite inequality for the
largest power of 3 below each $2^q$ through this finite range.

Each selected integer contributes at least $1/(3x)>2^{-k}/6$ to $D_n(2^f)$.
Summing the fair probabilities gives

$$
D_n(2^f)>\frac{7}{432}\,2^{-n}>2^{-f}.
$$

In particular at $f=71$ a window extending only 65 steps beyond the binary
scale cannot prove the desired cutoff, regardless of the true behavior of
unbounded trajectories. The argument gives no sufficient window length.
