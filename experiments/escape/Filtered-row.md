# The exact critical exponent after comparing competing dates

Written proof for independent review. This extends the full-box estimate
in [N2795](https://research-crafter.com/p/collatz/map?step=N2795).
The proof uses the finite cylinders in §3 of
[N2787](https://research-crafter.com/p/collatz/map?step=N2787)
which in turn uses [W480](https://research-crafter.com/p/collatz/docs/W480),
and the positive-prefix count quoted in N2795. The [companion proof](Cylinder-input.md)
derives both counting inputs.
All lower bounds come from starts growing with the date. They do not imply
anything positive about the limiting escape mass.

## 1. Statement

Use the positive shortcut $T$ and the multiplier $P_j(x)=3^{K_j(x)}/2^j$
where $K_j$ is the number of odd inputs before step $j$.
Write $f_j(y)=\max_{T^j x=y}P_j(x)$, including $f_0=1$.
At date $n$ retain $y$ if $f_n(y)>f_s(y)$ for $0\le s\le2n$, $s\ne n$.
Let $h_n(y)=y/f_n(y)$ and

$$
A_{n,p}=\sum_{\substack{y\le3^n\\ y\ \mathrm{retained}}}h_n(y)^{-p},
\qquad
V_{n,p}(X)=\sum_{\substack{h_n(y)\le X\\ y\ \mathrm{retained}}}h_n(y)^{-p}.
$$

Set $\alpha=\log_2 3$, $\beta=H_2(1/\alpha)$ for binary entropy,
$\delta=1-\beta$, $F(n)=2^{-\delta n}(1+n)^{-3/2}$, and

$$
\boxed{\displaystyle p_*=1-\frac{\delta}{\alpha}=0.9684254531\ldots .}
$$

The following estimates hold for every sufficiently large $n$.
The constants may depend on the fixed moment $p$.

* For $0\le p<p_*$,
  $A_{n,p}\asymp 2^{[\alpha(1-p)-\delta]n}(1+n)^{-3/2}$.
* For $p\ge p_*$, $A_{n,p}$ converges with finite total variation to
  $\sum_C m_C^{-p}$, the sum over escaping components in N2795.
  Here $m_C$ is the least infinite corrected height in $C$.
* For $p\ge p_*$, the uniform height tail satisfies, as $X\to\infty$,

$$
\boxed{\displaystyle
\sup_{n\ge1}\sum_{\substack{y\le3^n,\ y\ \mathrm{retained}\\ h_n(y)>X}}
h_n(y)^{-p}
\asymp X^{-(p-p_*)}(1+\log X)^{-3/2}.}
\tag{1}
$$

In particular the exponent **and the logarithmic factor** in N2795 (5)
are sharp. At the harmonic moment there is also a sharp estimate for the
difference between the full box and the diagonal,
$A_{n,1}-V_{n,1}(2^n)\asymp nF(n)$.

## 2. Many large-height winners at every date

We prove the following uniform count for some absolute $c>0$,

$$
\#\{z\le Y:z\ \mathrm{retained\ at}\ n,\ cY\le h_n(z)\le Y\}
\ \gg\ YF(n)
\quad\text{when}\quad 2^n n^{21}\le Y\le3^n .
\tag{2}
$$

Call a path fast if its multiplier is greater than 1. The precise input from
N2787 §3 is a union of disjoint ternary residue classes of common modulus
$3^{d+\lceil n/\alpha\rceil+k}=O(2^n)$, with $d,k$ absolute constants,
occupying a fraction $\gg F(n)$ of all residues. Every positive target in
these classes has **no** fast path of length below $n$ and **some** fast
path of length at most $n+C_0$ for an absolute $C_0$. The latter bound follows
from the explicit witness length
$2d+\lceil\alpha\lceil n/\alpha\rceil\rceil+k$ there.
The argument only needs this finite-cylinder assertion.

Fix a large integer $B\ge C_0$ to be chosen below. Put
$U=Y/2^B$, $b=\lfloor\log_2 U\rfloor$. The number of these targets in
$(U/2,U]$ is at least $c_0 UF(n)$ for an absolute $c_0>0$ independent of $B$
once $n$ is sufficiently large for the chosen $B$. Indeed each residue
occurs at least $U/(4\cdot3^{d+\lceil n/\alpha\rceil+k})$ times there.

For each target $y$ in this list choose a maximizing path among **all**
lengths through $2(n+B)$ and denote its duration by $m$.
The maximizing multiplier exceeds 1. Ties at unequal durations are impossible by
unique factorization, since $3^a/2^m=3^b/2^s$ forces $m=s$.
Every positive prefix of this path must be fast, since deleting a prefix with
multiplier below 1 would strictly improve the path at an allowed shorter date.
The starting integer $x$ is at most $h_m(y)<y\le U$ by the product identity

$$
\frac{T^j x}{P_j(x)}
=x\prod_{\substack{0\le i<j\\ T^i x\ \mathrm{odd}}}
 (1+1/(3T^i x)).
\tag{3}
$$

For any fixed duration $t$, put $l=\min(t,b)$.
There are $O(2^l F(l))$ words with all positive prefixes fast by
[N169](https://research-crafter.com/p/collatz/map?step=N169), as used in
N2795 (3). Each fixes one class modulo $2^l$, hence gives $O(U/2^l)$ starts.
At fixed $t$ a start determines its endpoint. Thus at most $O(UF(l))$
targets have $m=t$. Summing over $n+B<t\le2(n+B)$ costs

$$
O\big(U F(n+B)+nU F(b)\big).
$$

The first term is at most a constant times $2^{-\delta B}UF(n)$,
and the second is $o(UF(n))$ for each fixed $B$, since
$b\ge n+21\log_2 n-B-1$ and $21\delta>1$.
Choose $B$ sufficiently large and then $n$ sufficiently large.
At least $c_0 UF(n)/2$ targets have $n\le m\le n+B$.
Keep the most frequent such $m$, losing at most a factor $B+1$.

For each chosen path let $z=T^n x$. It is retained at $n$.
A better path to $z$ at the same date, or one at another date $s\le2n$
with at least as large a multiplier, could be continued to $y$ in $m-n$
further steps. The resulting duration is at most $2n+B$ and would contradict
maximality or the absence of ties at different dates.
Also $z\le2^{m-n}y\le Y$, and the different targets $y$ yield different $z$
since $m$ is now fixed.

Finally the suffix of length $n-1$ reaching $y$ has multiplier at most 1
by the choice of the residue classes. Thus $f_m(y)\le(3/2)^{B+1}$.
By (3) each additional step increases corrected height by a factor at most
$4/3$. Consequently

$$
Y\ge y>h_m(y)\ge h_n(z)\ge(3/4)^B h_m(y)
 > (3/4)^B (U/2)(2/3)^{B+1}=Y/(3\cdot4^B).
$$

This proves (2). All comparisons were made over finite sets of dates.
The implicit constants inherited from N2787 need not be practical.

## 3. Summing the shells

The number of retained targets with $2^{j-1}<h_n\le2^j$ is
$O(2^j F(\min(j,n)))$ by N2795 (3).
Every $h_n\le2^n$ is included in the full box since $f_n\le(3/2)^n$.
For all other retained targets $2^n<h_n<y\le3^n$.
Their combined mass $R_{n,p}=A_{n,p}-V_{n,p}(2^n)$ satisfies

$$
R_{n,p}\ll_p F(n)
\begin{cases}
3^{n(1-p)}& 0\le p<1,\\
n & p=1,\\
2^{n(1-p)} & p>1 .
\end{cases}
$$

For $p<1$ the bound is attained up to constants by (2) at $Y=3^n$.
At $p=1$ use (2) on a geometric sequence of $Y$ with common ratio $2/c$,
starting at $2^n n^{21}$ and ending before $3^n$.
There are $\gg n$ disjoint height bands, all above $2^n$ for large $n$,
each giving $\gg F(n)$. This proves the harmonic difference estimate.

For $p<p_*$ the inner part $V_{n,p}(2^n)$ is
$O_p((1+n)2^{\max(0,\beta-p)n})$ by the same shell bound.
Its growth exponent is strictly smaller than $\alpha(1-p)-\delta$,
since the difference from $\beta-p$ is $(\alpha-1)(1-p)>0$.
This proves the asserted order. For $p\ge p_*$ the outer bound is summable,
even at equality. Since $p_*>\beta$, N2795 §3 gives convergence and finite
total variation of the inner part. Adding a nonnegative summable sequence
preserves both conclusions.

For (1), first take $p=p_*$. The inner shells above $X$ contribute at most
$O(X^{\beta-p_*})$ uniformly. The outer shells contribute only if $3^n>X$,
and then $R_{n,p_*}\ll(1+n)^{-3/2}\ll(1+\log X)^{-3/2}$.
For larger $p$ multiply this bound by $X^{-(p-p_*)}$.
Conversely take the least integer $n$ with $c3^n>X$ and apply (2) at $Y=3^n$.
This gives $\gg_p3^{n(1-p)}F(n)$, precisely the lower order in (1).

## 4. Scope

The proof uses the extra comparisons in N2795. It does not assert this
critical exponent for the unfiltered N2782 row, nor for the restriction
$h_n\le2^n$. The positive lower bounds come entirely from heights tending
to infinity and leave the vanishing problem open.

## 5. Finite checks

Run [check_filtered.py](check_filtered.py) with Python 3.9 or later and assertions enabled.
Rational logarithm enclosures give $21\delta>1$ and
$0.968425453101<p_*<0.968425453102$.
The direct inverse recursion checks 4,864 target/date cells, including every
duration through 18 for every target through 256. It agrees with the
positive-prefix enumeration on the earliest fast date and the overall best
multiplier for each target, with further direct checks on the projected winners.

For a larger replay take $U=32768$ and vary $1\le n\le24$, $1\le B\le8$.
For $U/2<y\le U$ use the exact finite conditions from §2, dropping a target
if it admits an earlier fast path, has no fast path through the tested dates,
or has winning length greater than $n+B$. These tests check 85,110 projections,
of which 52,413 move to an earlier date. The replay detects no same-date
maximizing ties among these projections. The proof allows such ties.
Only starts through $U$ need be enumerated even for the competition at a
projected target $z>U$, since a rival would have corrected height at most
$h_n(z)\le h_m(y)<U$ by (3). The asymptotic cylinder and counting inputs
are written proof dependencies, outside this finite replay.
