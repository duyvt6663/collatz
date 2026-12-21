# Why a third local minimum cannot close a new Collatz cycle

> **Packaging note (referee).** The author's proof text for the standalone Three-Minima package, unchanged except that links to Lean files point to the parent folder.

**Theorem.** A positive shortcut trajectory that returns to a minimum after three successive rises and falls must have traced $1\to2\to1$ three times. Consequently no cycle with distinct states has exactly three strict local minima. On any positive trajectory that permanently avoids 1, every four consecutive shortcut minima have four different values.

The proof uses two competing requirements on the least minimum $m$. Each rise needs enough factors of 2 in its starting value plus one. This forces $m$ to grow exponentially with the total number of odd steps. Returning to the starting value forces two powers, one of 2 and one of 3, to be so close that $m$ can grow at most polynomially. An exact calculation settles the range before those estimates separate.

## From a period to three rises

Write $T$ for the ordinary Collatz map and $S$ for the project's shortcut map, denoted by `T₁` in [the fixed definitions](../Collatz/Statements.lean). For a positive integer $v$,

$$
S(v)=
\begin{cases}
v/2 & \text{if }v\text{ is even},\\
(3v+1)/2 & \text{if }v\text{ is odd}.
\end{cases}
$$

A local minimum is strictly below both its neighbors, including across a period boundary. An odd input rises and a positive even input falls. So between consecutive minima there is a nonempty run of odd inputs followed by a nonempty run of even inputs. Any earlier switch from even to odd would give an intervening minimum.

[ThreeDates.lean](../ThreeDates.lean) orders the three minimum positions within a period, then takes the first position again one period later. It checks that there is no fourth minimum in any gap, including the last gap. [Between.lean](../Between.lean) converts the three intervals into runs. This handles a period listed from any state.

Rotate to start at the least minimum $m$, and write the next two in time order as $n,r$. Let the odd and even run lengths on the three intervals be $(a,b),(c,d),(e,f)$, respectively. All six are positive. Put

$$
K=a+c+e,\qquad D=K+b+d+f.
$$

Here $K$ counts odd inputs and $D$ counts **all shortcut steps**. We allow repeated states until the last step of the argument.

## Two requirements on the same minimum

For each odd input $v$, we have $2(S(v)+1)=3(v+1)$. Iterating over the rise and then undoing the halvings yields

$$
2^{a+b}n+2^a=3^a(m+1).
$$

Since $3^a$ is odd, $2^a$ divides $m+1$. Hence $2^a\le m+1$. We also have
$2^a(n+1)\le 3^a(m+1)\le 4^a(m+1)$, so $n+1\le 2^a(m+1)\le(m+1)^2$.
The next interval gives $r+1\le(n+1)^2\le(m+1)^4$. Multiplying the three divisibility bounds proves

$$
2^K\le(m+1)(n+1)(r+1)\le(m+1)^{1+2+4}.
$$

Thus

$$
\boxed{m\ge 2^{\lfloor K/7\rfloor}-1.} \tag{1}
$$

The exponent 7 comes from following the three successive rises, even if their lengths are very different.

For the opposite requirement, the same identity and $3^a>2^a$ give
$3^a m<2^{a+b}n<3^a(m+1)$. Multiply the three strict interval inequalities to obtain

$$
3^K mnr<2^D mnr<3^K(m+1)(n+1)(r+1).
$$

When $m\ge4$ and $m\le n,r$, each of $mn,mr,nr$ is at most $nr$. Also $m+n+r+1\le nr$, since each summand is at most $nr/4$. Expanding the product bounds it by $mnr+4nr$. After canceling $nr$ we get

$$
\boxed{\Delta=2^D-3^K>0,\qquad \Delta m<4\cdot3^K.} \tag{2}
$$

In particular $2^D<2\cdot3^K\le 2^{2K+1}$, so $K\le D\le2K$. These steps are proved in [Leg.lean](../Leg.lean) and [ThreeBounds.lean](../ThreeBounds.lean).

## Excluding every possible size

**Small minima.** [SmallThree.lean](../SmallThree.lean) checks in Lean that every positive start below 350 is in $\{1,2\}$ after 90 shortcut steps. Once there, it stays there. A periodic minimum must recur after that time and must be odd, so the only possible small minimum is 1. Its next rise and fall are forced to be $1\to2\to1$. All three minima and all six lengths then equal 1. We may therefore assume $m\ge350$ when looking for a different return.

**From 3 to 10,499 odd inputs.** For each $K$ in this interval choose the integer $h$ with $2^h\le3^K<2^{h+1}$. By (2), $D\ge h+1$. The following exact inequality holds at all 10,497 indices.

$$
(2^{h+1}-3^K)\max\{350,2^{\lfloor K/7\rfloor}-1\}>4\cdot3^K.
$$

By (1) the left side is at most $\Delta m$, contradicting (2). [ShortThree.lean](../ShortThree.lean) verifies the bound on $2^h$ and the strict inequality in the kernel. The certificate uses integer powers throughout. Its closest comparison is $K=41$, $h+1=65$, where the ratio of left to right is approximately $1.008775$. The separate [finite check](finite.log) gives the exact fraction.

**At least 10,500 odd inputs.** Since $\Delta>0$, equation (2) gives

$$
0<D\log 2-K\log 3
=\log(1+\Delta/3^K)<4/m.
$$

[The explicit bound on logarithms](../RhinClosed.lean) gives

$$
\frac{1}{2\cdot10^{306}(2K)^{14}}
\le |D\log 2-K\log 3|.
$$

Here the coefficient height is $D\le2K$, and the proof weakens the exponent $13.3$ to $14$. The underlying bound and its denominator estimate are included as Lean proofs. Combining the inequalities forces $m<8\cdot10^{306}(2K)^{14}$.

Set $j=\lfloor K/7\rfloor$. Then $j\ge1500$ and $2K\le16j$. At $j=1500$ an exact integer comparison gives $8\cdot10^{306}(16j)^{14}<2^j-1$. It persists by induction because the left side grows by a factor at most $(101/100)^{14}<2$ while the right side more than doubles. Thus

$$
m<8\cdot10^{306}(2K)^{14}
\le8\cdot10^{306}(16j)^{14}<2^j-1\le m,
$$

a contradiction. [LongThree.lean](../LongThree.lean) proves this for every $K\ge10500$.

## Excluding a single permanent counterexample of this form

[The closed-walk theorem](../ThreeBounds.lean) now forces $m=n=r=1$. The project's period requires distinct states, so its first two minimum positions must have different values. This rules out exactly three minima. The earlier [two-minimum proof](../TwoMinima.lean) covers the smaller counts and gives [the combined result](../ThreeMinima.lean), `Collatz.NoMCyclesUpTo 3`.

Fix **one** positive integer $x$ whose ordinary trajectory never reaches 1. Every shortcut step is one or two ordinary steps. If the shortcut trajectory repeats a state, the first repetition gives a cycle of distinct states. It misses 1 and 2 and must have at least four minima. If it never repeats, it eventually leaves every finite set forever. Each omitted ordinary value equals twice the next shortcut value, so the ordinary trajectory then tends to infinity. [SinglePath.lean](../SinglePath.lean) and [Counterexample.lean](../Counterexample.lean) justify this change of maps.

There is also a restriction before any repetition is known. Every positive shortcut trajectory has arbitrarily late minima. An all-odd tail starting at $v$ would force $2^k$ to divide $v+1$ for every $k$. An all-even tail would strictly decrease forever. Thus an even-to-odd transition must occur on every tail. See [FutureValley.lean](../FutureValley.lean).

Take **any four consecutive minima**. Equality between two of their values would close one, two, or three rises and falls. A one-rise return can be taken twice, so the two- and three-rise proofs cover all possibilities. Each would force a visit to 1, which is impossible for this $x$. [FourValleys.lean](../FourValleys.lean) proves both pairwise distinctness and the existence of such groups arbitrarily late.

This argument leaves open a repeat after four or more rises and an orbit that tends to infinity. Distinctness in every group of four alone cannot exclude either possibility.

## Context

The mathematical exclusion of three-minimum cycles is known. [Simons and de Weger](https://www.deweger.net/papers/%5B35a%5DSidW-3n%2B1-v1.43%5B2007%5D.pdf#page=1) and [Hercher](https://arxiv.org/abs/2201.00406) treat larger numbers of minima. Hercher reaches 91. The contribution here is a checked proof for the project's precise definitions through three minima, including its small numerical checks and the implications for individual trajectories.
