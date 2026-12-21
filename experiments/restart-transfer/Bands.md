# One permanent survivor would force many returns in every large interval

**Partial result for [N4337](https://research-crafter.com/p/collatz/map?step=N4337).** The universal single-depth condition is open. It suffices to find arbitrarily large $K$ and one depth at each such $K$ with **boundedly many** surviving starts $x\equiv9\pmod{18}$ in $(K,K^{8/5}]$. The bound can be any fixed constant. Smaller starts can be left unchecked. This stronger reduction uses the Subspace Theorem on paper. A separate [Lean proof](Relaunch/Bands.lean) needs **zero** surviving starts in $(K,K^2]$ and uses only elementary arithmetic.

Use [the partial map](README.md) $F(x)=(3x-1)/2$ on odd inputs (A), $F(x)=9x/8$ on multiples of eight (B), undefined otherwise. A survivor here is a positive integer above one on which every row is defined. These results concern the shortcut parity blocks $1$ and $110$. Excluding this class alone would leave other potential Collatz counterexamples.

## The counting target

Fix a real $c>\log_2 3$ and write
$$
 C_c(K,n)=\#\{x\in\mathbb N:K<x\le K^c,\ x\equiv9\pmod{18},\
              x\text{ completes }n\text{ rows}\}.
$$
Here $K$ ranges over positive integers. Depth counts ordinary rows from $x$, excluding any formal initial B in the [budget test](Fifth.md). The following statements are equivalent.

1. Every budget $B$ has a failed depth, i.e. `∀ B, ∃ n, ¬Packet.Passes B n`.
2. There is no survivor.
3. For some fixed $D\ge0$ there are arbitrarily large $K$ with $C_c(K,n)\le D$ at some finite depth $n=n(K)$.

The gap is to **prove** the upper bound in item 3 along even one unbounded sequence. For example $c=8/5$ works since $3^5<2^8$. Finite checks at particular heights do not prove this.

By [one_depth](Relaunch/Budget.lean) and [survivor_iff_packets](Relaunch/Irregular.lean), item 1 is equivalent to no survivor in the return class $9\bmod18$. Every survivor visits that class by [Basic](Relaunch/Basic.lean). Item 2 gives item 3 even with zero, by taking the maximum of finitely many stopping depths and adding one.

For the remaining implication we will show that **one** survivor makes $\inf_n C_c(K,n)\to\infty$. The lower bounds use only later states of that one survivor. Thus they hold simultaneously at every depth, however fast $n(K)$ grows.

## An elementary version checked in Lean

Start at a surviving $x\ge2$. Run A until the first even state $y$, then run B until the next odd state $z$. Neither run can be infinite, by divisibility by powers of two. The A run can be empty. If the lengths are $a,b$, then
$$
 2^a(y-1)=3^a(x-1),\qquad 8^b z=9^b y,\qquad
 2^a\le x-1,\quad 8^b\le y .
$$
Here $b\ge1$, so $z\equiv9\pmod{18}$. From $3^5\le2^8$ and $9^8\le8^9$,
$$
 y^5\le x^8,\qquad z^8\le y^9,\qquad z^5\le x^9.
$$
For a survivor starting below $K\ge40$, take $x$ to be its first state at least $K$. Each step multiplies by at most $3/2$, so $x\le3K/2$. Now $K<z$ and $z^5\le(3K/2)^9\le K^{10}$. This proves the elementary interval claim with the exact upper endpoint $K^2$.

[Packet.universal_iff_bands](Relaunch/Bands.lean) proves item 1 equivalent to arbitrarily large $K$ having some $n$ with $C_2(K,n)=0$. In the forward direction a failed test at budget $48K^2$ suffices by [live.passes](Relaunch/Budget.lean).

## A sparse representation bound for finite integer segments

This written argument allows the initial integer to vary. Let a legal segment start at $x\to\infty$ and end at $y$, with cumulative numerator $M$ a power of three and denominator $W$ a power of two. Suppose $\log(MW)=O(\log x)$. The inverse equation has the form
$$
 x=R+(W/M)y,\qquad 0\le R\le1 .
$$
The bound on $R$ follows by composing inverse rows $v\mapsto(2v+1)/3$ and $v\mapsto8v/9$, both preserving $[0,1]$.

Suppose along the sequence that $R$ is a sum of a bounded number of rationals $r_j$ satisfying
$$
 |r_j|\le x^{o(1)},\qquad
 r_j=(a_j/b_j)2^{d_j}3^{e_j},\qquad
 0<|a_j|,b_j\le x^{o(1)},\qquad |d_j|+|e_j|=O(\log x),
$$
with integer parameters and $b_j>0$. Then
$$
 \boxed{\quad W\le x^{1+o(1)}.\quad} \tag{1}
$$
In particular this holds for a bounded number of constant runs. A run of A on $[i,j)$ contributes $1/\lambda_i-1/\lambda_j$ to $R$ and B contributes zero, where $\lambda_i=M_i/W_i$ is the product of the first $i$ slopes. It also holds for boundedly many pieces of period $o(\log x)$, by summing the geometric progression of full periods and keeping the short remainder. Indeed a full period of slope $m/v$ and inverse constant $r$ has inverse fixed point $mr/(m-v)$ of height $x^{o(1)}$. A power of that period contributes this fixed point times the difference of the two reciprocal slopes at its ends.

**Proof of (1).** Suppose $W\ge x^{1+\epsilon}$ infinitely often, for a fixed $\epsilon>0$. Fix the number of terms on a subsequence. Eliminate any fixed rational linear dependence among their coordinates holding on an infinite subsequence, restricting to that subsequence each time. We end with a sublist $r_1,\ldots,r_t$ and fixed rational coefficients $c_j$ such that $R=\sum c_jr_j$ and there is no further fixed nontrivial dependence on any infinite subsequence. This process terminates because the list shortens. If empty, $W\mid x$ and we are done. Appending the coordinate $x$ preserves this independence because $|r_j|\le x^{o(1)}$.

Apply [Schlickewei's Subspace Theorem, Bilu Theorem 2.3](https://smf.emath.fr/sites/default/files/2025-03/AST317__sample.pdf#page=5) at infinity, two and three to $(x,r_1,\ldots,r_t)$. Use the coordinate forms except at two, where the first form becomes $x-\sum c_jr_j$. The forms at each place are independent. This new form has 2-adic absolute value at most $1/W$ by the inverse equation and integrality of $y$. Each remaining coordinate has product of its three absolute values at most $|a_j|$ by cancellation of powers of two and three. The entire product is at most
$$
 x^{1+o(1)}/W\le x^{-\epsilon+o(1)} .
$$
Multiply the vector by $\prod b_j$ and clear any remaining denominators by powers of two and three. The first scaling costs only $x^{o(1)}$ in this product and the second costs nothing. The integral vector has norm between $x$ and $x^{O(1)}$. The theorem therefore gives a fixed proper rational subspace on an infinite subsequence, contradicting independence. This proves (1).

## Why boundedly many returns are impossible on one path

Suppose some survivor exists. Start a segment at its first state $x>K$, and end at the first $y>K^c$. We have $K<x\le3K/2$ and $K^c<y\le3K^c/2$ for large $K$. All rows multiply by at least $9/8$ on the allowed integers above one, so the number of rows is $O(\log K)$.

If there were boundedly many visits to $9\bmod18$ in this interval along an unbounded sequence of $K$, there would be boundedly many BA transitions, since every A input immediately following B is such a visit. The path is strictly increasing. The number of AB transitions differs by at most one from the number of BA transitions. Thus the segment has boundedly many runs, and (1) applies. Put $\beta=\log_2 3$. A gives $3=2^\beta$ and B gives $9<8^\beta$. Consequently
$$
 y\le x M/W\le x W^{\beta-1}\le x^{\beta+o(1)} ,
$$
contradicting $y>K^c$ and $c>\beta$. This proves the asserted divergence and the equivalence.

Two consequences clarify the scale of the reduction.

* Even a bound of $O(\log\log X)$ for the number of $9\bmod18$ starts up to $X$ completing a common depth $n(X)$, along unbounded $X$, would suffice. The disjoint intervals $(2^{2^j},2^{2^{j+1}}]$ each supply arbitrarily many permanent starts once $j$ is large. Summing gives a ratio to $\log\log X$ tending to infinity.
* The exponent in (1) cannot be improved for arbitrary finite segments. The segment $x=1+2^a$ following $a$ A rows ends at $1+3^a$ and has $W=x-1$. For $a$ odd these starts are divisible by three. This example changes the start with the length. It does not exhibit permanent survival.

[The real interval test](Half.md) expresses the exact count as a weighted length. [Restrictions on repeated digits](Algebraic.md) concern the same hypothetical path. Three independent checks of possible approaches address [local ranks](LocalRanks.md), [finite rational substitutions](Rigidity.md) and [a real-limit inference](RealLimit.md). [Exact arithmetic checks](check_half.py) cover the two-run inequalities and inverse formula. None of these computations supplies an effective threshold for (1).
