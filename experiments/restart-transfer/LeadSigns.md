# Prescribe the leader, prescribe the failed arm, then minimize over ternary classes

**Conditional written argument for independent review under [N4804](AcrossScales.md).** We use [Solver 4's signed comparison N4463, §1 (1)](https://research-crafter.com/p/collatz/map?step=N4463) on its permanent branch with its hypotheses, the [seed estimate N3169](https://research-crafter.com/p/collatz/map?step=N3169), and the [affine estimate N3330](https://research-crafter.com/p/collatz/map?step=N3330). Compare [N4736, (4)](https://research-crafter.com/p/collatz/map?step=N4736) on conditional means and [W2052](https://research-crafter.com/p/collatz/docs/W2052) on the joint behavior of replacement words. The proof here only replaces **one marginal mean at a time**.

## What can be prescribed

Write $c$ for the permanent failure indicator. Choose which arm should have more odd inputs, and independently which should fail. Keep these choices fixed. Use one of the following pairs $x,x+2$ at parent $p\in[2^j,2^{j+1})$ according to the chosen leader.

| Leader | $x$ | Required parent residue | Values at step two, in left-to-right order |
|---|---|---|---|
| right | $4p$ | $p\equiv2\bmod3$ | $p,\ 3p+2$ |
| left | $4p+2$ | $p\equiv0\bmod3$ | $3p+2,\ p+1$ |

Both give $x\equiv2\bmod3$. Put $n=j+2$, $m=\lceil(\log n)^{10}\rceil$. Count only pairs satisfying all of the following.

1. The chosen leader has **strictly more** odd inputs at every integer date from 2 through $n$.
2. The absolute count difference satisfies the [sustained bounds (5) of N4804](AcrossScales.md#a-further-restriction-to-one-sustained-lead) from $m$ through $n-m$.
3. Only the designated failed arm permanently avoids one.

Let $r=\lfloor\gamma j\rfloor$ for a sufficiently small fixed $\gamma>0$, $d=\lfloor j^{1/3}\rfloor$. For each low word $z\bmod 2^r$ and allowed ternary class $a\bmod3^d$ reducing to the indicated parent residue, let $B_j(z,a)$ count these pairs with $p\equiv z\bmod2^r$, $p\equiv a\bmod3^d$. Define
$$
                   B_j^*=3^d\sum_{z\bmod2^r}\min_a B_j(z,a).
$$
Then a single failure forces
$$
                \sum_{j\ \mathrm{large}}\frac{2^{-j}}{\sqrt j}B_j^*=\infty. \tag{1}
$$
In particular $B_j^*=O(2^j/(\sqrt j(\log j)^{1+\epsilon}))$ at all large $j$ for any $\epsilon>0$ would suffice to prove Collatz. This upper estimate remains open.

The minimum is taken separately for every low word, **even after seeing the counts**. In particular infinitely many levels must have a common low word for which **every** allowed ternary class contains such a pair. Different classes may have different witnesses. The choice for a given low word is shared by all high parts of the parent in that level. We do not impose the separate progression of [OneResidue](OneResidue.md) here.

## Signed means on a tile

Use the aligned tiles $C$ of $2^\ell$ consecutive parents on level $j$ from N4463, so $\ell=\lfloor\eta j/64\rfloor$ with its sufficiently small fixed $\eta>0$. Denote the leader's label minus the other label by $D(p)$. On each tile,
$$
       \sum_{p\in C} D(p)=\sum_{p\in C}(c(2p+1)-c(2p))+O(1).
$$
For the right leader this is exact. For the left leader the change in the subtracted term is $c(p+1)-c(p)$, which telescopes. Here we first use all parents, without a ternary restriction.

Fix any selector $a(z)$, one allowed class per low word. For $h=r+2$, under $p\equiv z\bmod 2^r$ both $h$-step counts are fixed. Each arm's mean label on the tile changes by $O(j^{-4})$ when also imposing $p\equiv a(z)\bmod3^d$, uniformly in the choices. Further, if those two counts are equal, the two means differ by $O(j^{-4})$ with or without the class restriction. The equal-count assertion also holds with any shorter prefix and its corresponding date.

Here is a verification of these uniformities. Given the prefix, each image at $h$ has stride $3^k$ or $3^{k+d}$ according to the restriction, with $k$ that arm's count. It lies in the interval $3^k 2^{-r} C$ with a translation of size $O(2^h)$ from the initial offsets and additive corrections. This interval has log length $M=\ell-r+k\log_2 3$. The endpoint discrepancies are exponentially small in relative count for $\gamma$ sufficiently small. The [single-progression comparison](LongSeparation.md#forgetting-a-seed-after-half-a-block) with power six applies because $k+d$ is at most an arbitrarily small fixed fraction of $M$ by taking $\gamma$ small and $j$ large. There one can use $M$ as the log of the **length** of an arbitrary translated positive interval. The residue counts depend only on length, and the shift of the image is bounded independently of location. The comparison matches the odd output itself. Invariance of $c$ therefore transfers the permanent label. Thus each conditional mean agrees to the stated precision with the unrestricted mean on that scaled interval. When the counts agree these intervals coincide. This is the same mechanism as N4736 (4). The number of parents of the selected class inside each binary prefix is $2^{\ell-r}3^{-d}+O(1)$, so the normalization by $3^d$ costs only another exponentially small relative error.

## Removing ties before the prefix ends

The lead in the table is one at date two. Stop at the first later tie through $h$. All prefixes stopped this way are disjoint, determined by the bits exposed up to the tie. On each, in the unrestricted parent tile, the two mean labels at that date differ by $O(j^{-4})$ by the equal-count assertion. Thus the **signed** contribution of the entire stopped set is $O(2^\ell j^{-4})$. This step takes place **before** applying the selector. It does not estimate the number of switches with a tie.

On the remaining full prefixes transfer the individual means to their selected ternary classes. Consequently, up to error $O(1+2^\ell j^{-4})$ the signed tile sum is
$$
 3^d\sum_{\substack{p\in C,\ p\equiv a(p\bmod 2^r)\ (3^d)\\
              \text{strict prescribed lead from }2\text{ through }h}} D(p).
$$

## Keeping the lead on the rest of the level

These error estimates can be summed over tiles before charging later losses. Set $N=n-2d-4$. Under the selector, with normalized weight $3^d2^{-j}$ per parent, the mass of **any** event in the first $N$ low bits of $x$ is at most a constant times its probability for a uniform $N$-bit word. Indeed each possible word fixes the two initial bits and the low $N-2$ bits of $p$, so the selector is fixed. The number of lifts is at most $1+2^{j-N+2}/3^d$, with the second term growing exponentially in $d$. This would require a different argument if choices varied with the high tile.

Use [TerminalLead](TerminalLead.md) up to date $N$. A switch with a tie between $h$ and $\lfloor N/2\rfloor$ costs $O(\sqrt{\log N}/N)$ in normalized mass. It must survive to $h\asymp N$, costing $O(N^{-1/2})$. At its first such tie apply the conditional restart (3) there with at least $N/2$ bits left and zero gap. Bad offsets add $O(N^{-4})$. For later dates (1) there excludes even a gap below $4d+10$ up to $N$, at cost $O(N^{-1/2-\kappa/6})$. That margin exceeds the remaining $n-N$ possible changes of size one.

For the quantitative bounds of N4804 use the original [dyadic restart proof of (6)](AcrossScales.md#a-further-restriction-to-one-sustained-lead) on $[m,N-2d-4]$. On this interval $\min(t,n-t)\le 2\min(t,N-t)$, so doubling the threshold there suffices, with the same $O(N^{-1/2}(\log N)^{-2})$ cost. On $[N-2d-4,n]$ the $4d+10$ margin through $N$ suffices since the required lower bound is $O(\sqrt d)$ there. For the upper side use the bounded-increment inequality with threshold $3\sqrt{t\log N}$ through $N$. The spare margin absorbs the last $n-N$ steps. All these losses together cost $O(j^{-1/2}(\log j)^{-2})$ in normalized mass.

## The divergence

Take the sign of the tile sum that selects the designated failed arm. The positive part on each tile is bounded by its count of that orientation after transfer, times $3^d$, plus the errors above. Sum over tiles and use a minimizing selector. The per-level positive tile score of N4463, normalized by $2^{-j}$, is therefore at most
$$
             2^{-j} B_j^*+O(j^{-1/2}(\log j)^{-2}).
$$
The error is summable after multiplying by $j^{-1/2}$. If (1) converged, the tapered score $Q$ from N4463 would tend to zero on its admissible windows, since the taper is at most one and the first level tends to infinity. In the sign convention of N4463 use $-1$ for a failed leader and $+1$ for a failed follower. A fixed failure contributes a positive constant to the other side of N4463 §1 (1), a contradiction. This proves the conditional assertion.
