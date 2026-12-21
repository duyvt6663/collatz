# Two independent offsets can eliminate nearly three times the radius in the exponent gap

**Written obstruction for independent review, following [N5011](EndpointBoxes.md).** This argument uses the [$S$-adic Subspace Theorem in dimension two](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1) and the affine meeting bound [N3330](https://research-crafter.com/p/collatz/map?step=N3330). It gives an upper bound for boxes larger than the small ones forced in N5011. It does not show that the lower bound there reaches the size treated here.

Write $c$ for the permanent failure indicator under the shortcut map $T$. Consider the event
$$
 \mathcal B(X;G,r):\qquad
 c(3^i(X+e)+b)=0,\qquad c(3^{G+i}(X+e)+b)=1
$$
for **every** $0\le i\le r$ and $|e|,|b|\le 2^r$ integral. Always take $X$ sufficiently large for all displayed starts to be positive. If $G\le r$ the requirements overlap. For $r<G\le 2r$ they are also impossible. Indeed choose $Z=X+e$ divisible by $2^{G-r}$ with $|e|\le2^r$. Then $3^rZ-1$ and $3^G Z-2^{G-r}$ are in the two required families and agree after $G-r$ odd and even steps respectively.

## Upper bound past the elementary cutoff

Let $X$ be uniform in an arithmetic progression of odd stride with at least $2^n$ terms. Fix constants $C\ge3$ and $0<\epsilon<1$. For $r$ sufficiently large, $n\ge4r$ and $2r<G\le Cr$,
$$
 \Pr(\mathcal B(X;G,r))\ll_C
    \frac{(G-(3-\epsilon)r)_++\sqrt r}{\sqrt n}.                        \tag{1}
$$
The implied constant is independent of $\epsilon$, while the onset may depend on $C,\epsilon$. In particular whenever $G\le(3-\epsilon)r$ and $r\asymp\sqrt j$ on the tiles of N5011, the fraction is $O(j^{-1/4})$, uniformly in the tile and its selected ternary class. Indeed $X$ has odd stride $3^{3h/2}$ with exponentially many terms, so take $n$ a sufficiently small linear fraction of $j$. This bound is summable with weight $1/j$.

## Prescribing the low bits

For $r\le a\le Cr$ and $r\le t\le(2-\epsilon)r$, **every** residue modulo $2^t$ can be written
$$
                         3^a e+b,\qquad |e|,|b|\le 2^r                \tag{2}
$$
for all sufficiently large $r$.

In fact the lattice of $(e,b)\in\mathbb Z^2$ with $2^t\mid 3^a e+b$ has determinant $2^t$. Its shortest nonzero vector in the maximum norm has length greater than $2^{t-r}$ eventually. Suppose otherwise, and set $U=3^a e$, $V=b$ for such a vector. Neither coordinate is zero since $|e|,|b|<2^t$ and $3^a$ is odd. Use the two independent forms $U,V$ at infinity, $U+V,V$ at two, and $U,V$ at three. With the usual normalized absolute values,
$$
 |UV|_\infty\,|(U+V)V|_2\,|UV|_3
      \le 3^a 2^{2(t-r)}2^{-t}3^{-a}
      \le 2^{-\epsilon r}.
$$
The height $H=\max(|U|,|V|)$ is at most $2^{(C\log_2 3+1)r}$. The product is therefore $<H^{-\epsilon'}$ for some fixed $\epsilon'>0$. By the $S$-adic Subspace Theorem for these fixed rational forms at $S=\{\infty,2,3\}$, the integer points satisfying this inequality lie on finitely many rational lines. If using a primitive statement, divide both coordinates by their gcd. This can only decrease the product since the product of the gcd's absolute values over these three places is at least one, while the height decreases. But
$$
                    |U/V|\ge 3^r/2^{t-r}\ge(3/2)^r,
$$
which is unbounded and $V\ne0$. This proves the shortest-vector claim.

By [Minkowski's second theorem, Theorem 4.1](https://cs.nyu.edu/~mishra/PUBLICATIONS/LectureNotesLatticesBasesReduction.pdf#page=13) applied to the unit square in the maximum norm the product of the two successive minima is at most $2^t$. Thus there are two independent lattice vectors with maximum norm at most $2^r$. Starting from any representative of a given residue and rounding its two real coordinates in this lattice basis to nearest integers gives a representative of maximum norm at most $2^r$. This works even if those vectors generate just a sublattice. This proves (2).

## Removing the adjusted count gap

Set
$$
                t=\min(G-r,\lfloor(2-\epsilon)r\rfloor).
$$
After exposing $X\bmod2^t$, use (2) **independently** in the two families to choose
$$
       U=3^r X+d_0\equiv-1\pmod {2^t},\qquad
       V=3^G X+d_1\equiv0\pmod {2^t},
$$
where $d_0=3^r e_0+b_0$, $d_1=3^G e_1+b_1$ with the permitted offset bounds. The choices depend only on the exposed bits. The box condition requires opposite labels even when the two offsets are different.

The first $t$ steps of $U$ are odd and the first $t$ steps of $V$ are even. Thus, putting $g=G-r-t\ge0$,
$$
 U'=T^t U=3^t(U+1)2^{-t}-1,\qquad V'=T^t V=2^{-t} V,
$$
$$
 V'=3^g U'+c_0,\qquad c_0=3^g+2^{-t}(d_1-3^{g+t}(d_0+1)).
$$
The offset is integral, is independent of all remaining bits, and satisfies $\log(2+|c_0|)=O_C(r)$. In the independent uniform experiment on $X\bmod 2^n$, $U'$ has odd slope $3^{r+t}$ in the remaining high digits, so it is uniform modulo $2^{n-t}$ at this restart. By N3330, avoiding an aligned meeting of $U',V'$ for another $n-t$ steps costs at most
$$
                   O_C((g+\sqrt r)/\sqrt{n-t}).
$$
This test for nonmeeting is determined by the first $n$ bits of $X$. The actual progression gives each residue at most twice its uniform probability, so the same bound up to constants holds for the required opposite labels. Since $n-t\ge n/2$ and $g\le(G-(3-\epsilon)r)_++1$, this proves (1).

The obstruction comes from forcing a prescribed parity word on each side by the two integer offsets. For boxes below this threshold a nonzero count gap of size comparable to $G$ may remain, so this calculation alone gives no decay on the original N5011 scale.
