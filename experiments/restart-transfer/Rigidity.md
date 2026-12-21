# Which rational functions can shorten an entire family of starts?

**Written proof for review.** A finite list of rational formulas cannot uniformly replace long surviving prefixes by smaller starts that also survive for a growing number of rows. This is true even if the choice of formula can depend arbitrarily on the input. The key point is a rigidity property of the inverse branches. Its symbolic part is verified in [Lean](Relaunch/Rigidity.lean).

## A finite obstruction

Fix finitely many nonconstant rational functions $R_1,\ldots,R_s\in\mathbb Q(X)$ and prescribe any finite word $w$ in A and B. There exist a finite extension $u$ of $w$ and a constant $K$ with the following property.

* Every ordinary start $x\equiv3\pmod9$ reading $u$ has **no** defined integer image $1<R_j(x)<x$ that completes $K$ rows.
* If the initial word starts with A, the same conclusion holds for $x\equiv9\pmod{27}$ reading $u$, when the smaller images are required to belong to $9\pmod{18}$. In this case $x$ itself belongs to $9\pmod{18}$.

Any prescribed finite continuation can be appended to $u$, with arbitrarily large ordinary inputs in either applicable class. Initial emptiness of $w$ is allowed and one can prescribe A for the second version. Floors of rational affine formulas with fixed denominators are covered by splitting into finitely many residue cases.

The assertion is about uniform replacement on finite prefixes. Those inputs may depend on the continuation. A rule required to work only for a genuinely infinite ordinary survivor is outside this conclusion.

## The symbolic fact

Read A on odd inputs and B on multiples of eight. Their inverse maps are
$$
 S_A(t)=(2t+1)/3,\qquad S_B(t)=8t/9.
$$
Use the 2-adic integers $\mathbb Z_2$ to store compatible residues at every binary precision. Both inverses are defined there. The valuation $\nu_2$ of a nonzero difference counts its common low bits. Write $S_u$ for the composition in word order, so $S_{AB}=S_A\circ S_B$. Its inverse $F_u$ is the forward affine action of $u$. Let $D_u$ count one bit per A and three per B.

The starts reading $u$ form precisely the ball $S_u(\mathbb Z_2)$, one residue modulo $2^{D_u}$. Indeed the two one-step images are the odd and the multiple-of-eight balls, and each inverse adds its bit width to the valuation of every difference. For an infinite word $p$ these nested balls give one point $X(p)$. Write $C$ for all such points. For distinct $p,q$,
$$
 \nu_2(X(p)-X(q))=D_{p\wedge q},
$$
where $p\wedge q$ denotes their common prefix. After that prefix one input is odd and one is even.

Suppose a map $g$ of infinite words into themselves satisfies
$$
 D_{g(p)\wedge g(q)}=k+D_{p\wedge q}\qquad(p\ne q),\qquad k\ge0.
$$
Then $g(p)=vp$ for one fixed finite word $v$ of bit width $k$.

For $k>0$, every output has the same first row. Its width is at most $k$, as seen by taking inputs with distinct first rows. Strip this output row and subtract its width from $k$. At $k=0$, the two input classes must go to different first rows. Two A-inputs can first differ at depth one. Two B-outputs would have to agree through three bits. Thus A maps to A and B to B. Restrict to either input class, strip the common first row on both sides and iterate. Every row is fixed. The proof does not assume surjectivity. The formal statements are `Rigidity.Scales.unit_id` and `Rigidity.Scales.prefix`.

## Applying it to rational functions

First take a nonconstant affine map $L$. If $L(C)\subset C$, its slope has nonnegative valuation because $0,1\in C$. The symbolic fact gives $L=S_v$ on $C$, hence identically. In particular if $L(S_w(C))\subset C$, then $L=S_v\circ F_w$ for some $v$.

Now write $R=P/Q$ in reduced form. On any prescribed cylinder $S_w(C)$ choose a point $a$ where both $Q$ and $P'Q-PQ'$ are nonzero. Such a point exists since the cylinder is infinite and the second polynomial is nonzero in characteristic zero. Near $a$ the identity
$$
 R(x)-R(y)=(x-y)\frac{U(x,y)}{Q(x)Q(y)},\qquad
 U(x,y)=\frac{P(x)Q(y)-P(y)Q(x)}{x-y}
$$
gives
$$
 \nu_2(R(x)-R(y))=\nu_2(x-y)+\nu_2(R'(a)).
$$
Indeed $U$ is a polynomial, $U(a,a)\ne0$, and the valuations of the nonvanishing factors are locally constant. Choose a subcylinder $S_t(C)$ there, with $D_t+\nu_2(R'(a))\ge0$.

If $R$ sends every nonpole of $S_w(C)$ into $C$, the symbolic result applied to $R\circ S_t$ gives $R\circ S_t=S_v$ on $C$. Equality on this infinite set forces a rational-function identity. Thus $R$ is affine, and applying the affine case on the original cylinder yields
$$
 \boxed{R=S_b\circ F_w\text{ for some finite word }b.}
$$

Otherwise there is a nonpole $a$ in the cylinder with $R(a)\notin C$. A finite binary precision detects the failure. Either the output is not a 2-adic integer, or it reaches a forbidden residue after finitely many rows. By continuity this rejection holds throughout a smaller ball, which we can take to be $S_{w'}(\mathbb Z_2)$ for an extension $w'$ of $w$. This controls every ordinary input in that ball, including those that stop later.

## Returning to positive integers

In the identity case, any integral image $y=R(x)>1$ with $x$ reading $w$ reads $b$ and satisfies $F_b(y)=F_w(x)$. Both row maps are injective on their domains, and A outputs are $1\pmod3$ while B outputs are multiples of nine. Hence the combined partial map is injective. Since it strictly increases above one, $y<x$ at a meeting forces $y$ to be a strict predecessor of $x$.

An input $x\equiv3\pmod9$ has no predecessor. For $x\equiv9\pmod{27}$ the only predecessor is $8x/9\equiv2\pmod3$, which has no predecessor of its own and is even. Thus no smaller return-class input can merge with $x$ in the second version.

Apply this dichotomy one function at a time, keeping the current cylinder for a merger and shrinking it for a rejection. Earlier certificates persist on every subcylinder. The largest rejection depth, or one if there are none, gives $K$. After any further finite continuation the binary residue of the new cylinder can still be combined with the desired odd modulus by the Chinese remainder theorem, proving the finite obstruction.

## Reproduction

The dichotomy can be implemented with ordinary integer arithmetic. Detect the affine identity by evaluating $R\circ S_w$ at zero and one and stripping their common rows until the slope valuation is exhausted. For any remaining rational function, search extensions for the finite rejection. After clearing coefficient denominators, $x\equiv r\pmod{2^D}$ fixes $P(x)$ and $Q(x)$ modulo $2^D$. If $\nu_2(Q(r))=j<D$, either $P(r)$ is not divisible by $2^j$ or the quotient is fixed modulo $2^{D-j}$. This suffices to certify rejection for the entire cylinder. The search terminates by the dichotomy.

[check_rigidity.py](check_rigidity.py) starts from ABAA and tests 16 rational formulas, including inverse branches, affine shifts and nonlinear maps. It finds ABAAAA with $K=4$, four merger identities and twelve rejections. It then checks every nine-row continuation in both integer classes, 1,024 starts and 3,584 eligible smaller integer images. These computations illustrate the theorem. The rational-function and integer arguments above are written proofs, separate from the Lean verification of the tree lemma.
