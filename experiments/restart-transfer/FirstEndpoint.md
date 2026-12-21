# The least failed integer would be exactly four times the first gap-two witness minus one

**Unconditional, with [Lean proofs](Relaunch/Endpoint.lean) for review under [N4953](https://research-crafter.com/p/collatz/map?step=N4953).** Use the shortcut $T$ and write $A(v)$ for reaching one. A witness at gap $G$ is a positive integer $X$ satisfying
$$
                 A(X),\qquad \neg A(3^G X-1).
$$
The word gap here denotes the difference in the initial powers of three, as in N4953. We treat all positive $X$ first. The sparse progression in N4953 imposes additional conditions.

## Exact endpoints at arbitrary gap

For every $G\ge0$ and positive $X$,
$$
        T^G(2^G X-1)=3^G X-1,\qquad T^G(2^G X)=X.                 \tag{1}
$$
Every step on the first arm is odd, every step on the second is even. In particular the witness question is a question about consecutive integers. The formula also gives $D_G(2^d q)=D_{G+d}(q)$ for $D_G(X)=c(3^G X-1)-c(X)$ and the permanent failure label $c$.

The original triple lifts in [N4953](TileChoice.md) hold exactly. If $h=2n\ge6$, $u=1+2^h a$ and $1+3^n a=2^p X$, then
$$
     (T^{h+p}u,T^{h+p}(3u))=(X,3^{p+1}X-1)
$$
with odd counts $n,n+p$. The proof uses the low-word identity $T^t(z+2^t a)=T^t z+3^{K_t(z)}a$, with the first $t$ parities unchanged. At date $h$ the two values are $V=1+3^n a$ and $3V-1$, with counts $n,n$. Apply (1) on the second arm and strip the $p$ halvings on the first. See `endpoint_run`, `endpoint_lift`, `endpoint_pair` and `endpoint_lift_status`.

## A first witness without any density input

Let $m$ be the least failed positive integer if one exists. It satisfies $m\equiv3\bmod4$ since even starts and starts above one congruent to one modulo four descend in at most two steps. It cannot be two modulo three, since the positive odd predecessor $(2m-1)/3$ would be smaller. Three reaches one. Write $m=4X-1$ with $X>1$. Then $3\nmid X$ and
$$
 \begin{array}{c|ccccc}
 v & X-1&X&3X-1&9X-1&27X-1\\ \hline
 A(v)&\text{yes}&\text{yes}&\text{yes}&\text{no}&\text{no}
 \end{array}                                                     \tag{2}
$$
The first three entries are smaller than $m$. The fourth follows by (1). For the fifth use the [N4952 fork](TripleDescent.md) at $m$. Since $(m-1)/2$ succeeds, $2m+1=8X-1$ must fail, so apply (1) once more. **Either** of the two failed columns can therefore be used to contradict minimality.

If $X$ is odd it is seven modulo eight. Indeed if $X\equiv1\bmod4$ then $(9X-1)/4<m$ is reached by two halvings. For $X\equiv3\bmod8$, the value $(9X-1)/2$ is one modulo four so its next two steps lead to $(27X-1)/8<m$. Both cases contradict (2).

For every positive $X$, (1) and minimality give
$$
   X\text{ is the least gap-two witness}
   \quad\Longleftrightarrow\quad 4X-1\text{ is the least failure}.
$$
In the forward direction $4X-1$ fails, and any smaller failure would give a smaller gap-two witness by (2). The reverse follows since every earlier witness would give a smaller failure. In particular every positive predecessor of any state on either failed trajectory in (2) must be at least $4X-1$. Finding even one smaller predecessor would disqualify this candidate.

## Finite and infinite criteria

For **every integer $H\ge0$**, convergence through $4H+2$ is equivalent to the following test. For $1\le X\le H$ prime to three, with $X$ even or seven modulo eight, whenever $X-1,X,3X-1$ all reach one, at least one of $9X-1$ and $27X-1$ must reach one. A least failure through the stated cutoff must be three modulo four, and so has $X\le H$. Conversely $4X-1$ is already within the cutoff. This is `endpoint_cutoff`. One can check the test in increasing order, since all three antecedents for $X>1$ lie below $4X-1$. At $X=1$ the antecedent fails since zero stays at zero.

Even without the arithmetic restrictions, the universal implication
$$
 \boxed{\quad X>0,\ A(X)\quad\Longrightarrow\quad
                  A(9X-1)\ \text{or}\ A(27X-1)\quad}
$$
is equivalent to Collatz by `endpoint_universal`. This equivalence does not prove the implication. A [separate finite certificate](EndpointDescent.md) handles $81X-1$. The analytic question for growing gaps on the N4953 progressions is addressed separately in [EndpointBoxes](EndpointBoxes.md).
