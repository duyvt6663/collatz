# How quickly would a failure have to become visible?

**Follow-up to [N4435](https://research-crafter.com/p/collatz/map?step=N4435), for independent review.** A failure means an ordinary Collatz orbit that never reaches one. Write $T$ for the shortcut, with even rule $z/2$ and odd rule $(3z+1)/2$. Time here always counts shortcut steps. Take $L=\log_2Y$, fixed $0<\epsilon\le1$ and
$$
 I_Y=\{Y<z\le(1+\epsilon)Y:z\equiv535\bmod576\},\qquad
 \tau_H(z)=\min\{t\ge0:T^t z\le H\},
$$
with minimum of the empty set infinite. We have no $o(Y^{4/5})$ upper bound on **all** failures in $I_Y$. The following results locate a smaller set on which such an upper bound would suffice.

## A window for first entry into small values

Let $H=H(Y)\to\infty$ be **any** cutoff at most $Y^{1/20000}$. An example is $H=\lceil\log_2 Y\rceil$ for large $Y$.

* **Unconditionally**, at most $O(Y^{0.79998})$ starts in $I_Y$ have $\tau_H\le1.98L$. This counts successful and unsuccessful orbits together.
* **If one failure exists**, then $\gg Y^{9017/11250}$ failures in $I_Y$ satisfy
$$
                  1.98L<\tau_H\le3.17L. \tag{1}
$$
   The exponent is $0.801511\ldots>4/5$. Thus even $O(Y^{4/5})$ failures just in (1), along any unbounded sequence of $Y$, would prove ordinary Collatz. Outside this window no upper bound is required for that implication.

For example with $H=\lceil L\rceil$, count only the orbits in (1) that are still missing one by an additional deadline of our choosing. If their count is $O(Y^{4/5})$ on an unbounded sequence, the same conclusion follows. Should Collatz hold, taking the maximum hitting time of the finite set always supplies such a deadline.

The second assertion follows from the first and [the timed predecessor bound](Pressure.md). Take a fixed odd failed target prime to three on the orbit of one failure. Eventually $H$ includes that target. Its many distinct predecessors arrive by $3.17L$ and are themselves failures. Subtract all early entrances from their number. Nontrivial cycles are included. Convergent targets also have many timed predecessors, so a count of entrances alone cannot give the missing upper bound.

## Proof of the upper bound

For $1\le H<Y$ and $t\ge0$ we show
$$
 \#\{z\in I_Y:\tau_H(z)\le t\}
 \ll Y^{1/5} H^{4/5} 2^{303t/1000}. \tag{2}
$$
This is uniform in $\epsilon$. The proof uses only that the starting integers are odd and prime to three. Put $s=1/5$, $d=303/1000$, $D=2^{30}$. By [the upper certificate](Pressure.md#the-finite-inequalities) for these parameters, the positive bounded weights $w$ on odd units satisfy
$$
 \sum_j 3^s 2^{-(s+d)j}w(u_j)\le(1-136/D)w(v),
 \qquad u_j=(2^jv-1)/3 ,
$$
where only positive integral predecessors prime to three occur. All $j\ge1$ are covered, including the unchecked tail via the geometric estimate in the certificate proof.

**Visits to one odd state.** Fix an odd unit $a$. Take the finite tree of simple inverse paths from $a$ up to shortcut cost $b$. Each node is a path occurrence, ending at an odd integer $v$ at accumulated cost $l$. Give it mass
$$
 M=w(v)v^{-s}2^{-dl}\prod_{\substack{p\text{ strict ancestor}\\p<D}}(1-1/(2p))^s .
$$
Every inverse edge costs at least one. At a parent $p<D$ the extra product factor absorbs the entire affine correction $(1-1/(2^jp))^{-s}$. At $p\ge D$ the correction is at most $(1-1/(2D))^{-1}$. Thus at every vertex the children have total mass at most $(1-68/D)$ times the parent mass. The product on a simple path is at least $D^{-s}=1/64$ by multiplying $1-1/(2p)\ge p/(p+1)$ over a subset of $1,\ldots,D-1$.

Sum over **all nodes**, including internal visits. Every nonroot mass occurs once as a child. Consequently $(68/D)\sum M\le w(a)a^{-s}$. Each odd start prime to three at most $2Y$ reaching $a$ for the first time by cost $b$ gives a distinct node with mass $\gg Y^{-s}2^{-db}$. Its path to the first visit is simple by determinism, and all intervening odd inputs are prime to three. This proves an upper bound $\ll (Y/a)^s 2^{db}$ on the number of such starts. In particular, repeated visits to the starting size range do not create a factor of $\log Y$.

**First entry may be even.** From the first state $\le H$ strip its powers of two to reach an odd $a\le H$. It takes at most $\log_2(H/a)$ more steps. This odd state is prime to three, and there is a first visit to it by $b=t+\log_2(H/a)$. Summing the single-state estimate gives
$$
 \ll Y^s2^{dt}H^d\sum_{a\le H}a^{-s-d}
 \ll Y^s2^{dt}H^{1-s}
$$
since $s+d=0.503<1$. This proves (2). Inserting the indicated $H,t$ gives exactly $1/5+(4/5)/20000+0.303\cdot1.98=0.79998$ in the exponent.

**A simultaneous version.** The number of $z\in I_Y$ with
$$
 t+\tfrac83\log_2(T^t z)\le1.98L
 \quad\text{at any integer time }t\ge0
$$
is $O(Y^{0.79994})$. For $2^i\le T^t z<2^{i+1}$ use (2) with $H=2^{i+1}$ and deadline $1.98L-8i/3$. For large $Y$ every nonempty range has $H<Y$. The bounds sum geometrically since $4/5-(8/3)0.303=-0.008$. This version allows the tested state and time to depend on the orbit.

## What a finite upper bound would already imply

Suppose at some integer time $n(Y)$ at most $O(Y^{4/5})$ of **all** $z\in I_Y$ have not yet reached one along an unbounded sequence of $Y$. Then, on this sequence for all sufficiently large $Y$, **every** odd integer $1<a\le Y^{9/100}$ prime to three reaches one by time
$$
                   n(Y)-\lfloor2.05L\rfloor . \tag{3}
$$

Indeed fix any such $a$, without requiring that it fail. In [the construction with an identifiable long step](Incoming.md), the marker root $r$ has size comparable to $a$ and is nonperiodic. The tree at $X\asymp_\epsilon Y$ gives lower discounted mass $\gg(X/r)^{0.875}$ at discount $0.005$ and upper mass $\ll(X/r)^{0.2}$ at discount $0.303$. Choose
$$
 2.05<A<(675/298)\cdot0.91 .
$$
Leaves arriving at $r$ before $A\log_2 X$ contribute at most $O(X^{0.298A}(X/r)^{0.2})=o((X/r)^{0.875})$ to the lower mass uniformly in $a$. The same Hölder calculation as in [the timed bound](Pressure.md) leaves $\gg (Y/a)^{2113/2384}$ starts after placement, each visiting $a$ for the first time after $2.05L$. The placement takes bounded time and stays above $a$ before its terminal leaf. Since $0.91\cdot2113/2384>0.8$, some such start reached one by $n(Y)$. No visit to one can precede an odd target $a>1$. This proves (3).

## Scope of the checks

[Cutoff.lean](Relaunch/Cutoff.lean) proves the finite mass and count inequalities under the local budget hypotheses, a two-weight time split, and the main numerical comparisons of exponents. [The pressure verifier](check_pressure.py) checks the five large finite inequalities using integer arithmetic. [Additional checks](check_fast.py) test the first-entry accounting and time conversions. The passage from the arithmetic to these asymptotic statements is a written proof, independent of the positive-density input used in [the sparse test](Pruned.md).
