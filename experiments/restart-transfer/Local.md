# Ordinary Collatz failures in a short interval with any prescribed initial rows

**Written proof for review.** This result combines [N4410](https://research-crafter.com/p/collatz/map?step=N4410) with a way to place ordinary predecessors in one residue class, a short interval and a prescribed parity pattern simultaneously. It addresses both cycles and unbounded orbits. The last section returns to the [anchored list](AnchorLists.md).

Fix $0<\epsilon\le1$ and a nonempty finite word $P$ in A and B beginning with A. For an integer $K$ let $S_P(K)$ consist of
$$
 K<x\le(1+\epsilon)K,\qquad x\equiv9\pmod{18}
$$
such that $x$ follows $P$ under the [partial map](README.md) and the very next state, after the last row, is $2\bmod8$. Thus the partial map **stops there**. We continue the ordinary Collatz orbit from $z=4x-5$ with no restriction on its later parity word.

## Consequences of the predecessor theorem

1. For any fixed positive target $a$ with $3\nmid a$, $\gg_{a,\epsilon,P} K^{4/5}$ distinct $x\in S_P(K)$ have $4x-5$ reaching $a$ for every sufficiently large $K$. The same bound holds for coalescence with any fixed positive target.
2. If even one positive integer fails to reach one, the number of $x\in S_P(K)$ for which $4x-5$ fails to reach one is $\gg_{\epsilon,P} K^{4/5}$ for every sufficiently large $K$. A single fixed failure can be used throughout. In particular, for **any one** choice of $P,\epsilon$, ordinary Collatz is equivalent to
$$
 \liminf_{K\to\infty} K^{-4/5}
 \#\{x\in S_P(K):4x-5\text{ never reaches one}\}=0.
$$
   The numerator can be replaced by the number still missing one after a chosen finite time $n(K)$, with an existential choice of those times. In the forward direction take the maximum hitting time on each finite set. In reverse, every permanent failure survives every finite test.
3. Put $k=2+\#\mathrm A(P)+2\#\mathrm B(P)$. Even when $P$ varies with $K$, the lower bounds are $K^{4/5-o(1)}$ if $3^k=o(\log K)$. In this version a sufficient test is a fixed power saving below $4/5$ along an unbounded sequence.

**One-row example.** For $P=\mathrm A$, the stop condition $(3x-1)/2\equiv2\bmod8$ says $x\equiv7\bmod16$. With $x\equiv9\bmod18$ this becomes $x\equiv135\bmod144$, or $z\equiv535\bmod576$. Thus a single ordinary failure forces $\gg_\epsilon Y^{4/5}$ failures in this single residue class in **every** sufficiently large $(Y,(1+\epsilon)Y]$. To pass to the $z$ interval take $K=\lceil(Y+5)/4\rceil$ and use $\epsilon/2$ in the $x$ interval. Every one of these inputs exits the partial rule after one row.

These are counting criteria. No upper bound of the required strength on ordinary failures is proved here.

**External input.** We use [the statement of universal_predecessors_ge_rpow_four_fifths at c267c69](https://github.com/linhkid/collatz/blob/c267c69d84eaabcec6cbb0fcef9870def5ad6e76/Collatz/UniversalPredecessors.lean#L480-L492), from Linh's Gemini Agent. For every fixed $a>0$ prime to three, at least $c_a X^{4/5}$ integers in $[1,X)$ reach $a$ for all sufficiently large $X$. We use this as a cited theorem. The separate module is outside the Lean build of this experiment.

It suffices to prove the first claim for **odd** $a$ prime to three. Any positive target prime to three has an odd predecessor $(2^h a-1)/3$ prime to three for a suitable $h\ge1$ with $2^h a\equiv4\bmod9$. Also every positive orbit reaches an odd integer prime to three. Strip initial factors of two, then if necessary perform one odd step and strip factors of two again. For a counterexample the resulting odd target still fails to reach one. This proves the other assertions from the first. The [repository](../../Collatz/Statements.lean) uses the ordinary map with odd step $3z+1$. In the proof we use its shortcut $T_1$, with odd step $(3z+1)/2$, preserving visits to odd targets. One accelerated odd step means moving from an odd input to the next odd state.

## A bounded-multiplicity construction

Let $d$ be the number of bits in the shortcut word for $P$ followed by two extra ones. There are $k$ ones. We show that for a constant $B_\epsilon>0$, every integer
$$
 1\le n<X=\left\lfloor K\,2^{-B_\epsilon(d+3^k)}\right\rfloor
$$
can be sent to an $x\in S_P(K)$ such that $4x-5$ visits the first odd state prime to three on the orbit of $n$. The multiplicity of this assignment is bounded solely in terms of $\epsilon$. It applies to any subset of the inputs, even on cycles. Since $d\le2k$, taking the inputs in the basin of $a$ proves the claimed bounds by the cited theorem. Indeed their first odd state prime to three is at or before their visit to $a$.

### 1. Retain the initial powers of two

Write $n=2^p u$ with $u$ odd. If $3\nmid u$ take $v=u$, $b=0$. Otherwise write $3u+1=2^b v$, $v$ odd. Then $v$ is odd and prime to three, and $2^{p+b}v\le4n$.

For such an odd $t$ we can take a predecessor $(2^h t-1)/3$ of the same kind with $h$ in any six consecutive positive integers. Choose $2^h t\equiv4\bmod9$. Use two successive predecessors from $v$, with
$$
 h_1\in6\lfloor p/6\rfloor+[1,6],\qquad
 h_2\in6\lfloor b/6\rfloor+[1,6] .
$$
Call the result $w$. Then $w\le 2^{14}n/9$. From $w$, the first two accelerated odd steps recover $v,h_2,h_1$, so at most 36 pairs $p,b$ and hence at most 36 inputs are possible. This prevents a loss of powers of $\log K$ when many inputs have the same first odd state.

### 2. Adjust the size

There is $J=J_\epsilon$ such that we can choose $0\le j\le J$ and an integer $H$ with
$$
 4(1+\epsilon/3)K
 < \frac{2^H w}{3^{k+1+j}}
 <4(1+2\epsilon/3)K .
$$
Indeed the fractional parts of $j\log_2 3$ for an initial finite range meet every open arc of the fixed positive length given by the logarithm of the ratio of the endpoints. To see this, irrationality and pigeonholing give a positive multiple with distance to an integer smaller than half that length. Repeated forward multiples of this small rotation in either direction cover the circle to that precision. Then choose the integer shift $H$.

From $w$ take $j$ further odd predecessors as above with exponents in $[L,L+5]$, where $L$ depends only on $\epsilon$ and $J2^{-L}<\epsilon/100$. Let $D$ be their sum and $W$ the resulting state. At each operation the relative loss from pure multiplication is at most $2^{-L}$, so
$$
 (1-\epsilon/100)\frac{2^D w}{3^j}\le W\le\frac{2^D w}{3^j}.
$$
Put $G=H-D$. Since $D$ is bounded in terms of $\epsilon$ and $w\le 2^{14}X/9$, increasing $B_\epsilon$ allows $G$ to exceed any specified constant multiple of $d+3^k$ plus any constant depending only on $\epsilon$.

### 3. Prescribe the word and force the exact stopping residue

Use the bits A $=1$, B $=110$ and append $11$ as above. Write the corresponding shortcut composition formally as
$$
 2^d T_1^d(z)=3^k z+C .
$$
Here $0\le C\le3^d-2^d$, by comparison with all ones. Divisibility by $2^d$ on the right forces precisely these parity bits. Modulo two only the first bit contributes to $C$, so this forces the correct parity of $z$. Perform that step, divide out two and repeat.

Set $M=2\cdot3^{k+2}$. Choose $e$ in the $M$ consecutive integers starting at $d+3$ with
$$
 2^e\equiv 2^G W-3C-4\cdot3^{k+1}\pmod{3^{k+3}} .
$$
The right side is a unit. Two generates the units modulo $3^r$ since $\nu_3(4^{3^i}-1)=i+1$ by induction using cubing, giving order $2\cdot3^{r-1}$. Define
$$
 z=\frac{2^G W-2^e-3C}{3^{k+1}} .
$$
Choose $B_\epsilon$ as in step 2 so that $G>e$ and $(2^e+3C)/2^G<\epsilon/100$. This is possible since $e\le d+2+2\cdot3^{k+2}$ and $C\le3^d$. Thus $z$ is a positive integer congruent to four modulo nine. By the two relative error bounds,
$$
 4(1+\epsilon/3)(1-\epsilon/100)^2 K < z < 4(1+2\epsilon/3)K .
$$
This puts $x=(z+5)/4$ in the desired interval for all sufficiently large $K$.

In fact
$$
 3^k z+C=2^e U,\qquad U=(2^{G-e}W-1)/3
$$
where $U$ is a positive odd integer by the congruence modulo three. Thus the prescribed bits occur. The first three are ones, so $z\equiv7\bmod8$. Together with $z\equiv4\bmod9$ this gives $z\equiv31\bmod72$ and $x\equiv9\bmod18$.

Each row boundary has two subsequent odd bits, including the last boundary by the appended $11$. Hence each boundary value has the form $4t-5$. An A takes this form to the next boundary with $t'=(3t-1)/2$, forcing $t$ odd. A B gives $t'=9t/8$, forcing $8\mid t$. At the last boundary, writing $t$ for its partial-map state, the two appended odd steps give
$$
 9t-10=T_1^d(z)=2^{e-d}U\equiv0\pmod8 .
$$
Thus $t\equiv2\bmod8$ and the partial path stops exactly as required. Ordinary shortcut steps continue to $U$ and then $W$. In all, $k+1$ accelerated odd steps take $z$ to $W$.

### 4. Count the possible inputs of one output

Given $x$ and $j$, recover $z$, take $k+1+j$ accelerated odd steps to recover $w$, then apply step 1. Thus each output has at most $36(J+1)$ inputs. No assumption about unique visits or the absence of cycles is needed.

## A consequence for the last return of one survivor

Suppose a single permanent partial-map path exists. Fix an early return on that path and its corresponding odd target $a$ in the ordinary graph. For each sufficiently large $K$ let $y$ be its last return in $(K,K^{8/5}]$. The [weighted argument](Weights.md) gives $y>K^{1+3/320}$ eventually by deleting $[K,K^{1+3/320}]$.

Apply the result with lower endpoint $\lfloor 9y/10\rfloor$ and $\epsilon=1/20$. For each fixed $P$, $\gg y^{4/5}$ starts $x$ in the original band have $4x-5$ reaching $a$ and hence $4y-5$ by ordinary Collatz. All these $x$ exceed $8y/9+1$ for large $y$ and are strictly below $y$. Every nonempty slope in the rounded list is at least $9/8$. Consequently **none of these starts is even in the rounded list**. They can follow any one prescribed initial word beginning with A and subsequently stop under the partial map.

This separates the counting problems. The genuine list controls a restricted path. The much larger family still matters to the original conjecture, because ordinary failures stay failures when the partial rule stops.

[Exact checks](check_local.py) test the placement and decoder on 4,135 inputs, including a twelve-fold collision. They cover all 486 exponent choices in the three-odd-bit case and verify exact stops and recovery on 105 examples covering all 15 allowed words up to four rows. The finite tests are independent of the predecessor-growth theorem.
