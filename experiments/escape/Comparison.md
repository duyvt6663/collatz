# Ordinary and weighted tests for escape

A path is **bounded** if it stays in some finite interval. We call an unbounded path escaping. We use the shortcut $T$ on positive integers, halving even inputs and taking odd inputs to $(3x+1)/2$. These tests allow a bounded orbit to enter any cycle.

## 1. A certificate for a prescribed range

At date $n$, keep $x$ if the states $T^i x$ for $0\le i\le n$ are distinct and none is visited through date $n$ by any positive start $y<x$. Write $R_n(B)$ for the survivors in $[1,B]$.

[Trace](../../Collatz/Escape/Trace.lean) proves

$$
 \boxed{\displaystyle
 (\exists n,\ R_n(B)=\varnothing)
 \quad\Longleftrightarrow\quad
 \text{every positive start through } B \text{ has a bounded orbit}.}
$$

The lists decrease to the least ordinary integers of the escaping components meeting the interval. Here two paths are in the same component if they eventually meet, possibly at different dates. A bounded path must repeat. Every escaping component has a least positive integer. All its other members eventually meet that integer's path. There are only finitely many starts through $B$, so these failures have all occurred by some finite date.

This gives a way to eliminate some starts earlier than the first descent test. For example,

$$
 T^9(381727)=543515=T^1(362343).
$$

[Example](../../Collatz/Escape/Example.lean) verifies the meeting, the absence of any repeat or descent before date 173 on the first path, and its descent at 173. It also verifies $R_{81}(4105)=\varnothing$ by a separate finite descent calculation. All these examples use kernel reduction. See [the scan](Trace-check.md) for separate measurements through $2^{23}$. A meeting rules out being a component minimum. One still needs to resolve the smaller start to conclude boundedness.

## 2. What the weighted comparison selects

Let $K_n(x)$ count odd inputs in $n$ steps and write

$$
 P_n(x)=3^{K_n(x)}/2^n,\qquad H_n(x)=T^nx/P_n(x),\qquad w_n(x)=1/H_n(x).
$$

At $z=T^n x$ consider every positive start reaching $z$ at a date $0\le m\le2n$. There are finitely many such pairs since $y\le2^m z$ for a path from $y$. Compare the following two tests.

| Test at $(x,n)$ | Required choice among those pairs |
| --- | --- |
| `competes` in [Rivals](../../Collatz/Escape/Rivals.lean) | Largest multiplier, then least start among ties |
| `firstOrigin` in [Origin](../../Collatz/Escape/Origin.lean) | Least start, then earliest arrival from it |

Equal multipliers at different dates are impossible by prime factorization. Thus `competes` is the comparison in [N2795](https://research-crafter.com/p/collatz/map?step=N2795), with a rule selecting one representative of a tie. At the fixed endpoint it maximizes $w_m(y)=P_m(y)/z$.

The second test is intermediate between two versions of §1. Survival through $2n$ implies `firstOrigin` at $n$, which implies survival through $n$. Indeed if a smaller start meets the candidate at date $i\le n$, with the smaller path's date $j\le n$, that path reaches $z$ at date $j+n-i\le2n$. A repeat on the candidate path would give an earlier arrival at $z$.

The selection comparison and the height cutoff are separate. In particular, a height cutoff $H_n(x)\le B$ cannot simply be replaced by $x\le B$.

## 3. A finite separation condition

For fixed $n$ and $B>0$, compare all numbers $P=3^a/2^n$ and $P'=3^b/2^m$ with $0\le m\le2n$, $0\le a\le n$ and $0\le b\le m$. Define `separated B n` to mean that every unequal pair satisfies

$$
 \frac{\max(P,P')}{\min(P,P')}>1+\frac{2n}{3B}.
$$

[Separation](../../Collatz/Escape/Separation.lean) proves that this condition implies

$$
 \boxed{\displaystyle x\ge B\quad\Longrightarrow\quad
 \mathrm{competes}(x,n)\ \Longleftrightarrow\ \mathrm{firstOrigin}(x,n).}
$$

Here is why it works. Suppose $u$ is the least origin at $z$ and $j$ its first arrival. Before arrival the path has distinct states at least $u$. A smaller state would itself be a smaller origin, and deleting a loop would improve the time. Sort these $j$ states and bound the factor at rank $i$ starting from zero. [FreshScore](../../Collatz/Escape/FreshScore.lean) gives

$$
 H_j(u)\le u\prod_{i=0}^{j-1}\left(1+\frac1{3u+i}\right)=u+j/3.
$$

For the weighted winner $w$ of duration $l$ one has
$u\le w\le H_l(w)\le H_j(u)\le u+2n/3$. If one test chooses $(x,n)$ then the ratio of the two heights is at most $1+2n/(3x)$. When $x=u$ use $H_l(w)\ge u$, and when $x=w$ use $H_j(u)\le w+2n/3$. Separation forces equality. The two tie rules then give the same start and duration.

Only two inequalities per duration difference are needed. For $1\le d\le n$, let $k$ satisfy $3^k<2^d<3^{k+1}$. Check that both $2^d/3^k$ and $3^{k+1}/2^d$ exceed $1+2n/(3B)$, together with $2n<3B$. Every more distant power has a larger ratio. [Calibration](../../Collatz/Escape/Calibration.lean) verifies this reduction. The proposed exponents $k$ need no trusted logarithm calculation because the inequalities themselves certify the bracket.

**Lean checks the entire range $n\le71$, $x\ge4106$.** At date 71 the arithmetic condition holds exactly for $B\ge4106$, with $2^{65}$ and $3^{41}$ forcing the threshold. This is optimality of the separation condition only. Section 4 checks actual comparisons below the threshold too.

## 4. Covering the small starts by exact arithmetic

**Separate computational result for review.** The comparison agrees for every positive $x$ through date 50,000 and, independently, for every date when $x\le 2^{31}$. These ranges concern the two choices in §2. They do not give an upper bound on the first failure date for arbitrary starts.

Use [check_origins.py](check_origins.py) and [check_range.py](check_range.py) with assertions enabled. The default replay covers all starts through date 1,024. The extended check adds the final line of this table.

| Dates | Finite small-start check | Separation check for all larger starts |
| --- | --- | --- |
| $0$ to $192$ | Direct comparison through $2^{16}$ | $B=2^{16}$, $n=192$ |
| $193$ to $1024$ | Every start through $2^{20}$ drops or repeats by 192 | $B=2^{20}$, $n=1024$ |
| $1025$ to $50000$ | Every start through $2^{31}$ drops or repeats by 1024 | $B=2^{31}$, $n=50000$ |

A check of the two neighboring powers at the last date covers every shorter date with the same $B$. At date zero the two choices always agree. For dates after a drop or repeat neither test can select the start. For the first-arrival rule this follows by deletion. For the weighted rule any descent or return to the start implies a prefix with multiplier at most one. A repeated segment has multiplier below one by the correction identity. Deleting either gives a larger multiplier to the same target at an earlier date. Thus the final finite check also resolves every later date for starts through $2^{31}$.

**Direct comparison.** The script keeps pairs $(x,n)$ grouped by destination. It ranks by $(x,n)$ in increasing order for the ordinary list. It ranks by multiplier in decreasing order and start in increasing order for the weighted list, clearing the common power of two. At each date $n$ both searches cover all durations through $2n$. A smaller start or higher multiplier with a prefix returning to or below the start can be replaced by deleting that prefix, so both searches may stop paths on reaching or dropping below the start.

For a reported start through $B$ the weighted winner has $H_n(x)\le x+n/3$ since all its prefixes have multiplier greater than one and each odd step adds $1/(3P_i(x))$ to the height. This bound also holds for an ordinary winner by §3. A restricted weighted winner still has the bound. It cannot have a repeated state, since the shorter path obtained by deleting the loop would still be in the search, and the other states exceed the start. Apply the fresh path estimate of §3. Any omitted rival that would improve this winner must start at most at its corrected height. Thus including starts through $B+\lceil n_{\max}/3\rceil$ suffices. The script separately compares the pruned and unpruned procedures on a small box.

**Descent cover.** The extended computation does not store a table of billions of starts. At depth $k$ a residue class has members $r+2^k t$ with $1\le r\le 2^k$, $t\ge0$. Their current states are $y+pt$ where $y=T^k r$ and $p=3^{K_k(r)}$. If $y<r$ then $p<2^k$ since $y\ge pr/2^k$. Thus the whole class drops and one leaf covers every member through the bound. Otherwise split into the even and odd choices of $t$. The two representative states are $y$ and $y+p$ before the next step. When just one representative remains, iterate directly. The start 1 repeats at date 2. The script counts how many integers the disjoint leaves cover and fails if a start is unresolved at the requested cap. The extended run covered $2^{31}$ integers with 32,474,071 descent leaves plus start 1. Its latest certified drop was at date 433, on start 1,827,397,567.

~~~sh
python3 -IB check_origins.py
python3 -IB check_range.py --extended
~~~

## 5. What the finite lists converge to

[Witness](../../Collatz/Escape/Witness.lean) formalizes the strongest-start reduction in [W99](https://research-crafter.com/p/collatz/docs/W99). If one positive orbit escapes, a positive maximum of $b(x)=\lim_n w_n(x)$ is attained since $b(x)\le1/x$. A maximizing start wins against every path arriving at any different time. In particular all its positive prefix multipliers exceed one. Existence of even one start with this last property is equivalent to existence of an unbounded orbit.

[Best](../../Collatz/Escape/Best.lean) proves that each escaping component has a unique permanent weighted winner with the specified tie rule. It attains the largest limiting score there. [Height](../../Collatz/Escape/Height.lean) verifies a finite integer implementation and stabilization at each fixed corrected-height cutoff, with equality at the cutoff included. The selected start minimizes limiting corrected height. This alone does not identify it with the least ordinary start.

Let $B(n)$ be any positive integer schedule tending to infinity with $B(n)\le 2^n$, allowing fluctuations. [Diagonal](../../Collatz/Escape/Diagonal.lean) proves that the retained mass with $H_n\le B(n)$ converges to $\sum_C 1/m_C$, where $m_C$ is the least limiting corrected height in the escaping component $C$. This covers the binary and linear cutoffs. At the binary cutoff all selected destinations lie through $3^n$. The summable envelope from [N3085](https://research-crafter.com/p/collatz/map?step=N3085) gives the same domination for every schedule.

If $a_C$ is the least ordinary start, [MassBridge](../../Collatz/Escape/MassBridge.lean) proves

$$
 \boxed{\displaystyle 4\sum_C\frac1{m_C}\le4\sum_C\frac1{a_C+1}\le Q_\infty .}
$$

The factor four comes from including all time offsets in $Q_\infty$. The sum at left vanishes exactly when there are no escaping orbits. None of the inequalities forces this vanishing.

The [critical moment and sharp errors](Diagonal-tail.md) and the [simultaneous lower count](Diagonal-input.md) are written arguments. In particular they explain why allowing the smaller rivals much more time cannot on its own empty the list at the binary cutoff.

## 6. The possible disagreement range

**Written argument for independent review.** Fix $\varepsilon>0$. For all sufficiently large $n$, the two selection rules agree at every $x\ge2^{\varepsilon n}$. Only $2^{o(n)}$ starts can disagree at date $n$.

We give a short proof using the same form of Schlickewei's Subspace Theorem used in [N2710](https://research-crafter.com/p/collatz/map?step=N2710). See [Bilu, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5). This part supplies no effective onset and is unnecessary for Sections 1–5.

For $0\le d\le n$ and $0\le k\le2n$ put $U=2^d$ and $V=3^k$. Suppose $U\ne V$ and

$$
 \frac{|U-V|}{\min(U,V)}\le\frac{2n}{3\lceil2^{\varepsilon n}\rceil}.
$$

Use the two independent forms $U,U-V$ at infinity and the two coordinate forms at both primes 2 and 3. The product of their absolute values is $|U-V|/V$, at most the displayed bound. Since $\max(U,V)\le 9^n$, this product is smaller than $\max(U,V)^{-\eta}$ for all sufficiently large $n$ and some fixed $\eta>0$. The theorem confines these integer pairs to finitely many rational lines. Each line fixes a ratio $U/V$, and any ratio other than one has a fixed positive relative gap. This contradicts the displayed bound along any infinite sequence of increasing $n$.

Now cancel powers when comparing two slopes in §3. An unequal ratio within $1+2n/(3\lceil2^{\varepsilon n}\rceil)$ of one, measured as larger over smaller, would force just such a pair. Cases where the powers reinforce one another have ratio at least two and cannot intervene. Thus separation holds for $B=\lceil2^{\varepsilon n}\rceil$ and large $n$.

This leaves every fixed start outside the guarantee as $n$ grows. It is exactly the range one needs to understand for the escape problem.
