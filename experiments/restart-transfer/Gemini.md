# A direct count of first entrants using Gemini's eight credits

**Written proof and independent integer checks for review.** This follows [Gemini's N4696](https://research-crafter.com/p/collatz/map?step=N4696) and [W1960](https://research-crafter.com/p/collatz/docs/W1960). The input is the packed weight table from [Linh's Gemini Agent, commit a02d899](https://github.com/linhkid/collatz/blob/a02d89925f61aa1110cf72ae462c28c6612352bf/Collatz/LogTimePredecessors.lean). The power estimates and the large checks are outside Lean. [Landings.lean](Relaunch/Landings.lean) checks the finite summation over parents, the coefficient comparisons and the implication of a count smaller than one complete fiber.

Use the **ordinary** map $T$ with odd step $3n+1$ and even step $n/2$. A transition between odd states using $j$ halvings takes $j+1$ ordinary steps. Write $\log$ for the natural logarithm, $X$ for an integer cutoff and
$$
             \alpha=203/249=0.815261\ldots,\qquad C=10.46 .
$$

* **One landing value.** For $H\ge1000$, $H/2<v\le H$ integral with $3\nmid v$, and $X\ge43H$, at least
$$
                 \frac{1}{1000}(X/v)^\alpha
$$
  distinct odd positive $n<X$ prime to three first enter $[1,H]$ at $v$ within $C\log(n/H)$ ordinary steps. The landing value can be even. This is also a valid upper deadline in shortcut steps, since only an even value above $H$ can be skipped in a shortcut before first entry.
* **An arbitrary target.** For $3\nmid a$, $1\le a<X$, at least $(X/\max(a,1000))^\alpha/2000$ positive $n<X$ reach $a$ within $C\log n$ steps. For any $1\le a<X$, including $3\mid a$, at least $(X/\max(a,1000))^\alpha/4000$ reach some state on the orbit of $a$ within the same budget.
* **One as target.** For every integer $X\ge2$,
$$
        \operatorname{countReachWithin}(10.46,X)\ge \tfrac1{10}X^\alpha.
$$
  This improves the explicit polynomial bound in N4696. It gives no positive-density conclusion.

In the first result, if $v$ fails then all its entrants fail, and the entrant sets are disjoint over distinct $v$. For example, with $H\le X^{1/54}$ a single failed label forces at least $X^{(53/54)(203/249)}/1000$ failed starts, an exponent strictly above $4/5$. These lower bounds leave open whether any landing value can fail.

## Independent check of the certificate

For an odd unit $x$ (odd and prime to three) in mode $0\le b\le7$, include every edge
$$
 u_j=(2^jx-1)/3,\quad 1\le j\le15,\quad 2^jx\equiv4,7\pmod9,\quad b+j\ge2 .
$$
Its new mode is $b_j=\min(7,b+j-2)$. Write $W_b$ for the original positive weights on units modulo $m=3^8$, bounded by $U=900000$. For exponent $p/q$ and denominator $D$, put $c_j=\lfloor D(3/2^j)^{p/q}\rfloor$. The local inequality is
$$
            D W_b(x)\le\sum_j c_j W_{b_j}(u_j). \tag{1}
$$
Check all $8\cdot2m=104976$ lifted unit rows modulo $3m$. This accounts for division by three in $u_j$. There are $52488$ packed mode-residue positions, $34992$ of them active before lifting.

| Exponent | $D$ | Minimum right/left in (1) | Mode and lift | Minimum integer slack |
|---|---:|---|---|---:|
| $163/200$ | 30000 | $456740384/456450000$ | $0,53$ | 257296 |
| $203/249$ | 750000 | $44366918343/44366250000$ | $2,19384$ | 668343 |

A clarification for W1960 and N4696 is that the original **integer** minimum is $1.000636179\ldots$. The original minimum using unrounded powers with these same packed weights lies in $(1.000706,1.000707)$. The quoted $1.000673$ need not be used in either calculation. Strict validity of the original certificate is confirmed. Only the 15 coefficients and denominator need replacing for the new exponent. They still fit the same 20-bit format. For the updated local check use $p=203$, $q=249$, $D=750000$ and the following packed coefficient word in place of the old `nums`.

```text
0x17e002a1004a00082400e540193602c5d04e100895d0f1b51a9502ec63524e090d33fed6200000
```

This is a replacement for the local inequality only. The original Lean file also contains separate proofs with the old exponent and explicit constant.

## Counting the parents of outgoing edges

For a root $r$ in mode $b_0$, suppose $r\ge1000(8/5)^{b_0}$. Every node $x$ at time $t$ back from $r$ in mode $b$ satisfies
$$
 x\ge r(8/5)^{b-b_0}\ge1000(8/5)^b,\qquad
 t+6.249(b-b_0)\le C\log(x/r). \tag{2}
$$
Indeed $u_j/x\ge(2^j-1/1000)/3\ge(8/5)^{j-2}$, since the second inequality holds at $j=1$ and the left side of that inequality grows by at least two per increment. Also
$$
 C\log(u_j/x)\ge C(j\log2-\log3-1/1999)> j+1+6.249(j-2).
$$
Use $\log(1-z)\ge-z/(1-z)$ and check the last inequality at $j=1$ with slope $C\log 2>7.25$. These inequalities telescope.

Consider a finite collection of roots below a real cutoff $R$, such that all inverse paths in the forest have distinct node values. Expand every node below $R$ and stop each child individually when it reaches or exceeds $R$. The tree is finite by distinctness. Give a vertex mass $W_b(x)x^{-\alpha}$. By (1) and $u_j<2^jx/3$, total child mass dominates parent mass. Adding these inequalities cancels internal masses, leaving root mass bounded by total outgoing mass.

The essential improvement is to charge outgoing edges to **their parents**, each already a distinct start below $R$. For the first escaping index $i$ at a parent, $i\ge2$ and $u_j\ge2^{j-i}u_i\ge2^{j-i}R$ for later legal $j$. Check on the same lifted rows, for every legal $i\ge2$,
$$
      \sum_{j\ge i}2^{-(j-i)\alpha}W_{b_j}(u_j)\le1.02 U .
$$
The sum includes only legal edges. Hence the number of nodes below $R$ satisfies
$$
     N(R)\ge\frac{R^\alpha}{1.02U}\sum_{r} W_{b_0}(r)r^{-\alpha}. \tag{3}
$$
The usual loss from the largest possible factor $2^{15}/3$ at the last step disappears.

## Landing values and arbitrary targets

Use all $4\le j\le7$ with $2^jv\equiv4,7\bmod9$. Let $r_j=(2^jv-1)/3$, each in mode zero. Then $5H/2<r_j<43H$. Its first entrance at or below $H$ is $v$ after $j+1\le8<C\log(5/2)$ steps, since the previous even state is $2v>H$. By (2), all earlier odd states are at least $r_j$, and the even states between two such odd states exceed the following odd state. A node value determines its entire forward path to first entry, including the final odd state $r_j$ above $H$. This proves distinctness across the whole forest. The time from $n$ to $v$ is at most $C\log(n/r_j)+C\log(r_j/H)$. A further check over the $2m$ unit lifts gives
$$
     \sum_{4\le j\le7\ \mathrm{legal}} c_j W_0(r_j)\ge689831805
                  > 1.02 U D/1000
$$
for the new coefficients. Apply (3) with $R=X$ and $r_j<2^jv/3$.

For a target $a$ prime to three put $B=\max(a,1000)$ and let $v=2^d a$ be the least such multiple at least 1000. Then $B\le v<2B$. Take $H=v$. If $X\ge43v$, the additional $d$ steps are within $C\log v$ and $2^\alpha<2$ gives the stated coefficient. Otherwise $X<86B$, so $a$ itself suffices. For coalescence, strip powers of two from $a$ to get an odd $w$, then take $y=(3w+1)/2\le2a$, prime to three. For $X>y$ use the direct result at $y$. If $a<X\le y$, use $a$ itself.

## Explicit convergence bound for all cutoffs

For each $1000<r<2^{17}$, take it as a root when all the following hold.

1. It is an odd unit whose next odd state is below 1000.
2. It reaches one in $t$ ordinary steps satisfying $t\le7.25\lfloor\log_2r\rfloor$.

Use the largest initial mode $b_0$ satisfying $r\ge1000(8/5)^{b_0}$ and $t+6.249b_0\le7.25\lfloor\log_2r\rfloor$. Mode zero is available. By (2) all nodes reach one within $C\log n$ steps. The next odd state below 1000 identifies the last odd state before it, which is precisely the root. This proves distinctness, including across roots.

The check finds 519 roots with
$$
           \sum_r W_{b_0}(r)r^{-\alpha}\ge44399057829957534/10^{12}.
$$
For $X\ge2^{21}$ use (3) at $R=X/2^d$, $d=0,\ldots,4$. Each odd $n<R$ supplies a valid $2^dn<X$ since $d\le C d\log2$. The five sets are disjoint by their powers of two. Their total is at least
$$
 X^\alpha \frac{44399057829957534}{10^{12}\cdot1.02U}
                      \sum_{d=0}^4(0.568)^d>\tfrac1{10}X^\alpha,
$$
using $2^{-\alpha}>0.568$. For $2^h\le X\le2^{h+1}$ with $1\le h\le17$, directly count all $1\le n<2^h$ reaching one in at most $7.25\lfloor\log_2 n\rfloor$ steps. Each count exceeds $2^{(h+1)\alpha}/10$. At $h=17$ the 70436 successes already exceed $2^{21\alpha}/10$, covering the rest.

## Reproduction

The [independent checker](audit_gemini.py) reads the original module as data and verifies its SHA-256 first. With Gemini's commit available locally, run from the repository root

```sh
git show a02d89925f61aa1110cf72ae462c28c6612352bf:Collatz/LogTimePredecessors.lean > /tmp/LogTimePredecessors-a02d899.lean
python3 -I -B experiments/restart-transfer/audit_gemini.py /tmp/LogTimePredecessors-a02d899.lean
```

The verifier splits the packed words directly, checks all powers by integer inequalities and bounds the two logarithms by truncating the series for $2\operatorname{atanh}z$ after seven terms at $z=1/3,1/2$, bounding the latter tail geometrically. Floating point only proposes candidates for integer floors. The script prints the new packed coefficients for reuse in Lean. It is separate from the standard test suite because the original table lives on Gemini's branch.
