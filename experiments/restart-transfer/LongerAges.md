# Which old starts must supply most of the weight and losses?

**Unconditional written proof for review.** [N5779](AgedLoss.md) measures the contribution of each selection age through a quarter of the binary log of the depth, with a power-saving total error for almost all depths. We prove its comparison for **every fixed multiple** of that log. The errors can beat any fixed inverse power and we can group by every odd modulus up to any fixed power, outside a common sparse set of depths. The tradeoff is the constant in the number of final gaps that are left unspecified.

One consequence is that, at almost all depths, even the **sum** of the losses over this whole age range is a vanishing fraction of total losses. This is a statement about where the losses are. Whether they suffice to eliminate one permanently missed minimum remains open.

## 1. Statement

Use the notation of [AgedLoss §1](AgedLoss.md). In brief, at depth $j$ keep the least positive odd representative $x$ with odd sites $v_i$ and successive odd departure dates $0,t_1,\ldots,t_j$, so $x<2^{t_j+1}$. Write $a_i=t_i-t_{i-1}$, $b=\lfloor\log_2 x\rfloor$, $r=K_b(x)$ for the first selection depth, and $e=j-r$ for the age. The two comparisons are

| List | Weight | Bound $H_i$ on the comparison words |
|---|---|---|
| [FirstLoss](FirstLoss.md) height, $x>1$, $v_i\ge x$ through $j$ | $1/x$ | $\lfloor\alpha i\rfloor$ |
| [W2818](https://research-crafter.com/p/collatz/docs/W2818), $t_i\le\lceil\alpha i\rceil$ through $j$ | $3^j/(2^{t_j}v_j)$ | $\lceil\alpha i\rceil$ |

Here $\alpha=\log_2 3$, $p=H_2(1/\alpha)$, $\lambda=\alpha(1-p)$, $\sigma=\log_2(\alpha/(\alpha-1))$, $U_j=j^{-3/2}2^{-\lambda j}$. Logs are binary except $\ln$. Let $\mathcal W_j$ be the positive gap words with $t_i\le H_i$ for $1\le i\le j$. For a prefix $P$ of length $k$ define
$$
 B_{j,e}(P)=\frac{\ln 2}{2}
     \sum_{\substack{w\in\mathcal W_j\\ w|_k=P}} a_r(w)2^{-t_j(w)},
 \qquad
 C_{j,e}(P)=\frac{\ln 2}{2^{H_{j+1}+1}}
     \sum_{\substack{w\in\mathcal W_j\\ w|_k=P}} a_r(w).
$$
Let $A_{j,e}(P,c)$ be the actual weight present, $D_{j,e}(P,c)$ the part about to be lost, with prefix $P$, age $e$ and $x\equiv c\bmod q$. For W2818 the loss is the weight removed by the dyadic test, with no charge for gradual weight changes. All losses are measured at their current weight.

For fixed $A,M,\epsilon>0$ and large dyadic $J$, take
$$
 J\le j<2J,\qquad k=j-\lceil C\log J\rceil
$$
with a sufficiently large constant $C=C(A,M,\epsilon)$. Outside $O(J^\epsilon)$ exceptional depths, for both rows simultaneously, every integer $0\le e\le A\log J$ and **all** odd $1\le q\le J^A$,
$$
 \boxed{\displaystyle
 \sum_{P,c}\left(\left|A_{j,e}(P,c)-B_{j,e}(P)/q\right|
               +\left|D_{j,e}(P,c)-C_{j,e}(P)/q\right|\right)
                          \ll J^{-M} U_j .}                          \tag{1}
$$
For a smaller initial prefix use the same estimate by grouping. This result does not assert relative control within every small individual group. It does not cover the meeting test of N5778, which constrains other paths as well.

## 2. Reducing to short intervals of binary words

Expand $a_r$ in each comparison sum by using every integer $b$ with $t_{r-1}<b\le t_r$. Discard choices with
$$
                         \alpha r-b>R\log J .
$$
Take $R$ fixed sufficiently large in terms of $A,M$. The cost, including **all** residues, is $O(J^{-M-1} U_j)$ on both sides of (1). Indeed as in [AgedLoss §3](AgedLoss.md) there are at most the ceiling count $c(r,b)$ of shortened prefixes at $b$. The actual payment is at most $2^{-b}$. For each such prefix the comparison sum over unrestricted later choices costs at most a constant times $2^{-b}$, by summing the geometric weights for the completion of the unfinished gap and the following gaps. This dominates the loss sum as $H_{j+1}\ge t_j$. Estimate (4) there gives total
$$
               O\big((1+\log J) U_j J^{\lambda A-(\sigma-1)R}\big).
$$
We retain $b=\alpha j+O_{A,M}(\log J)$ with $b\le\alpha r+1$.

For W2818 all sites are above $x/2$, and replacing the weight by $1/x$ costs a relative $O(j/x)$ from the product of the corrections. With $x\ge2^{\alpha j-O(\log J)}$ the error is negligible even summed over all starts in these octaves by the harmonic sum. For actual heights use the first discrepancy argument of AgedLoss §3 with the new retained range. If the two tests first differ at $i\le j+1$, then
$$
                0<2^{t_i}-3^i\ll J3^i/x.
$$
This is impossible for $i\le j-C'\log J$ with $C'$ sufficiently large. Later it requires $\|i\alpha\|<2^{-J/2}$ for large $J$. As $\|d\alpha\|\gg 3^{-d}$ for positive integers $d$, there are $O(1)$ such $i$ through $2J+1$. Each affects $O(\log J)$ depths $j$. This includes the **next** loss test. We can now use the indicated combinatorial bounds for both rows on the retained octaves, outside those exceptional depths.

## 3. The prescribed binary tests

Fix $j,e,b$ and $t=t_j$, so $b\le t\le H_j$. Use zero-based parity positions. A gap word through $j$ specifies ones at $0,t_1,\ldots,t_j$ with zeros between them. There are two experiments.

* For presence take $n=t+1$ and the word just described.
* For loss take $n=H_{j+1}+1$ and pad the same word by zeros through position $H_{j+1}$. This is exactly $t_{j+1}>H_{j+1}$.

In both cases the count at $n$ is $j+1$. Conversely impose a one at zero and at $t$, $K_t=j$, $K_n=j+1$, $K_b=r$, and
$$
               K_{\min(n,H_i+1)}\ge i+1\quad (1\le i\le j).          \tag{2}
$$
These conditions give precisely the indicated words. In particular $K_b=r$ is equivalent to $t_{r-1}<b\le t_r$, including a cut at the very end of the gap. There is no freedom after the last one. All the tests in (2) and the additional counts and letters are allowed in [ParityComparison (7)](ParityComparison.md).

All possible $n$ are in $[\alpha j-O(\log J),\alpha j+O(1)]$. They use only a bounded number of dyadic blocks of comparable scale $N\asymp J$, and $|j+1-n/\alpha|\ll\log J$. For a chosen exponent $M'$ in that comparison, each exceptional $n$ can affect only $O(\log J)$ depths $j$. Use its exception exponent $\epsilon/2$. The total number of bad depths including §2 is $O(J^\epsilon)$. The input $g$ there reveals the prefix through at least $n-O_{A,M,\epsilon,M'}(\log J)$ bits. After choosing $M'$ take $C$ large enough that $H_k+1$ fits inside this revealed prefix. Thus $P$ is determined on every accepted word by the revealed data alone. Changing $C$ does not change the allowed range of $n$ or $b$.

For each experiment use (7) with $[u,w)=[2^b,2^{b+1})$ and reciprocal weights. Each accepted combinatorial word contributes the main term
$$
                           \frac{\ln2}{q\,2^n}.
$$
This is the required summand on using the respective $n$ and restoring multiplicity $a_r$. For a given $q$ the error summed over prefixes and residues at each $b,t$ is
$$
       O\big(q\,2^{-b} P_{j+1}^{-1} J^{-M'}\big),\qquad
       P_{j+1}=\rho^{j+1}(1-\rho)^{n-j-1},\quad \rho=1/\alpha .
$$
Here $2^{-b}P_{j+1}^{-1}=2^{-\lambda j}J^{O_{A,M}(1)}$. There are $O_{A,M}((\log J)^2)$ choices of $b,t$. First fix $R$ as in §2, then take $M'$ large relative to these powers, $M$ and $A$. This proves (1).

## 4. Consequences for the older selections

Suppress the prefix and residue by summing. Use subscript $j$ alone for **all** ages at that depth. From (1) and [AgedLoss (5)](AgedLoss.md), for each fixed $A$ and outside the indicated set,
$$
                A_{j,e}\asymp D_{j,e}\asymp U_j
                              \quad (0\le e\le A\log J).            \tag{3}
$$
The comparison constants here are absolute. Only the onset and exception bounds depend on $A$. This follows since the main terms in AgedLoss (5) have absolute upper and lower bounds valid uniformly in the gap position.

In particular, fix $A>0$, a desired fraction $\zeta>0$, and $\epsilon>0$. For all but $O_{A,\zeta,\epsilon}(J^\epsilon)$ depths in the block,
$$
 \boxed{\displaystyle
    \sum_{e\le A\log J} A_{j,e}\le\zeta A_j,\qquad
    \sum_{e\le A\log J} D_{j,e}\le\zeta D_j.}                       \tag{4}
$$
Use (3) up to $A'\log J$ for a sufficiently large **fixed** $A'$ in terms of $A,\zeta$ and its absolute constants. The numerator is at most a constant times $(1+A\log J)U_j$ and the denominator at least a constant times $(1+A'\log J)U_j$. Both total weights therefore exceed any fixed multiple of $(\log J)U_j$ outside a set of the stated size, for large enough $J$ depending on the multiple. No rate in a growing $A'$ is used.

For the actual height list this says most of the losses and most of the remaining mass come from selections older than any chosen constant times $\log j$, in the precise sense (4). There is no bound here on the ratio $D_j/A_j$ for this older population. The contribution of the age range in (3), even including the exceptional dates, remains summable over $j$ by the usual admissions bound. One permanently missed minimum would still leave room for (1)–(4).

## 5. An old-only test on the original height rows

Take the actual height list of [N5777](FirstLoss.md). Fix any $a>0$, $0<c<1$ and the explicit upper $Q_r$ of [N5826](LossThreshold.md), which bounds the total of all admissions at selection depths at least $r$. At date $j$ count in $F_j$ only the first losses with
$$
                 j-r>a\log j,\qquad Q_r>c A_j .                    \tag{5}
$$
Then
$$
 \boxed{\displaystyle
         \text{all positive integers reach 1}
          \quad\Longleftrightarrow\quad\sum_{j\ge1} F_j/A_j=\infty .} \tag{6}
$$
The height row is nonempty for every $j\ge1$. One may remove the second restriction or instead use the enlarged cutoff in LossThreshold (5). Neither the denominator nor the admission rule changes.

To prove this, a single missed component would make even the unrestricted series converge. Conversely suppose all starts succeed. Take arbitrarily late dates $j$ with
$$
       \sum_{e>a\log j} A_{j,e}\ge(1-\zeta)A_j,\qquad
                   A_j\gg (\log j)U_j
$$
for $\zeta=(1-c)/4$. They exist by (3)–(4), using $A=2a$ in the age range and an exception exponent below one. At such a $j$,
$$
     A_i\le A_j+Q_{j+1}=A_j(1+O(1/\log j))\qquad (i\ge j).
$$
Every start in that older group eventually leaves. It stays older than $a\log i$ until it leaves at $i\ge j$, because $i-a\log i$ increases for large $i$. Among **all** future departures, those removed by the second test in (5) weigh at most $c(A_j+Q_{j+1})$ in total. Indeed all of them have $Q_r\le c(A_j+Q_{j+1})$, so the entire tail of admissions from the first such $r$ costs at most this much. Each departure is charged once. Thus at arbitrarily late $j$,
$$
        \sum_{i\ge j}\frac{F_i}{A_i}
          \ \ge\ \frac{(1-\zeta)A_j}{A_j+Q_{j+1}}-c
          \ \ge\ (1-c)/2 .
$$
This proves (6) without any comparison at the subsequent exceptional dates. It uses no assumption that the totals are monotone. The previously measured young losses alone can be dropped from the target at **every** date.

For a sharper statement about the losses at typical depths, choose any $\zeta>0$. The count outside the first test in (5) is at most $\zeta D_j$ outside $O(J^\epsilon)$ depths by (4), with $A=2a$. No analogous assertion about $D_j$ is needed for the second test.

The conclusion of (6) is an equivalence, not a proof of divergence. All that (3) itself guarantees about the older starts in (5) is still compatible with a summable sum of losses if just one start stays permanently.

## 6. Retaining exactly one minimum per missed component

There is a version of §5 with the limiting sum in N5778. Test the actual height, and also require
$$
  T^i x\ne T^l y
       \quad(0<y<x,\ y\le 2^{\lfloor j/2\rfloor},\quad 0\le i,l\le t_j).
                                                                         \tag{7}
$$
This changes the finite admission and loss tests. At a new depth include partners newly allowed by the size bound, even if they would have met at earlier dates. The partner list increases and the horizon grows, so a failed test cannot be reversed. For each fixed start, eventually every smaller start is allowed. In the limit the weight is exactly
$$
                   \sum_{\mathcal C\ne\mathcal C(1)}
                              1/\min\mathcal C
$$
over components of the undirected positive graph, by summable domination as in [FirstLoss §1](FirstLoss.md). The height condition alone ensures the same upper on admissions. There is no claim yet about the age asymptotics for the unrestricted **finite** partner list of N5778.

For (7), all of (1) and (3)–(6) hold, now using its own current weights and losses. In §2 on retained octaves $x\ge2^{\alpha j-O(\log J)}$, and the comparison for actual heights already covers the test through $j+1$. If that height test holds then $t_{j+1}\le \alpha(j+1)+1$ for all sufficiently large $J$ by the height product. For every $y\le2^{\lfloor(j+1)/2\rfloor}$ we have
$$
             T^l y+1\le (3/2)^l(y+1)
                   \ll 2^{(1/2+\alpha(\alpha-1))j}<x
                     \quad (0\le l\le t_{j+1}),
$$
since $1/2+\alpha(\alpha-1)<\alpha$. This rules out all partner intersections through the next test. The same argument at $j$ suffices if the height test fails at $j+1$, in which case the entry leaves anyway. Thus the actual presence and loss indicators on the retained range are identical to those for the height test. On the discarded range, bound both by the height weight **present**, just as in §2. In particular (3) gives a positive lower bound on this new row at all good depths. Use relative loss one on any empty row.

## 7. An arbitrarily high logarithmic power with one more observation

On the same original height rows, or (7), choose any **fixed** $a,P>0$. In $F_j^+$ keep the first departures satisfying
$$
        j-r>a\log j,\qquad
        A_{j+1} x^{1-p}(1+\log x)^P<1 .                              \tag{8}
$$
There is **no delay of admission**. Use the next total only in the filter. With ratio one on an empty row,
$$
 \boxed{\displaystyle
        \text{all starts reach 1}
          \quad\Longleftrightarrow\quad \sum_{j\ge1}F_j^+/A_j=\infty .} \tag{9}
$$

**A lower at entry for (7).** Both rows have $A_j\gg U_j$ for **every** large $j$. The height version is in [FirstLoss §3](FirstLoss.md). In that proof the constructed starts at selection depth $j$ have $t_{j-1}=\lfloor\alpha(j-1)\rfloor-1$ and $x\ge 2^{t_{j-1}+1}$. They retain the height through $t_j\le\alpha j$, so the same elementary size argument as in §6 rules out every partner in (7). This proves the lower without using good depths.

**Choice of levels.** Put $\delta=1-p$ and take a large dyadic $B$. In $B\le b<2B$ use the levels $q_b=2^{-\delta b}(1+b)^{-P}$. We may increase the age constant $a$ in the forward implication, since a larger constant retains fewer departures. Choose $R$ large enough that [ParityExtension (1)](ParityExtension.md) with extra length $\lceil R\log B\rceil$, $F=0$, gives a count at most $O(2^{p u}B^{-P-3})$ in octave $u$ for all but $O(B^{1/4})$ choices of $u$ in this block. Then increase $a$ to at least $2R+2$.

Any start of octave $u$ ever present at such an older age has stayed above itself through date $u+\lceil R\log B\rceil$. Indeed $u\le t_r$, $u\le\alpha r+1$ by the bounds at admission, and at any such date $j$, $t_j\ge u+j-r$ with $j-r>a\log j$ and $j\ge (u-1)/\alpha$. This argument refers to presence at the indicated age and does not assume that the start will ever leave.

Choose a large constant $C$ and keep $b$ such that all octaves $b\le u\le b+C\log B$ are good for this endpoint count and stay in the dyadic block. Their total weight of ever being present at an older age is $O(2^{-\delta b} B^{-P-3})$. For later octaves use $O(2^{-\delta u})$ each by the ordinary test through $u$ and its parity bound. For $C>(P+2)/\delta$, the **combined** weight from $x\ge 2^b$ ever present at an older age is $o(q_b)$. The count is over distinct starts.

Also require all depths $j$ with $|j-b/\alpha|\le C\log B$ to satisfy (4) for the actual row with $\zeta=1/4$ and age constant $2a$ there. Only a bounded number of dyadic blocks of comparable scale are involved. Using exception exponent $1/4$, the two restrictions together exclude $O_C(B^{1/4}\log B)$ choices of $b$ and $O_C(\log B)$ at the block edge. We may enlarge $C$ by any fixed amount before choosing $b$.

**Last crossing.** Suppose all starts succeed, and take the last $n$ with $A_n\ge q_b$. Then $n\to\infty$. At least half of $A_n$ comes from entries of age $>a\log n$ for these $b$ and sufficiently large $B$.

* If $|n-b/\alpha|\le C\log B$, this follows by (4).
* If $n<b/\alpha-C\log B$, then $A_{n+1}\gg U_{n+1}>q_b$ for large $B$, by increasing $C$ so $\lambda C>3/2+P$. This contradicts the choice of $n$. Here $n+1=O(B)$ suffices for the polynomial comparison.
* If $n>b/\alpha+C\log B$, all younger entries together weigh at most $O(n^{\lambda a-3/2}2^{-\lambda n})=o(q_b)$ by (1) of [LossThreshold](LossThreshold.md). For example choose $\lambda C>P+\lambda a+3$. The bound decreases for large $n$ and can be evaluated at the left endpoint of this range.

Thus at least $A_n/2-o(q_b)$ belongs to older starts with $x<2^b$. They will all leave at dates $j\ge n$, and they remain older than $a\log j$. Since $A_{j+1}<q_b$ they all pass (8), including any leaving at $j=n$. Every denominator from $n$ on is at most $A_n$, so arbitrarily late tails of the series in (9) are at least $1/2-o(1)$. Conversely a single missed component makes even the full series converge. This proves (9).

The age requirement and the size requirement in (8) both concern the **same** start that leaves. An abundance of young losses, even one at every depth, cannot prove (9)'s divergence by itself.

## 8. Checks and scope

[Lean](Relaunch/LateEntries.lean) verifies the monotonicity of the path test in (7), the equivalence over unbounded clocks with clearing all smaller partners, the all-start reduction and the finite condition $3^t(2^{\lfloor j/2\rfloor}+1)\le 2^t x$ under which height alone suffices. The limiting sums, probability estimates and choice of levels are written proofs.

[The replay](check_longer_ages.py) checks 18,004 binary masks against the gap description through depth 10, including the position of the selection and the padding for loss. It compares the two base rows with direct trajectories on 9,002 entries and 1,888 departures. The version (7) has 1,740 entries across the tested depths, with seven additional losses while the height test still passes. There are 1,277 instances in which the size condition alone excludes all the allowed partners. These are checks of finite identities. They give no numerical onset for the estimates in (1).
