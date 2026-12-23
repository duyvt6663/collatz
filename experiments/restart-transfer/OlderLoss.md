# A longer age comparison and a power cutoff in the test for a single failure

**Written proof for independent review.** Both alternatives in the original problem matter. A component missing 1 could run to infinity or enter a different cycle. Either would keep its least member on both lists below from its first selection onwards. We prove a stronger necessary and sufficient test for excluding all such components. **We do not prove that the required events occur arbitrarily late.**

There are two distinct scales. At every large depth we count beyond any fixed power of its logarithm. Except on a sparse set we reach a power of the depth itself. The last-crossing argument in §5 uses the latter comparison without assuming that the contributions on the sparse set are summable. The power is very small. We include an explicit choice to remove any need to know the onset when defining a finite test.

## 1. Lists and events

Use $T(2x)=x$, $T(2x+1)=3x+2$, $b=\lfloor\log x\rfloor$, $\alpha=\log 3$, $\rho=1/\alpha$, $p=H_2(\rho)$, $\delta=1-p$ and $\lambda=\alpha\delta$, with binary logs. Start at any odd $x>1$. Write $0=t_0<t_1<\cdots$ for its odd departure dates, $v_i=T^{t_i}x$ and $K_b(x)$ for odd departures before date $b$. The start becomes eligible at $r=K_b(x)$. At depth $j\ge r$ its age is $e=j-r$. Use either of [N5947's lists](UniformLoss.md).

* Keep $x$ if all $v_i\ge x$ through $j$.
* Impose that height condition and also exclude an intersection with any $0<y<x$, $y\le2^{\lfloor j/2\rfloor}$, testing both trajectories through $t_j$.

Let $A_j$ be the total of $1/x$ over the list, $D_j$ the part present now that leaves at $j+1$. A start can leave at most once. Rows are finite and can be enumerated by [FirstLoss (6)](FirstLoss.md). For fixed integer $P\ge0$ set
$$
 \begin{aligned}
 \gamma&=2^{-80},\qquad
     h(j)=\max(\lfloor\log j\rfloor,\lfloor j^\gamma\rfloor),\\
 m_b&=\max\left(\left\lfloor\frac{b}{1+\lfloor\log b\rfloor}\right\rfloor,
                         \lfloor 2^{-55}b\rfloor\right),\\
 L&=\min\{m_b,(\lfloor\alpha j\rfloor-b)_+\},\qquad
 B_b=2^{-b}\binom b{\lfloor\rho b\rfloor}.
 \end{aligned}
$$
Among the departures keep only those satisfying both
$$
 \boxed{\displaystyle
      e>h(j),\qquad A_j(1+b)^P 2^{\lfloor L/20\rfloor}< B_b .}          \tag{1}
$$
Write $F_j$ for their total. This uses the **current** total. The power cutoff can be evaluated by eighty successive integer square roots. The other two irrational floors use comparisons of powers of two and three. On either list, using ratio one on empty rows,
$$
 \boxed{\displaystyle
       \text{every positive integer reaches 1}
          \iff \sum_{j\ge1} F_j/A_j=\infty
          \iff F_j>0\text{ for arbitrarily large }j .}                \tag{2}
$$
The older requirement grows faster than every fixed power of $\log j$. The age power alone is one for $1\le j<2^{2^{80}}$, so the improvement in that term is asymptotic. The second inequality uses $1/20$ in place of $1/25$, changing the integer exponent for the first time at $L=20$. Its cap is eventually linear. The proof also works for any fixed $0<\gamma\le2^{-80}$ and with any fixed multiple of $j^\gamma$ rounded down in place of its floor.

## 2. A two-sided height count on actual inputs

Write $W_n$ for the number of binary words with $K_i\ge\rho i$ at all $1\le i\le n$. As in [ParityComparison §6](ParityComparison.md), $W_n\asymp n^{-3/2}2^{pn}$. For some constants $a,c>0$ put
$$
                  s(n)=\log n/\log\log n,\qquad R_n=2^{as(n)} .
$$
At **all** large $n$, uniformly when $1\le n-b\le R_n$, $q$ positive odd with $\log q\le R_n$, and $c_0\bmod q$, we have
$$
 \#\{x\in[2^b,2^{b+1}):x\equiv c_0\bmod q,\ T^i x\ge x\ (0\le i\le n)\}
       =\frac{W_n}{q2^{n-b}}\left(1+O(2^{-c s(n)\log n})\right).      \tag{3}
$$

To see this, use [WideParity (7)](WideParity.md) in case A with the independent law of bias $\rho$ throughout the word. Choose $a$ small so $2R_n$ fits within $L/4$ there. The desired input interval is a translated arc of length $T=2^{b-n}/q$ in $Y_q$. This lifting, including the residue condition, is exact by [ParityComparison §5](ParityComparison.md). A prefix count condition concerns at most one unresolved orientation, so the entire barrier is an allowed degree-zero test. Each $g$ fixes the total $k=K_n$. On the barrier,
$$
             (\rho^k(1-\rho)^{n-k})^{-1}\le 2^{pn}.
$$
Convert the probabilities to counts with this bound on the error. The main term is $TW_n$ and the error $O(T2^{pn}2^{-c' s(n)\log n})$. The factor $T$ in the error is essential when $n-b$ exceeds $(\log n)^2$. The power $n^{3/2}$ in the relative error is absorbed by reducing $c'$.

Here is the rounding check also used below. The first discrepancy between the barrier and the true height test requires, for some $i\le n$,
$$
              1<2^i/3^{K_i}\le(1+1/(3x))^{K_i}.
$$
The left inequality is necessary because the positive affine correction makes the word barrier sufficient. The right follows by the previous heights. This gives $0<i\ln2-K_i\ln3\ll n/x$. For $K_i>0$ this is impossible at the retained sizes by [Matveev's bound in Bugeaud, Theorem A](https://www.birs.ca/workshops/2012/12ss131/files/bugeaud_LFL.pdf#page=2), which gives a lower bound by a fixed negative power of $n$ on this nonzero form. For $K_i=0$ the inequality is impossible directly. Thus (3) uses actual heights. One may alternatively use the power separation in [UniformIntervals §3](UniformIntervals.md).

## 3. Exact ages and grouped losses

Put $U_j=j^{-3/2}2^{-\lambda j}$. Use a large dyadic $J$, $J\le j<2J$, and $Z=\lfloor\sqrt J\rfloor$. For any fixed $0<\omega<1$ we can retain a prefix $P_0$ of the first $k_0=j-\lceil j^\omega\rceil$ gaps in the all-depth version below. In the sparse-exception version take $\omega=2/3$. For each exact age $e$ let $A_{j,e}(P_0,c_0)$ and $D_{j,e}(P_0,c_0)$ denote the grouped present and departing weights with that prefix and $x\equiv c_0\bmod q$.

For comparison use positive gap words $(a_1,\ldots,a_j)$ with totals $t_i=\sum_{l\le i}a_l\le H_i=\lfloor\alpha i\rfloor$. With $r=j-e$, as in [LongerAges §1](LongerAges.md), set
$$
   B_{j,e}(P_0)=\frac{\ln 2}2\sum_{w|_{k_0}=P_0}a_r 2^{-t_j},
   \qquad C_{j,e}(P_0)=\frac{\ln2}{2^{H_{j+1}+1}}\sum_{w|_{k_0}=P_0} a_r.
$$
The sums use those comparison words. Both sums over all prefixes are comparable with $U_j$ by [AgedLoss (5)](AgedLoss.md), with absolute constants uniform in $r$.

There are two versions, in both cases for **each** odd $q$ and age with $\log q,e\le R$.
$$
 \boxed{\displaystyle
 \sum_{P_0,c_0}
 \big(|A_{j,e}(P_0,c_0)-B_{j,e}(P_0)/q|
       +|D_{j,e}(P_0,c_0)-C_{j,e}(P_0)/q|\big)
           \ll U_j 2^{-c s\log J}.}                                 \tag{4}
$$
Here $c>0$ may differ between the versions.

1. At every $j$ take $s=\log J/\log\log J$, $R=2^{as}$ for some $a>0$ depending on $\omega$.
2. Except at $O(J^{5/8})$ depths take $s=\log J$, $R=J^{2^{-78}}$. The exceptional set can be taken to be $\{j:j+1\in\mathcal B_Z\}$ of [SparseCounts](SparseCounts.md) at $\epsilon=1/4$. Cover the translated count interval by $O(J/Z)$ intervals of length $Z$ and apply (1) there.

In particular $A_{j,e}\asymp D_{j,e}\asymp U_j$ up to those cutoffs. At every large depth each total $A_j,D_j$ is at least a constant times $2^{as}U_j$ with the first $s$. At the nonexceptional depths in version 2 the total in ages $e\le h(j)$ is a vanishing fraction of either total, since $2^{-80}<2^{-78}$.

### Proof of (4)

For clarity we give the changes from the logarithmic range in [LongerAges §§2–3](LongerAges.md).

* Expand $a_r$ by taking $t_{r-1}<b\le t_r$. Discard $\alpha r-b>B R$ for a fixed sufficiently large $B$. On both the actual and comparison sides use the count of prefixes through date $b$ with the last gap shortened to end there. For each, the input mass is at most $2^{-b}$, and completing the comparison gaps costs at most a constant times $2^{-b}$ including both sums. Formula (4) of [AgedLoss](AgedLoss.md) bounds the combined cost by
$$
      O\big((1+BR)U_j\, 2^{\lambda R-(\log(\alpha/(\alpha-1))-1)BR}\big).
$$
The coefficient of $BR$ in the negative term is positive. Choose $B$ so this is $O(U_j 2^{-R})$. We have $R/(s\log J)\to\infty$ in both versions. For the partner list the upper on actual inputs uses only height.
* On the retained octaves $b=\alpha j+O(R)$. At any first discrepancy between the actual odd-site heights and their floor conditions through $j+1$, we would have $1<2^{t_i}/3^i\le (1+1/(3x))^i$. This bounds $t_i$ by $O(j)$, and §2 rules out the discrepancy. If the height test passes, $t_i\le\alpha i$. No partner $y\le2^{\lfloor(j+1)/2\rfloor}$ can meet the height path through a passed test, since
$$
          T^l y+1\le (3/2)^l(y+1)
                 \ll 2^{(1/2+\alpha(\alpha-1))j}<x
                         \quad(l\le\alpha(j+1))
$$
for large $j$. If the next height test fails, the entry leaves regardless. This treats both lists, including the last transition.
* Fix $b,t=t_j$. Use a binary word through the one at $t$, of length $n=t+1$ for presence. For departure pad by zeros through position $H_{j+1}$, giving $n=H_{j+1}+1$. This is exactly the failed next floor test. In both cases $K_n=j+1$, $K_b=r$, $n=\alpha j+O(R)$ and $n\le\alpha j+O(1)$. All conditions on these words can be imposed by fixed letters and individual prefix counts, by [LongerAges (2)](LongerAges.md).
* In version 1 take a free terminal segment of even length $m=n^{\omega/2}+O(1)$, using any fixed $\sigma<\omega/2$ in WideParity. Decrease $a$ so $n-b+\log q\le L/4$ there. In version 2 take even $m=Z+O(1)$ above $Z$. Then $n-b+\log q\le L/4$ for large $J$ by [SparseCounts (5)](SparseCounts.md), since $Z^{2^{-76}}\gg J^{2^{-78}}$ with ratio tending to infinity. The exterior letters can be averaged in the independent law of bias $\rho$. In both versions the prefix through $H_{k_0}$ fits in those letters, so $P_0$ is known for every accepted word before resolving the orientations.
* For the actual input in one residue class apply WideParity (7) with $T=2^{b-n}/q$ on **all subintervals** of $[2^b,2^{b+1})$. Use its bound on the average of $\mathcal D(g)$, with the restriction $K_n=j+1$ and (2) of SparseCounts in version 2. At this total, conversion to counts costs $P^{-1}$ with $P=\rho^{j+1}(1-\rho)^{n-j-1}$. Partial summation to weight by $1/x$ costs $O(2^{-b})$ and the main term per comparison word is $\ln2/(q2^n)$. The estimates already summed absolute errors over $g$, so grouping by $P_0$ costs nothing. Summing over the $q$ residue classes cancels the $1/q$ in $T$. The error at each $b,t$ is therefore at most
$$
       O(2^{-n} P^{-1} 2^{-c's\log J})
            \ll 2^{-\lambda j} 2^{-c's\log J}.
$$
Indeed at fixed $j+1$, $2^{-n}P^{-1}$ increases with $n$ since $2(1-\rho)<1$, and at $n=\alpha j+O(1)$ it is comparable with $2^{-\lambda j}$. Summing over $O((1+R)^2)$ choices and restoring the $j^{-3/2}$ factor is absorbed by reducing $c'$. The main terms with the two respective lengths $n$ restore precisely $B_{j,e},C_{j,e}$. This proves (4).

The same argument gives (4) for the separate ceiling list of [W2818](https://research-crafter.com/p/collatz/docs/W2818) with its own weights, $H_i=\lceil\alpha i\rceil$, and its dyadic loss. Use its actual ceiling without a rounding check. On retained octaves $v_i\ge x/2$ and replacing the weight by $1/x$ costs $O(j/x)$ in relative error, exponentially negligible by the harmonic sum there. This last extension concerns the count comparison only.

## 4. The second inequality discards a summable amount at the older ages

Consider departures satisfying $e>h(j)$ on either list. By [FirstLoss (6)](FirstLoss.md) at selection, $b\le\alpha r+1$. Thus $\lfloor\alpha j\rfloor-b\ge\alpha e-2$, $j\ge(b-1)/\alpha$, and $L\ge c_3 b^\gamma$ for all large $b$, for a fixed $c_3>0$. The term $m_b$ in that minimum is eventually $\lfloor 2^{-55} b\rfloor$.

At a fixed $b$ and $1\le l\le m_b$, **every** start ever present with $L\ge l$ meets $T^{b+l}x\ge x$. If $t_j\ge b+l$ this follows from height. Otherwise $K_{b+l}\ge j+1$, so the linear term alone is sufficient by $b+l\le\lfloor\alpha j\rfloor$. This is the single-date implication of [UniformLoss §3](UniformLoss.md). Apply [LinearEnergy (3)](LinearEnergy.md) to count all those starts together.

For a departure omitted by the second inequality in (1),
$$
         \frac1{x A_j}\le\frac{(1+b)^P 2^{\lfloor L/20\rfloor}}{x B_b}
                 \ll (1+b)^{P+1/2}2^{-p b+L/20}
$$
by Stirling. Each departure is unique, even if its start has been present for a very long time. The sum of omitted ratios on the indicated older ages is therefore bounded up to finitely many starts by
$$
      O\left(\sum_b (1+b)^P
        \sum_{l\ge c_3 b^\gamma} 2^{-(\delta-2^{-17}-1/20)l}\right)<\infty. \tag{5}
$$
The sign of the exponent is checked in LinearEnergy §5. In particular the tail in $j$ of the omitted ratios on these ages tends to zero.

## 5. A last crossing that must contain older starts

Suppose every positive start reaches 1. Then $A_j\to0$ for either list, since all starts eventually leave and the upper on the total of all admissions is summable by FirstLoss §3. More precisely, at each $r$ the weight of **all** admissions is $O(U_r)$ from the shortened prefixes and AgedLoss (4) summed over their totals. We also have $A_j\gg U_j$ at every large $j$ by (4) above at age zero.

For arbitrarily large dyadic $J$ choose an integer $B\in[5J/4,3J/2]$ such that **every** $j$ with $|j-B|\le\lceil J^{1/4}\rceil$ is nonexceptional in version 2. Each exceptional depth rules out $O(J^{1/4})$ centers and altogether they rule out $O(J^{7/8})=o(J)$. Let $n$ be the last index with $A_n\ge U_B$. The crossing exists for large $J$, and $n\to\infty$ since $A_{\lfloor B/2\rfloor}\gg U_{\lfloor B/2\rfloor}>U_B$. We claim that
$$
                   \sum_{e>h(n)} A_{n,e}=(1-o(1))A_n .               \tag{6}
$$

* An earlier $n<B-J^{1/4}$ is impossible, since $A_{n+1}\gg U_{n+1}>U_B$.
* Inside the chosen window version 2 of (4) proves (6) by the ratio of the cutoff lengths.
* For $n>B+J^{1/4}$ all starts with $e\le h(n)$ together weigh at most $O(U_{n-h(n)})$ by summing the admission bound from $n-h(n)$ onwards. Here $n-h(n)\ge B+J^{1/4}/2$ for large $J$, uniformly in $n$. For $n\le 2B$ use $h(n)=o(J^{1/4})$, and for $n>2B$ use $h(n)=o(n)$. Thus this weight is $o(U_B)$, proving (6) in the last case.

Each start counted on the left of (6) will leave at some $j\ge n$. It still has $e>h(j)$ then, because its age goes up by one per depth and $h$ increases by at most one. Also $A_j\le A_n$ for every $j\ge n$ by the last-crossing choice. Its departure contributes at least $1/(xA_n)$ to the sum of ratios restricted by age alone. By (5) the second inequality of (1) removes only $o(1)$ from the tail. Consequently
$$
                          \sum_{j\ge n} F_j/A_j\ge 1-o(1)             \tag{7}
$$
along these crossings. This proves divergence. In particular even the **finite** interval from $n$ through the last departure of the older starts present at $n$ supplies this lower. No estimate for the size of that last date is asserted.

Conversely the rows are eventually nonempty by (4), so divergence forces arbitrarily late accepted departures. Any missed component has a least member $x_*>1$ that contributes from eligibility onwards. Then $A_j\ge1/x_*$ eventually. Since $B_b\to0$, (1) would permit only bounded $b$, hence finitely many starts and at most one departure each. This proves (2) for both possible kinds of failure.

## 6. What has yet to be forced?

A start satisfying the age condition in (1) need not pass the comparison with $A_j$. Indeed (4) supplies departures older than $h(j)$ on every sufficiently large **nonexceptional** depth regardless of the outcome of Collatz. A permanent minimum could keep $A_j$ above the required level on all of them. Producing arbitrarily late departures that also pass the second test is the missing step. Counting departures without comparing their own size and the full present weight cannot justify (7).

[The finite replay](check_older_loss.py) checks the integer tests, the exponent margins and last crossings on finite examples. [SignedEnergy](SignedEnergy.md) describes the finite Lean results used in the comparison. The asymptotic estimates and the last-crossing proof here are written for independent review.
