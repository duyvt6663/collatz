# Only older starts matter at every large depth

**Written proof for independent review.** The upper and lower estimates from [N5858](LongerAges.md) now hold at **every** sufficiently large depth, after reducing the amount of initial history retained. We combine this with a one-sided count at greater ages. The resulting loss test uses the **current** total of the original rows. In particular it does not require a new admission schedule or the next row's total.

## 1. Which lists are covered?

Use the shortcut map, odd sites $v_i$, their dates $t_i$, $t_0=0$, and $b=\lfloor\log x\rfloor$ for an odd start $x>1$. Here and below logs are binary. At depth $j\ge1$ only starts with $x<2^{t_j+1}$ are eligible. Equivalently the first eligible index $r=K_b(x)$ is at most $j$. The age is $e=j-r$. Use either list below.

* **Height.** All $v_i\ge x$ through $j$, equivalently every height through $t_j$ is at least $x$.
* **Growing list of partners.** Also require $T^u x\ne T^v y$ for all $0<y<x$ with $y\le 2^{\lfloor j/2\rfloor}$ and $0\le u,v\le t_j$.

As in [FirstLoss](FirstLoss.md) and [LongerAges §6](LongerAges.md), keep weight $1/x$ for each present start. Let $A_j$ be the total present and $D_j$ the part leaving at $j+1$. Let $A_{j,e},D_{j,e}$ refer to an exact age. Each start can leave only once. The first list has limiting weight the sum of reciprocals of starts never below themselves. The second has limiting weight exactly one reciprocal, that of the least member, per component missing 1. This includes components leading to a cycle. The finite partner bound is important below. We do not conclude the age comparison for the list testing **every** smaller start immediately.

## 2. The comparison has no exceptional depths

Put $\alpha=\log 3$, $\rho=1/\alpha$, $p=H_2(\rho)$, $\delta=1-p$ and $U_j=j^{-3/2}2^{-\alpha\delta j}$. For every fixed $A>0$, uniformly at all sufficiently large $j$,
$$
          A_{j,e}\asymp D_{j,e}\asymp U_j\qquad(0\le e\le A\log j),    \tag{1}
$$
with absolute comparison constants. Consequently
$$
 \boxed{\displaystyle
 \frac{\sum_{e\le A\log j} A_{j,e}}{A_j}\longrightarrow0,\qquad
 \frac{\sum_{e\le A\log j} D_{j,e}}{D_j}\longrightarrow0 .}           \tag{2}
$$
Both $A_j/((\log j)U_j)$ and $D_j/((\log j)U_j)$ tend to infinity. These results also hold in the ceiling list of [W2818](https://research-crafter.com/p/collatz/docs/W2818) with its own weights and dyadic departures.

Here is the stronger grouped assertion. Fix any $0<\theta<1$. In [LongerAges (1)](LongerAges.md) keep the initial $\lfloor\theta j\rfloor$ gaps, every residue class for each odd modulus up to $j^A$ and the exact age through $A\log j$. The same comparison weights there, at this prefix length, have summed absolute error $O_{A,M,\theta}(j^{-M}U_j)$ for any fixed $M>0$ at every large $j$.

Indeed discard $\alpha r-b>R\log j$ as in LongerAges §2, increasing the constant $R$ depending on $A,M$. No exception in $j$ is taken for this estimate. The retained binary experiments have length $n=\alpha j+O(\log j)$, final count $j+1$ and $b=\alpha j+O(\log j)$. The rounding discrepancy in that section would give $0<|2^{t_i}-3^i|\ll j3^i/x$ with $i=j+O(\log j)$ and $x\ge 2^{\alpha j-O(\log j)}$. This is excluded for all large $j$ by the integer power separation in [UniformIntervals §3](UniformIntervals.md), including at the next test. The partner exclusion on the retained range is the size inequality of LongerAges §6.

Use [UniformIntervals (3)](UniformIntervals.md) on a final even segment of length $(1-\theta)n/2+O(1)$. The revealed part includes all the dates of the retained prefix on each accepted word. The remaining gap constraints and the selection and loss tests in LongerAges §3 are individual count and letter restrictions. Each uses only a single remaining orientation once the pair counts are revealed. The proof there now gives the asserted error without exceptions, taking its internal inverse power sufficiently large. The absolute constants in (1) follow from the composition bounds of [AgedLoss §2](AgedLoss.md), which apply at every gap position. Use (1) with any larger fixed $A'$ for the denominators and then send $A'$ to infinity to prove (2).

## 3. A bound on all starts ever reaching a specified height test

For $0<\varepsilon<\delta$ use $c_\varepsilon$ of [LinearRecords (3)](LinearRecords.md), decreasing it to at most $1/4$. For any nonnegative integer cap $m_b\le c_\varepsilon b$ for all sufficiently large $b$, put
$$
      L_{b,j}=\min\{m_b,\ (\lfloor\alpha j\rfloor-b)_+\}.
$$
This measures how many dates beyond the input bits are covered by the odd count or the retained height. For either actual list, and every $1\le l\le m_b$, we have
$$
 \#\{x\in I_b:\text{present at some }j\text{ with }L_{b,j}\ge l\}
              \ll_\varepsilon b^{-1/2}2^{p b-(\delta-\varepsilon)l}.  \tag{3}
$$
Count each start only once. The index $j$ need not be the same for different starts.

Indeed take the **one** date $n=b+l\le\lfloor\alpha j\rfloor$. If $t_j\ge n$ then $T^n x\ge x$. Otherwise the odd departure at $t_j$ is already included, so $K_n(x)\ge j+1$ and the positive affine term again gives $T^n x\ge x$. Apply LinearRecords (3) at $F=0$. In particular this count is valid even on the set of all future departures that ever meet the indicated condition. It also applies as an upper to any stricter list that keeps the height test.

## 4. A test with only integer cutoffs

Here is one version with no unknown constants to choose. Write
$$
 \begin{aligned}
 m_b&=\left\lfloor b/(1+\lfloor\log b\rfloor)\right\rfloor,\qquad
 L=L_{b,j},\\
 B_b&=2^{-b}\binom{b}{\lfloor\rho b\rfloor}.
 \end{aligned}
$$
The exponents $\lfloor\rho b\rfloor$ and $\lfloor\alpha j\rfloor$ are computable by integer comparisons with $2^b$ and $3^j$. Fix **any** nonnegative integer $P$. Among the first departures contributing to $D_j$ retain only those for which
$$
 \boxed{\displaystyle
         e>\lfloor\log j\rfloor,\qquad
         A_j(1+b)^P 2^{\lfloor L/25\rfloor}< B_b .}                \tag{4}
$$
Call their total $F_j$. The decisions use $A_j$ at the departure row and the data of the departing start. Use ratio one on any empty row. We have
$$
 \boxed{\displaystyle
    \text{every positive integer reaches 1}
       \iff \sum_{j\ge1} F_j/A_j=\infty
       \iff F_j>0\text{ for infinitely many }j.}                     \tag{5}
$$
If the full sum diverges, then in fact
$$
            \sum_{j\le J} F_j/A_j\ \sim\ \sum_{j\le J} D_j/A_j .      \tag{6}
$$

**Proof.** Stirling gives $B_b\asymp b^{-1/2}2^{-\delta b}$. Fix $\varepsilon=1/200$, so $\delta-\varepsilon-1/25>0$. Our cap is eventually at most $c_\varepsilon b$. By [FirstLoss (6)](FirstLoss.md), $b\le t_r\le\alpha r+1$ at selection. Hence
$$
              \lfloor\alpha j\rfloor-b\ge\alpha e-2,\qquad
              j\ge(b-1)/\alpha .
$$
Choose any fixed $R$ large enough that $R(\delta-\varepsilon-1/25)>P+3$. Since $m_b/\log b\to\infty$, any departure of age $e>A\log j$ for a sufficiently large fixed $A$ has $L\ge R\log b$ for large $b$.

For a departure omitted by the second restriction of (4), its contribution to the unrestricted series is at most
$$
       \frac{1}{x A_j}\le\frac{(1+b)^P 2^{\lfloor L/25\rfloor}}{x B_b}
              \ll (1+b)^{P+1/2}2^{-p b+L/25}.
$$
Use (3) at each exact $L=l$ as an upper by counting all starts reaching at least $l$. No factor for possible $j$ is needed because each departure is unique. The **sum** of all omitted ratios of age $>A\log j$ is bounded, up to finitely many starts, by
$$
           O\left(\sum_b (1+b)^P
               \sum_{l\ge R\log b}2^{-(\delta-\varepsilon-1/25)l}\right)<\infty .
$$
For the other ages (2) says the omitted part at each large date is at most $o(1)$ of $D_j/A_j$. This proves (6) by summing from any sufficiently large starting index. The equivalence with divergence follows from [FirstLoss (2)](FirstLoss.md), also valid with the increasing partner list by [LongerAges §6](LongerAges.md). Both totals are positive for all sufficiently large $j$ by (1).

Finally any missed component has a least member $x_*>1$. From its admission on, $A_j\ge1/x_*$. Since $B_b\to0$, (4) could then admit only bounded $b$. Finitely many such starts can leave only finitely often. This proves the last equivalence in (5).

**Variations.** The same proof permits $e>a\log j$ for any fixed $a>0$ and $\lfloor\lambda L\rfloor$ for any $0<\lambda<\delta$, choosing $0<\varepsilon<\delta-\lambda$ and adjusting $R,A$. The cap can be any sequence with $m_b/\log b\to\infty$ and $m_b\le c_\varepsilon b$ eventually. For example one can take a sufficiently small fixed multiple of $b$, rounded down.

## 5. What one event tells us

At any observed event (4), a permanently missed component with minimum already eligible would have to have minimum strictly greater than $(1+b)^P2^{\lfloor L/25\rfloor}/B_b$. Any still ineligible minimum exceeds $2^j-1$, since $r\le\lfloor\log x\rfloor$. Thus (4) provides a finite lower bound on any least permanent failure. The obstruction is producing such events at arbitrarily late dates. Equations (1) and (3) alone do not force even one in that range.

For a small example, take $P=0$ and use the growing partner list. At $j=9$ the present weight is between $.311026$ and $.311027$. The start $31$ has $b=4$, $r=4$, $e=5$, $B_b=3/8$ and $L=1$. The newly allowed partner $27$ reaches $31$ in three dates, so $31$ leaves, passing (4). Through depth ten the accepted departures are exactly $31,47,63,71,91,103$, all at $j=9$ on this list. None pass on the height list in that range. These early events do not give an asymptotic rate.

[The replay](check_uniform_rows.py) checks the single-date implication and the exact rational test on both lists. It does not infer eventual behavior from observed departures.
