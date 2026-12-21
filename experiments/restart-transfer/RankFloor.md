# The high and low contributions to a 95 percent rank prediction

**For independent review.** A permanent counterexample could escape or enter another cycle. Either possibility would force the high prediction accuracy in [N5499](RankLaw.md) under its project assumptions. We bound the contribution from paths whose minimum stays high up to a finite deadline. The remaining low term can contain the whole limiting failure mass.

## 1. The bound

Use the shortcut map $T(2z)=z$, $T(2z+1)=3z+2$. Let $\tau$ be the first date in $\{1,2\}$, allowing infinity. For uniform $a\in[2^K,2^{K+1})$ write $k_j$ for the number of odd departures through $j$ steps and $d(a)={\bf1}_{100 k_{5K}>251K}$. Divide the octave into $2^{\lfloor K/2\rfloor}$ equal consecutive blocks $I$. In each, sort all starts by first date $j\le5K$ with
$$
                   2^j\ge 2^{K-\lfloor K^{1/4}\rfloor}3^{k_j},
$$
using date $5K+1$ for absence and increasing $a$ for ties. Predict $d=1$ in the last quarter and zero elsewhere. Let $e_I$ be the error fraction.

Define the low remainder using only the actual trajectory up to two finite deadlines.
$$
 m_K(a)=\min_{0\le j\le\lfloor4.86K\rfloor}T^ja,\quad n=\lfloor K/50\rfloor,\qquad
 L_{K,A}=\Pr_a\{m_K(a)<2^A,\ \tau(m_K(a))>n\}.
$$
Put $p_*=H_2(1/\log_2 3)$. On the ordinary first-site inputs of [W2217 §§2–3](https://research-crafter.com/p/collatz/docs/W2217), for $0\le\epsilon<1/4$ and any fixed $B>0$,
$$
 \boxed{\displaystyle
 (1/4-\epsilon)\Pr_I(e_I\le\epsilon)
 \le L_{K,A}+O\!\left(2^{-(1-p_*)A}(1+A)^{-3/2}\right)+O_B(K^{-B}) .} \tag{1}
$$
The estimate is uniform over integers $A\ge0$ with $C(1+A)\le n$ for a sufficiently large constant $C$. With the extra hypothesis (H) of [LongMinima](LongMinima.md), one can use $O(2^{-cA})$ with a possibly different $C$. The first row of W2555 gives $c=.07348964$ on its stated assumptions. These constants give no practical numerical estimate at current verification heights.

At $\epsilon=.05$ the multiplier on the left is $1/5$. In particular if all starts below a fixed $2^A$ are known to succeed, then $L_{K,A}=0$ for large enough $K$. An upper from any one such fixed cutoff can still be positive. Under [RankLaw (6)](RankLaw.md), vanishing $L_{K,A}$ along a sequence $K\to\infty$, $A\to\infty$ in range would exclude **even one** permanent failure.

## 2. Integer part

If $\tau(a)=u\le\lfloor 4.88K\rfloor$, positivity of the additions gives $2^K3^{k_u}/2^u\le2$. On the closed cycle the two parities alternate. For $\alpha=\log_2 3$ and $\mu=1-\alpha/2$,
$$
 k_{5K}\le (u-K+1)/\alpha+(5K-u+1)/2
          = 2.5K+(\mu u-K+1)/\alpha+1/2 <2.51K
$$
for $K\ge600$, since $2^{84}<3^{53}$ gives $\alpha>84/53$ and $600(1+.01\alpha-4.88\mu)>1+\alpha/2$. Consequently a one bit requires either $m_K\ge2^A$ or the event in $L_{K,A}$, using $\lfloor4.86K\rfloor+n\le\lfloor4.88K\rfloor$. A block with $e_I\le\epsilon$ has at least a $1/4-\epsilon$ fraction of ones. This already gives an exact upper with $\Pr_a(m_K\ge2^A)$ in place of both error terms in (1). It uses only the size of the last quarter, so it even holds for arbitrary sorting.

[Lean](Relaunch/RankFloor.lean) checks this part using only integer powers. For any lists of blocks of length $L$, each with exactly a quarter of its starts predicted one, `frequency_bound` proves $L$ times the number of blocks with at most 5% errors is at most five times the number of observations in the union of the high and low events. It assumes $K\ge600$ and $a\ge2^K$. The [replay](check_rank_floor.py) includes whole smaller octaves where the early-hit implication has exceptions. The theorem makes no assertion at those sizes.

## 3. High minima and first sites

Use the first site $V$ and entry time $s$ of W2217 with cutoff $65536$ and slope $t=.6309$. Every high site is in $E_b$ of [CriticalFloor](CriticalFloor.md). The inputs from W2217 are
$$
                 \Pr(V=v)\ll 1/v,\qquad
                 \Pr(s>4.84K)\ll_B K^{-B}.                            \tag{2}
$$
The first follows from its §2 using N2673. For the second, use its ordinary clock argument §3 (4) at width $K$ and terminal width $\lceil K^{1/4}\rceil$. This uses the fair-walk coupling in W1702. The fair crossing has center $K/\mu$ with $1/\mu<4.84$, and the fixed linear excess has exponentially small fair probability by the binomial bound. The coupling and clock errors give the displayed remainder. No marked pair law or correlation estimate is used in this step.

On $s\le4.84K$, the event $m_K\ge2^A$ requires at least $n$ more steps staying at that floor from $V$. Apply [CriticalFloor (1)](CriticalFloor.md) with $J=0$ after constant rescaling in (2), using a bounded adjustment for small $A$. This proves (1). The same argument uses [LongMinima (1)](LongMinima.md) when (H) is assumed.

## 4. What is still missing?

Suppose the first-site probabilities have limiting law $\nu$ as in [W2369](https://research-crafter.com/p/collatz/docs/W2369), and write $p=\nu\{v:\tau(v)=\infty\}$. For **every** $A(K)\to\infty$,
$$
                 L_{K,A(K)}\longrightarrow p .                       \tag{3}
$$
Indeed truncate $V$ to a fixed finite set at arbitrarily small cost, and discard $s>4.84K$. On that set $m_K\le V<2^A$ eventually. A successful site reaches the closed cycle by $\lfloor4.86K\rfloor$ for all sufficiently large $K$, making $m_K\le2$. For a permanent failure every visited integer also fails. This proves (3) by removing the truncation. There is no independence assertion about the minimizing date.

The distinction in (3) is important. Raising the floor suppresses the high term, yet launches that reach a fixed failing integer always remain on the other side. This argument cannot turn a bound for high minima alone into a proof of the conjecture. The [integer replay](check_rank_floor.py) checks the deterministic date margins, sorts actual octaves, and accounts separately for low and high contributions.
