# Testing only the landing values attached to possible minima

**Written argument for independent review, following [N4693](https://research-crafter.com/p/collatz/map?step=N4693).** Use the ordinary shortcut $T$, with odd step $(3m+1)/2$ and even step $m/2$. Let $D(m)$ be the time to one, possibly infinite. We give a small explicit list of labels for a single date. It covers even a hypothetical least failure divisible by three. **Excluding failure on the list is open.**

## Statement

Write $L=\log_2Y$, let $H\to\infty$ with $H\le Y^{1/20000}$, and choose any one integer $2.03L\le t\le3.17L$. For example take $H=\lceil L\rceil$ and $t=\lceil2.03L\rceil$. As in [ExactDate](ExactDate.md), count only
$$
 Y<z\le 2Y,\quad z\equiv535\bmod576,\quad
 \tau_H(z)=t,\quad \#\{0\le i<t:T^iz\text{ odd}\}=k.
$$
Here $\tau_H$ is first entry at or below $H$. We use slightly wider bands than the example there. Choose the unique integer $k$ with
$$
 23/20\le Q=2^t H/(3^kY)<69/20.
$$
Set $[a,b]=[0.878,0.995]$ for $Q\le2$ and $[a,b]=[0.505,0.575]$ otherwise.

For integers $R\ge\max(150,\lceil\log_2 H\rceil)$ and $128\le A\le R$ we specify a finite list $\mathcal V\subset[aH,bH]$ of integers prime to three. Keep only starts with landing value $T^t z\in\mathcal V$.

* For $A=R$ the list has size
  $O(H^{\rho}/(\log H)^{3/2})$, where $\rho=\mathcal H(1/\log_2 3)=0.9499555\ldots$ and $\mathcal H$ is binary entropy. The prefix constraint saves an extra factor of $\log H$ over using the final odd count alone.
* Even one permanent failure forces at least one failed label in the list for all sufficiently large $Y$. That label alone receives $\gg (Y/H)^{0.8001}$ starts, all failures. Consequently $O(Y^{4/5})$ failures passing this restricted test along any unbounded sequence would imply Collatz. No density theorem is used. For comparison, with [N3190](https://research-crafter.com/p/collatz/map?step=N3190) and [bounded placement](Local.md), one failure would give $\gg H$ failed labels in either full band. The list can therefore discard a proportion tending to one of those failures while still having to detect at least one.
* Suppose instead that the count still missing one after $t+B$ steps, $B\ge0$ an integer, is $O(Y^{4/5})$. Then for all sufficiently large such $Y$, **every integer** $1\le m\le H/18$ satisfies
$$
 D(m)\le \max(B+7,R+1)+A\log_{5/4}m . \tag{1}
$$
  In particular with $A=128$ and $R=\max(150,\lceil\log_2 H\rceil)$ the deadline is $B+O(\log H)$, at the cost of a slightly larger list of size $O(H^{0.951176}/(\log H)^{3/2})$.

## Sieve by smaller starts

Start with the integers $2\le m\le H/18$. Discard $m$ if there exist $1\le y<m$ and $0\le i,j\le R$ such that
$$
 T^i m=T^j y,\qquad i-j\le A\log_{5/4}(m/y). \tag{2}
$$
This is an integer test. For $i>j$ compare $5^{i-j}y^A$ with $4^{i-j}m^A$. Any least failure survives since a meeting with a smaller start would force it to succeed. Call the remaining starts candidates.

Every candidate satisfies $T^i m>m(4/5)^{i/A}$ for $1\le i\le R$, by taking $j=0$. Each exceeds 4095, since [direct checks](check_landing_list.py) give $D(m)\le150$ and $D(m)\le128\log_{5/4}m$ for $2\le m<4096$. A candidate is $3\bmod4$. Even starts halve and odd $m\equiv1\bmod4$ satisfy $T^2m=(3m+1)/4\le4m/5$.

## Seven odd inputs suffice for placement

For each candidate use the outputs $q_j=T^{s_j}m$ immediately after its $j$-th odd input for $1\le j\le7$. These occur by step 11. Indeed all values through this step are greater than $4m/5$. For $0\le s\le11$, with $j$ odd inputs,
$$
 1\le \frac{2^sT^s m}{3^j m}
   =\prod_{\substack{0\le i<s\\T^im\text{ odd}}}
       \left(1+\frac1{3T^im}\right)
   \le (1+5/(12\cdot4096))^{11}< 1.002.
$$
With $j\le6$ at $s=11$ this would give $T^{11}m<4m/5$. Each $q_j$ is prime to three and $q_j\le1.002(3/2)^7m<18m\le H$.

Sort the seven numbers $3^j$, $1\le j\le7$, after dividing each by a power of two to put it in $[1,2)$. The largest ratio of consecutive entries, including the wrap to twice the first, is $9/8$. For either band $b/a>(9/8)\cdot1.002$. Hence for some $j$ and integer $r$,
$$
 aH\le 2^{r-s_j}3^j m\le bH/1.002 .
$$
Thus $v=2^r q_j$ lies in $[aH,bH]$. Necessarily $r\ge0$ since $a>1/2$ and $q_j\le H$. Put just one such $v$ into $\mathcal V$, choosing the least $j$ with a valid $r$. We have $T^r v=q_j=T^{s_j}m$ exactly, and
$$
 2^{s_j-r}\le 1.002\cdot3^7/(18a)<256 .
$$
Therefore $s_j-r\le7$. Different candidates may contribute the same label. Only one copy is needed.

## From starts to labels and back to small integers

For every listed label $v$, $1+1/128\le Qv/H\le2-1/128$. Thus the [per-label theorem](ExactDate.md#prescribing-a-label-date-and-odd-count) applies with $\epsilon=1$, $\eta=1/128$. Every single listed $v$ has $\gg(Y/H)^{0.8001}$ starts. Since $0.8001(1-1/20000)>4/5$, the stated delayed cap forces $D(v)\le B$ for every such $v$. If the cap counts only permanent failures then it excludes every failed label. In particular the label of any least failure, eventually in range, would be impossible.

In the finite version $q_j>1$ and all states on the halving path from $v$ to $q_j$ exceed one. Thus $D(m)\le s_j+D(q_j)=s_j+D(v)-r\le B+7$ for each candidate. For the other starts induct on $m$ using (2). If $D(y)<j$, the meeting point lies in $\{1,2\}$ and $D(m)\le R+1$. Otherwise $D(m)\le D(y)+i-j$, so (2) telescopes against the term $A\log_{5/4}m$ in (1). The base $m=1$ is immediate.

## The list size

Write $\alpha=\log_2 3$. In a dyadic range $2^n\le m<2^{n+1}$ take the first $n$ input parities of each candidate. They determine $m$ uniquely in this range, since two equal words give final difference $3^{k_n}$ times initial difference divided by $2^n$. Here $k_i$ counts the odd inputs before time $i$.

If $A=R$, then $T^im>4m/5$ for $i\le n$. If $A=128$, then $T^im>m2^{-\delta i}$ with $\delta=\log_2(5/4)/128$. In both cases the product correction up to any $i\le n$ is bounded by two for large $n$, by bounding the sum of reciprocal inputs by $O(n2^{-(1-\delta)n})$. Thus for all $i\le n$,
$$
 k_i-pi\ge-2,\qquad
 p=\begin{cases}1/\alpha&A=R,\\ (1-\delta)/\alpha&A=128.\end{cases}
$$
In either case $1/2<p<1$.

For clarity we give the path count. Under independent Bernoulli($p$) inputs, $S_i=k_i-pi$ is a centered walk with bounded increments. For this walk or its negative, the probability of staying at least $-u$ up to time $N$ is $O((1+u)/\sqrt N)$ for $u\ge0$. Indeed stop at the first exit below $-u$ or above $\sqrt N$, or at $N$, whichever comes first. The stopped variable lies between $-u-1$ and $\sqrt N+1$, has mean zero and therefore second moment at most $(u+1)(\sqrt N+1)$. This second moment equals $p(1-p)$ times the expected stopping time, by summing the conditional variances. Markov bounds the probability of reaching time $N$ without exit. The probability of upper exit is at most $(u+1)/\sqrt N$ by the zero mean. Together these give the claim.

Split the word into three consecutive parts of sizes differing by at most one. If $S_i\ge-2$ always and $S_n\in[l,l+1)$, $l\ge-2$ an integer, the first part stays above the lower barrier and the **negative** reversed sums in the last part stay at least $-l-3$. These independent restrictions cost $O((l+4)/n)$ in probability. Given the outer parts the middle sum must lie in an interval of length one. Its binomial probability is $O(n^{-1/2})$ by Stirling's estimate. Each word in this event has probability
$$
 2^{-n\mathcal H(p)}(p/(1-p))^{S_n},\qquad
 \mathcal H(p)=-p\log_2 p-(1-p)\log_2(1-p).
$$
Dividing by the minimum word probability and summing the convergent series in $l$ gives $O(2^{n\mathcal H(p)}n^{-3/2})$. Summing dyadic ranges to $H/18$ proves the two bounds, using $\mathcal H((1-\delta)/\alpha)=0.95117527\ldots$.

## Keeping exactly the original bands

To use the original [N4693](ExactDate.md) choice of $k$ and bands $[0.91,0.94]$ or $[0.53,0.56]$ unchanged, sieve $m\le H/2^{24}$ and use the first **41** odd inputs. The same assertions hold on this range with $B+42$ replacing $B+7$ in (1). The list-size exponents are unchanged.

Indeed $T^i m>4m/5$ through step 65. Up to the 41st odd input the correction is at most $(1+5/(12\cdot4096))^{41}<1.005$. With at most 40 odds by step 65 we would have $T^{65}m\le1.005\cdot3^{40}m/2^{65}<4m/5$. All 41 outputs are at most $1.005(3/2)^{41}m<2^{24}m$. The largest circular ratio for these 41 powers is $70368744177664/68630377364883$, smaller than the ratio of either narrow band divided by $1.005$. Consequently the same placement works with $2^{s_j-r}\le1.005\cdot3^{41}/(2^{24}\cdot0.53)<2^{42}$. This proves the stated bound with room to spare.

[Landings.lean](Relaunch/Landings.lean) checks the finite descent implication for comparisons with integer budgets, including the case of an earlier visit to one. Take the floor of the budget in (1). Since the two comparison times are integers, rounding both budgets down preserves their required inequality. It also checks the empty-set implication from the single-label count.

The sieve and placement are finite. The entropy proof is written. None of these bounds establish that the listed values reach one.
