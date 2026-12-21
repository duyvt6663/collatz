# Genuine predecessors of one anchor

**Written argument for review.** The [rounding list](Weights.md) includes unrelated inputs. We can keep only the unique backward path and even erase long predictable stretches. The upper bounds below are uniform in the anchor. They still allow unboundedly many returns.

Set $c=8/5$, $\beta=\log_2 3$, $\delta=c/\beta-1$. Logs without subscripts are natural. For $K\ge2$ take any $K<y\le K^c$ with $y\equiv9\bmod18$. Trace backwards from $y$ while above $K$, stopping when the rule fails.

| Input | Predecessor |
|---|---:|
| $z\equiv1\bmod3$ | $(2z+1)/3$ |
| $z\equiv0\bmod9$ | $8z/9$ |

The first predecessor is odd, the second a multiple of eight. The domains are disjoint, and each inversion is exact. Keep just the $9\bmod18$ entries above $K$, including $y$, in **increasing** order. Denote their number by $q_K(y)$. If $y$ completes $n$ more steps, all these entries do too. By [the rounding identities](Relaunch/Anchor.lean) all occur in the original list. Every path staying in the interval and ending at $y$ uses only these entries for its returns.

## An upper bound for every genuine list

Write $L=\log(27/16)$, $l=\log(9/8)$. On the segment from the earliest return $x$ to $y$, label each state by its outgoing row, including the known A at $y$. Put $d_A,d_B$ equal to the numbers of adjacent AA and BB transitions respectively, including the last transition into the label at $y$. Then
$$
 (q_K(y)-1)L+d_A\log(3/2)+d_B l
 \le \log((y-1)/K). \tag{1}
$$
Indeed a later return occurs precisely at a BA transition. An A output is $1\bmod3$, and a B output is a multiple of nine. The segment begins and ends with label A, so there are equally many AB and BA transitions, each numbering $q_K(y)-1$. Each row satisfies $F(z)-1\ge(f/w)(z-1)$ with $(f,w)=(3,2)$ or $(9,8)$, proving (1).

In fact, uniformly over all these anchors,
$$
 q_K(y)\le 1+\frac{3\log K}{5L}-\omega(1). \tag{2}
$$
That is, the gap below the elementary ceiling tends to infinity, even without requiring any continuation from $y$. The coefficient of $\log K$ is about $1.147$. We give a quantitative form before treating more general patterns.

### How many scales can be close to the ceiling?

Use the scale indices of [Quantitative](Quantitative.md), with $K_j=2^{2^j}$ and $K_j\le K<K_{j+1}$. Restrict to $K\ge2^{256}$. For a fixed integer $D\ge0$, at most
$$
 2^{83+30(D+1)}(D+1)^{17} \tag{3}
$$
indices admit **any** such $K,y$ with $q_K(y)\ge1+\tfrac12\log K$ and $d_A+d_B\le D$.

To see this, use the two integer coordinates
$$
 Z_A(z)=11z-9,\qquad Z_B(z)=11z-8 .
$$
At each row the next coordinate is the current one multiplied by $f/w$, **plus** $-1,0,0,1$ on AA, AB, BA, BB respectively. Let $W_i,M_i$ denote the cumulative products of $w,f$ before step $i$, with final products $W,M$. Telescoping gives
$$
 Z_A(x)+\sum_i e_i W_{i+1}/M_{i+1}=(W/M) Z_A(y),
$$
where $e_i$ is that signed correction. Hence $Z_A(x)$ has a representation modulo $W$ by at most $D$ signed terms $2^b/3^a$ with ordered exponents, each at most one in absolute value.

Put $K'=Z_A(x)-1$. Then $K\le K'\le K^2$, $K'< Z_A(x)\le3K'/2$. By (1) and $f\le(f/w)^{20}$ on both rows, $M\le K^{12}$. Also $x M/W\le2y$ since $(x-1)M/W\le y-1$. Thus
$$
 \frac{W}{Z_A(x)}\ge\frac{M}{22y}\ge\frac{27^{q_K(y)-1}}{22K^c}
 \ge \frac{K^{(3/2)\log3-8/5}}{22}\ge K^{1/50}\ge(K')^{1/100}.
$$
The penultimate inequality holds already for $K\ge2^{256}$, using $\log3>1.098$ and $22<2^5$. In particular the representation cannot be empty. Apply [the ordered representation proof](Quantitative.md#the-quantitative-theorem) at the actual number of terms. This number is below $K'$ since the number of rows is at most $(3/5)\log K/l$. Summing its per-dimension bounds through dimension $D+1$ gives $2^{82+30(D+1)}(D+1)^{17}$ indices for $K'$. Every possible index for $K'$ covers only that same index or its predecessor for $K$. This proves (3).

By (1), either $q_K(y)<1+\tfrac12\log K$ or outside the exceptional indices one can subtract at least $(D+1)l/L$ from the elementary ceiling. Taking $D$ arbitrarily large proves (2). For example, among $0\le j<J$, all but $O(\sqrt J)$ indices have the latter improvement with $D=\lfloor(\log_2 J)/64\rfloor$ for every anchor above the half-log threshold. This counts exceptional indices without locating the last one.

## Erasing predictable pairs

Label each genuine return $z$ by
$$
 (b(z),a(z))=(\lfloor\nu_3(z)/2\rfloor,\nu_2(z-1)).
$$
On an interior return these are exactly the lengths of the preceding B run and following A run. The B run starts at an A output prime to three. Each B contributes two factors of three. Each A removes one factor of two from $z-1$ until its output is even.

Consider a deterministic predictor with finitely many states. Each state emits one pair of positive lengths, then updates deterministically from the state and the **observed** pair. Count a miss if either length was wrong. Permit the predictor and starting state to depend on the full list, $K$ and $n$. Impose either of these complexity limits along the family of tests.

* The number of states is bounded by a fixed constant. Output lengths can be arbitrarily large.
* The sum, over all states, of the two lengths emitted by each state is $o(\log K)$. The number of states may grow.

For each anchor ignore any bounded number of intervals $[u_i,v_i]$ of total log width $H=\sum_i\log(v_i/u_i)\le h\log K$ with fixed $h<\delta$. Count misses only at returns **outside** these intervals. The predictor may restart at each interval boundary.

**Sufficient test.** It suffices to find arbitrarily large $K$ and one depth $n=n(K)$ such that for **each** anchor completing $n$ steps one can arrange boundedly many counted misses. The bound on misses must be uniform. For example the one-state test allows one to delete *every* occurrence of the most frequent length pair, even when its value depends on the anchor, together with one arbitrary interval $[R,RK^{3/320}]$. Here $3/320<\delta$ follows from $3^{323}<2^{512}$. The test still needs proof along an unbounded family of $K$.

### A bound on the numerator of predicted stretches

Suppose a finite segment starts at $X>K$ and ends at $Y\le 3K^c/2$. Select a bounded number of disjoint stretches made of correctly predicted consecutive complete pairs. One can include any bounded number of extra constant runs. Let $M_P,W_P$ be numerator and denominator products of selected rows and $M_U,W_U$ those of the rest. Then
$$
 \log M_P\le\log Y+o(\log K). \tag{4}
$$
In particular, even for an anchor with no continuation, the combined length in **pairs** of any bounded number of such stretches on its genuine path is at most $\log y/(3\log3)+o(\log K)$, as a pair consumes at least three factors of three. This coefficient is at most $0.486$ in units of $\log K$. Omit the first and last return when their runs are clipped.

For the proof, along a correct stretch, the observed pair is the emitted one, so the next state is a function of the state alone. The stretch consists of a transient, whole copies of a cycle and a final fragment, with each of the three constituent words (taking just one copy of the cycle) visiting each state at most once. Under the second complexity limit these words have $o(\log K)$ rows. Under the first limit the transient and fragment have only boundedly many constant runs. On any sequence of putative violations, pass to a subsequence for each cycle on which the number of copies is bounded or tends to infinity. In the former case expand them into boundedly many constant runs. In the latter the row length of one copy is $o(\log K)$, since the segment has $O(\log K)$ rows.

Write $X=R+(W/M)Y$ in inverse form, where $W=W_PW_U$, $M=M_PM_U$. For a piece starting after cumulative slope $\lambda$, multiply its inverse constant by $1/\lambda$. Each constant run contributes at most two signed products of powers of two and three. A word of $o(\log K)$ rows has inverse constant of rational height $K^{o(1)}$. For a whole repeated cycle with forward map $z\mapsto(mz-C)/v$ and $t$ copies, the contribution is
$$
 \frac{C}{m-v}\left(\frac1\lambda-\frac1{\lambda(m/v)^t}\right),
$$
also two such products with coefficients of height $K^{o(1)}$. For every unselected piece, use its ordinary inverse constant $C'/m'$ as in [Weights](Weights.md), charged at most $m'$ in the product of absolute values at infinity, two and three. There are boundedly many pieces.

As in [the sparse representation proof](Bands.md#a-sparse-representation-bound-for-finite-integer-segments), eliminate fixed rational dependencies among the bounded terms of $R$ on subsequences. Adjoining $X$ preserves independence because $X>K$. Use coordinate forms at infinity and three, and at two replace $X$ by $X-R$. The product is at most $XM_U K^{o(1)}/W$. Clearing the bounded number of small denominators costs $K^{o(1)}$ and clearing powers of two and three leaves the product unchanged. All heights are polynomial in $K$. [Schlickewei's Subspace Theorem, Bilu Theorem 2.3](https://smf.emath.fr/sites/default/files/2025-03/AST317__sample.pdf#page=5) therefore gives $W\le XM_U K^{o(1)}$. Otherwise there is a fixed nontrivial dependence on an infinite subsequence. If the independent sublist is empty, $W$ divides $X$. Multiplying the bound by $M_P/W$ yields $M_P\le X M/W\cdot K^{o(1)}\le2Y K^{o(1)}$, proving (4).

### Why the test addresses even one survivor

Follow a hypothetical survivor from the first $X>K$ to the first $Y>K^c$. For all large $K$, $X\le3K/2$ and $Y\le3K^c/2$. Partition the rows as an initial A run, consecutive $B^bA^a$ pairs and a final B run, allowing empty endpoint runs. Every pair centre is a return in the interval and, except possibly for $X$ itself, these exhaust the returns in it. If no returns exist along a subsequence then all rows comprise only the endpoint runs. Taking all rows in (4) contradicts $\log(Y/X)\ge(c-1)\log K-O(1)$ and the identity below.

Take $y$ to be the last return in the interval. Its genuine list contains precisely the returns in the interval, since the backward path is unique. It completes every finite depth. Keep as unselected only those interior pairs whose centre is ignored and whose entire state range lies inside an ignored interval. A pair whose centre is ignored but whose range crosses an endpoint is charged as a separate exceptional pair. At most twice the number of intervals can do this, since pair interiors are disjoint. The initial and final runs, the first and last pairs with possibly clipped lengths, all exceptional pairs, and all misses outside the ignored range contribute only boundedly many extra constant runs. The remaining selected pairs form boundedly many correctly predicted stretches. Thus (4) applies.

The sum of log slopes of the unselected pairs is at most $H+o(1)$. Their actual log growth is at most $H$ by disjoint interiors, and the difference from log slope is $O((\log K)/K)$ in the entire segment. If $B_P$ counts selected B rows, then exactly
$$
 \log M_P=\frac{\log3}{\log(3/2)}
 \left(\log(M_P/W_P)+B_P\log2\right).
$$
Consequently (4) forces
$$
 H\ge\delta\log K+B_P\log2-o(\log K),
$$
contradicting $h<\delta$. This proves the sufficient test.

[Arithmetic checks](check_predictions.py) exercise the reconstruction, defect coordinates and numerator identities on 2,047 finite paths containing 8,191 return entries. They also check 1,020 cycle decompositions. These are finite checks of the formulas, separate from the written asymptotic arguments.
