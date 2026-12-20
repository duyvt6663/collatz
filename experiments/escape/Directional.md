# Directional comparison through 79,470 steps

**Exact computation for independent review.** With the small-start checks of [N3086](https://research-crafter.com/p/collatz/map?step=N3086), the two selection rules of [Comparison §2](Comparison.md) agree for every positive start through date $N=79470$. This further calculation uses integer arithmetic outside Lean. It concerns the selected pairs before imposing a height cutoff.

Take $B=2^{31}$. Use [the previous replay](Comparison.md) for agreement through date 1024 and for a drop or repeat by date 1024 from every start through $B$. Suppose there is a disagreement at some $(x,n)$ with $1024<n\le N$. At $T^n x$ let $(u,j)$ be the least positive start and its earliest visit through date $2n$, and $(w,l)$ the multiplier winner with ties going to the least start.

One pair is $(x,n)$. Hence $w\ge u$, $w\ge x>B$, and
$$
 G=\frac{P_l(w)}{P_j(u)}=\frac{H_j(u)}{H_l(w)}>1.
$$
Indeed a drop or repeat prevents either selection, and equal multipliers would force equal dates and identical choices. For $D=H_j(u)-u$, [Comparison §3](Comparison.md) gives
$$
 B(G-1)<D\le j/3,\qquad u>B-2N/3.
$$
The lower bound uses $H_l(w)\ge w>B$ and $w\ge u$. The upper bound uses distinct states at least $u$ before the first arrival.

## 1. Bounding the correction at the odd inputs

Number the odd inputs from $k=0$ and write $i_k$ for the date of the $k$-th such input. The increase in corrected height at that step is $2^{i_k}/3^{k+1}$. The state is $3^k H_{i_k}(u)/2^{i_k}\ge u$. Consequently
$$
 2^{i_k}\le 3^k M,\qquad
 M=\frac{3B}{3B-2N},
$$
since $H_{i_k}(u)\le H_j(u)\le u+2N/3$. For $j\le J$ also $2^{i_k}\le2^{J-1}$. Write $F(t)$ for the largest power of two at most $t\ge1$. If $K$ is the least integer with $3^K\ge2^J$, we obtain
$$
 D\le U(J)=\frac14+\sum_{k=0}^{K-1}
 \frac{F(\min(3^k M,2^{J-1}))}{3^{k+1}}.
$$
Absent terms can be included since they are positive. The sum for $k\ge K$ is at most $2^{J-2}/3^K\le1/4$.

## 2. Separating the two directions

The vectors $A=(75235,47468)$ and $E=(50508,31867)$ have determinant of absolute value one. Put
$$
 R=2^{75235}/3^{47468}>1,\qquad S=3^{31867}/2^{50508}>1.
$$
For $0<d=|j-l|\le N$ write $(d,e)=aA+bE$ with integer coefficients, choosing $e$ so that $2^d/3^e$ is the shorter path's multiplier divided by the longer one's. At least one coefficient is positive and both cannot be positive since $75235+50508>N$. The ratio is $R^a S^{-b}$.

* If $j>l$, this ratio is $G>1$. Then $a\ge1$, $b\le0$. For $(d,e)=A$ we have $G=R$ and $j\le N+75235$. Otherwise $b\le-1$ since $2\cdot75235>N$, so $G\ge RS$ and $j\le2N$.
* If $j<l$, this ratio is $1/G<1$. Then $a\le0$, $b\ge1$, so $G\ge S$ and $j\le N$.
* If $j=l$, distinct multipliers have ratio at least three. This contradicts $B(G-1)<D\le2N/3$.

For the three remaining cases the [integer replay](check_directional.py) gives the following bounds in units of $2^{-26}$. The last column rounds down.

| $J$ | Lower bound $g$ for $G$ | Upper bound on $2^{26}U(J)$ | $\lfloor 2^{26} B(g-1)\rfloor$ |
| ---: | :---: | ---: | ---: |
| 154705 | $R$ | 1575109057071 | 1575137825005 |
| 79470 | $S$ | 809133906004 | 1046991110968 |
| 158940 | $RS$ | 1618238932277 | 2622140379287 |

The script encloses $3^k$ by keeping its 48 leading bits, with the common power of two factored out. It uses the upper endpoint for the numerator of each summand and the lower for the denominator, then rounds each summand up to the grid. Hence $D\le U(J)<B(g-1)$ in all cases, a contradiction. No optimality of $N$ or assertion of agreement at all dates is claimed.

~~~sh
python3 -IB check_range.py --extended
python3 -IB check_directional.py
~~~
