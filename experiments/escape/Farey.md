# Comparing the two rules over billions of dates

**Written proof and integer certificate for independent review.** The tests are those of [Comparison §2](Comparison.md). At $z=T^n x$ consider all positive starts reaching $z$ at a date through $2n$. One rule maximizes the multiplier and then minimizes the start. The other minimizes the start and then takes its first visit. We compare whether each rule selects $(x,n)$, before imposing any height cutoff.

For each row, **agreement holds for every $x\ge B$ and every $0\le n\le N$**. The middle column gives the exact last date passing the sufficient separation test of Comparison §3. The final column uses a sharper bound on the corrected height. No claim of optimality is made for this last column.

| $B$ | Last date for separation | $N$ using blocks of odd inputs |
| --- | ---: | ---: |
| $2^{31}$ | 50,507 | 77,900 |
| $20\cdot 2^{58}$ | 915,219,254 | 3,390,000,000 |
| $2^{71}$ | 35,853,830,787 | 103,768,467,012 |

None of these three rows uses external orbit verification. The third row is the one relevant to a possible [least counterexample](Full.md) under the project's verification assumption. The first row and the [extended computation](check_range.py) give all starts through date 77,900, improved to **79,470** by the [directional calculation](Directional.md).

There is a separate conditional conclusion for the middle row. [Oliveira e Silva's computation](https://sweet.ua.pt/tos/3x%2B1.html) reports all first-descent records for the same shortcut map below $20\cdot 2^{58}$. The last of 35 entries drops at step 1,005. Assuming completeness of this census, the middle row therefore gives **agreement for every positive start through date 3,390,000,000**. Through date 1,024 use Comparison §4. Thereafter each smaller start has dropped or repeated and cannot be chosen by either rule. Start 1 repeats at step 2. We did not infer a deadline from eventual convergence.

For an optional check, download the stopping-time records linked under Computational results on that page. Give the compressed file to [check_record.py](check_record.py) as its sole argument. This replays each listed first descent. It cannot check that the record search missed no intervening start. No external data is needed for the rest of this file.

## 1. Two integer vectors suffice

Write $E(d,k)=d\ln2-k\ln3$. Fix $N\ge1$. Choose integer vectors $p,q$ of determinant one, with first coordinates $0<d_p,d_q\le N$, $d_p+d_q>N$, and $E(p)>0>E(q)$. Every integer vector $v=(d,k)$ with $1\le d\le N$ has an expression $v=ap+bq$ for integers $a,b$. Both coefficients cannot be positive since $d_p+d_q>N$. Both cannot be nonpositive since $d>0$. Thus the signed errors add in absolute value. In particular

$$
 |E(v)|\ge\min(E(p),-E(q)).
$$

For two multipliers at dates $n$ and $m\le 2n$ with $m\ne n$, take $d=|m-n|$, and let $k$ be the number of odd inputs on the longer path minus that on the shorter. The log of the larger multiplier divided by the smaller is $|E(v)|$. Unequal multipliers at the same date have log ratio at least $\ln 3$.

For the middle column the [integer certificate](check_farey.py) finds $p,q$ by starting with $(1,0),(1,1)$ and replacing the column of matching error sign by the sum until the first coordinates sum to more than $N$. The check uses only the determinant, signs, first coordinates and strict bounds on both errors. It verifies that their absolute values exceed $\ln(1+2N/(3B))$. The same date case follows from $2N<3B$. For $n=N+1$ the certificate exhibits $0<d\le n$, $0\le k\le d$ with $0<|E(d,k)|<\ln(1+2n/(3B))$. The slopes $1/2^n$ and $3^k/2^{n+d}$ are among those used in the separation test. The same difference still witnesses failure at every later date. This establishes the exact middle column and says nothing about the existence of paths from those exponents meeting at a common target.

## 2. A smaller bound on the correction

Suppose at least one rule selects $(x,n)$, $x\ge B$, $n\le N$ as in the last column. Denote the least start and its first visit by $(u,j)$ and the weighted winner by $(w,\ell)$. Write $P_i(y)=3^{K_i(y)}/2^i$ and $H_i(y)=T^iy/P_i(y)$. By the least-start argument of Comparison §3,

$$
 u\le x\le w\le H_\ell(w)\le H_j(u)\le u+j/3,\qquad j\le2N.
$$

All states of $u$ through the visit are at least $u$, and $H_i(u)$ is nondecreasing. Hence throughout that path

$$
 \frac1{P_i(u)}=\frac{H_i(u)}{T^iu}\le1+\frac{2N}{3B-2N}\le1+\frac1r .
$$

Here and below the certificate checks the constants in the following table.

| $B$ | $r$ | $L$ | $D$ | $t$ | $C$ | $A$ | $c$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $2^{31}$ | 10000 | 665 | 1054 | 20000 | 481 | 0.1522 | 161 |
| Both larger floors | 1000000 | 15601 | 24727 | 50000 | 11256 | 0.15175 | 3753 |

At the odd input with $k$ previous odd inputs, let its index be $i_k<j$. The increment of height is $R_k/3$, with $R_k=2^{i_k}/3^k$. The even steps add nothing. Group the odd inputs into blocks of $L$ consecutive indices $k$, allowing an incomplete last block. For a block beginning at $k_0$, write $k=k_0+s$ and set

$$
 U_s=R_{k_0+s}(3^L/2^D)^{s/L}
     =2^{i_{k_0+s}-Ds/L}/3^{k_0}.
$$

The numbers $\log_2 U_s$ have distinct fractional parts separated on the unit circle by at least $1/L$, since $\gcd(D,L)=1$. In decreasing order the $U_s$ are therefore bounded by their largest value times $1,2^{-1/L},\ldots,2^{-(L-1)/L}$. The ratio of the largest to the smallest adjustment factor $(3^L/2^D)^{s/L}$ is at most $1+1/t$ by direct integer comparison. Consequently

$$
 \sum_{k\text{ in block}} R_k
 \le(1+1/r)(1+1/t)\sum_{s=0}^{L-1}2^{-s/L}
 \le(1+1/r)(1+1/t)\left(1+\frac{L}{2\ln2}\right)<C.
$$

The second inequality integrates the decreasing function over $[0,L]$. Put $h=0.63094$, so that $3^h>2$. For $k\ge\lceil hj\rceil$ the bound $R_k\le 2^j/3^k$ sums to at most $3/2$. The remaining indices fit in at most $hj/L+1$ blocks, so

$$
 H_j(u)-u\le\tfrac13\left(C(hj/L+1)+3/2\right)\le Aj+c .
$$

## 3. Which duration needs the better correction?

If both multipliers are equal, the dates coincide by prime factorization, and both tie rules choose the same start. Otherwise,

$$
 0<\ln\frac{P_\ell(w)}{P_j(u)}
  =\ln\frac{H_j(u)}{H_\ell(w)}
  \le\frac{Aj+c}{B}.
$$

Equal durations are impossible since $B\ln2>2AN+c$. Take $v=(d,k)$ as in §1. If $E(v)<0$, the weighted winner is the longer path, so $j\le n$. If $E(v)>0$, the ordinary winner is longer and $j\le n+d$. Take the following bases for the final column and strict lower bounds $e<BE(p)$, $f<-BE(q)$.

| $B$ | $p$ | $q$ | $e$ | $f$ |
| --- | --- | --- | ---: | ---: |
| $2^{31}$ | $(75235,47468)$ | $(50508,31867)$ | 23471 | 15601 |
| $20\cdot 2^{58}$ | $(630138897,397573379)$ | $(2878193827,1815938122)$ | 610146169 | 7263398191 |
| $2^{71}$ | $(10439860591,6586818670)$ | $(93328606422,58883794651)$ | 23902553858 | 34792886376 |

A negative error requires $b\ge1$ and $a\le0$, hence $B|E(v)|>f>AN+c$. If $v=p$, then $BE(v)>e>A(N+d_p)+c$. Any other positive error has $a\ge1$, $b\le0$ and either $a\ge2$ or $b\le-1$. Thus $BE(v)>\min(2e,e+f)>2AN+c$. All cases contradict the upper bound. This proves agreement.

## 4. Reproducing the arithmetic

Run the following with assertions enabled.

~~~sh
python3 -IB check_farey.py
~~~

For $s=3,2$ the identity $\ln((s+1)/(s-1))=2\sum_{i\ge0}s^{-2i-1}/(2i+1)$ gives $\ln2,\ln3$ respectively. The script scales by $2^{192}$ and rounds each of 96 terms downward to an integer. The remaining scaled tail is below one, so adding 97 gives a strict upper bound. To bracket $\ln(1+v)$ for $v>0$ use $v-v^2/2$ and $v-v^2/2+v^3/3$. All numerical comparisons in the certificate use integers. This is separate from the Lean verification in Comparison §3.
