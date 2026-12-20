# A second suffix lowers the record test's query exponent to 0.1357

**Written argument for review.** Use the shortcut map, inverse maxima $V_n$, and record score $K_n(x)/n+\eta H_n$ from [Suffix records](Suffix-records.md), with $\eta=10^{-7}$. The following list can replace $C_n$ in both (1) and (2) of that note, including the version comparing different dates. The number of generated words and the number of distinct inverse targets are both $O(2^{0.1357n})$. The earlier rule used $O(2^{0.157924n})$.

The change in the rule matters. For some profiles the construction first recovers an intermediate state by a suffix congruence, then applies fewer than $0.31n$ forward steps. Every such state exceeds $2^{0.17n}/(3n)$. Neither the original rule nor this one estimates the cost of an inverse query. Unrestricted forward enumeration from small seeds can use far fewer targets.

## 1. The list

For each fixed $n$ put $s_i=\lfloor\log_3(2^i/n)\rfloor$ and $h=0.13569$. Say a pair $(d,r)$ is affordable if $1\le r\le d$ and $\binom dr\le 2^{hn}$. This comparison uses only integers by raising to the power $100000$.

For an affordable pair enumerate all length-$d$ words with $r$ ones starting with one. Each emits the unique $v\in[1,3^r]$ with $2^d v\equiv F_w\bmod 3^r$, where $F_w$ is the affine offset in the first note.

Start with 1. For each $1\le j\le 0.37n$ use the following rules.

1. For each affordable $(j,r)$ include every emitted value.
2. If $0.17n<j<0.31n$, put $m=n-j$ and $r'=s_n-s_m$. For each $1\le d\le m$ with $(d,r')$ affordable, take the emitted values $v$ satisfying $3nv>2^j$. Include $T^jv$.

Discard targets above $3^n$ and remove duplicates. There are $O(n^2)$ pairs counted with repetitions, and each word requires only polynomial work on $O(n)$-bit integers. Thus even with sorting, list generation takes $O(2^{0.1357n})$ bit operations. This is an asymptotic bound.

## 2. Covering all sufficiently late records

Write $y_i=T^i x$, $k_i=K_i(x)$, $p=\log_3 2$, $\pi=0.63092$, $P=0.630931$ and $K=k_n/n+2\eta$. Assume $n$ is a strict record and the corrected height $2^ny_n/3^{k_n}\le n$. Along an escaping trajectory this height condition holds eventually by the first note. The record condition gives, for $n/3\le i\le n$,

$$
 k_i/i\le k_n/n+\eta(H_n-H_i)\le K .
$$

For sufficiently large $n$, $s_i\ge\pi i$ on this range because $p>\pi$. Also $p+2\eta<P$.

As before $k_n\ge s_n$, with equality requiring $y_n=1$. Otherwise let $m$ be the date of the $(k_n-s_n)$-th last odd input, so $k_m=s_n$. Put $j=n-m$, $z=j/n$, $r=k_n-s_n$. Then $m\ge s_n\ge\pi n$ and

$$
 z\le\lambda=1-\pi/K,\qquad r/n\ge K-P,\qquad \lambda<0.37 .
$$

The length-$j$ suffix emits $y_n$ since $y_n\le3^r$. We are done if $(j,r)$ is affordable. Otherwise we show below that $0.17<z<0.31$. Now $r'=s_n-s_m\ge\pi j-1>0$. Let $\ell$ be the date of the $r'$-th last odd input before $m$. Then $k_\ell=s_m$, $\ell\ge\pi m\ge\pi^2n>n/3$, and $d=m-\ell\le\lambda m$. Corrected height increases with time and begins at $x\ge1$, so

$$
 \frac{2^j}{3n}<\frac{3^{s_n}}{2^m}
 \le y_m\le\frac{n3^{s_n}}{2^m}\le3^{s_n-s_m}.
$$

Thus the length-$d$ suffix emits $y_m$. It remains to prove affordability.

## 3. Two entropy bounds

Use the binary entropy bound $\log_2\binom dr\le dH_2(r/d)$. Upper tangents give $H_2(u)\le a-bu$ on $[0,1]$ with the following outward rounding.

| Tangency point | $a$ | $b$ |
| --- | --- | --- |
| 0.76 | 2.0589 | 1.6629 |
| 0.915 | 3.5564 | 3.4282 |
| 0.8568 | 2.804 | 2.5809 |
| 0.7898 | 2.2502 | 1.9097 |

Since $K\ge\pi/(1-z)$, the first cost divided by $n$ is at most $az-b(\pi/(1-z)-P)$. For row one this function increases up to $0.17$ and is below $h$ there. For row two it decreases from $0.31$ onward and is below $h$ there. These give the promised restriction on $z$ whenever the first pair is unaffordable.

Call the last two pairs $(A,B)$ and $(C,D)$. The two normalized costs are bounded respectively by

$$
 A z-B(K-P),\qquad C\lambda(1-z)-D\pi z + D/n .
$$

Omitting $D/n$ for the moment, the smaller line is bounded above by the value at their intersection. This value is

$$
 \frac{AC\lambda-B(K-P)(C\lambda+D\pi)}{A+C\lambda+D\pi}<0.13568.
$$

Indeed with $M=C+D\pi$ and $h_0=0.13568$, clearing the positive denominator and multiplying by $K$ leaves

$$
 BM K^2+[h_0(A+M)-AC-B(MP+C\pi)]K
 +C\pi(A+BP-h_0)>0 .
$$

The leading coefficient is positive and the discriminant is below $-0.00029$. The gap to $h$ absorbs $D/n$ for all sufficiently large $n$. The companion script checks these numerical inequalities by exact arithmetic.

Consequently every sufficiently late height-qualified record is included. The lower density and logarithmic recovery arguments in [Suffix records](Suffix-records.md) apply unchanged. Vanishing of the selected mass remains open.
