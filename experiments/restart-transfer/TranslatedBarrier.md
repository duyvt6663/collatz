# Removing late mergers under the critical parity barrier

**Elementary counting argument for review.** This records the estimate needed in [CriticalFloor](CriticalFloor.md). It follows [N139](https://research-crafter.com/p/collatz/map?step=N139), [N3663](https://research-crafter.com/p/collatz/map?step=N3663) and [N3760 §1](https://research-crafter.com/p/collatz/map?step=N3760). We give details to specify the uniformity in the two barrier levels. In the critical case one unequal-count run alone suffices for the probability bound. The calculation does not assume any stochastic behavior of the integer trajectories.

Use $T(2x)=x$, $T(2x+1)=3x+2$, $\alpha=\log_2 3$, $\rho=1/\alpha$, $p_*=H_2(\rho)$ for binary entropy. Write $K_i(y)$ for the number of odd inputs in the first $i$ shortcut steps and
$$
 D_i(y)=i-\alpha K_i(y),\qquad B_b=\frac{2^{p_* b}}{(1+b)^{3/2}}.
$$
Logs without a base in the barrier and size bounds are base two.

## 1. A uniform deletion estimate

Fix $D\ge1$. In $2^b\le y<2^{b+1}$ require
$$
 D_i(y)\le r+2+D\log(1+\min(i,b-i))\qquad(0\le i\le b),             \tag{1}
$$
where $r\ge0$ is an integer. There are at most $O_D(2^{O_D(r)}B_b)$ such integers. One can delete at most $O_D(2^{-2r}B_b)$ of them so the following holds. If two remaining starts first have the same integer at the same date $n\le 2b$, and both satisfy
$$
             D_i\le r+2+D\log(1+i)\qquad(0\le i<n),                 \tag{2}
$$
then $n\le M_r=\lceil C_D(1+r)^3\rceil$. The deletion is made once, before choosing the common state or the date. No restriction on future repeats is needed.

## 2. Counting completions

The parity word of length $b$ permutes the $2^b$ residues. Indeed adding $2^i$ to a start preserves the first $i$ parities and changes its state at $i$ by the odd integer $3^{K_i}$. This proves the assertion by induction. Use auxiliary independent Bernoulli letters of parameter $\rho$ and denote their word probabilities by $P$. For a specified prefix $u$ of length $m\le b/2$, the number of completions passing (1) is at most
$$
             C_D\,2^{C_D r}(1+m)^{C_D}\, B_b P(u).                   \tag{3}
$$

Here are the barrier details. The centered walk of a letter minus its mean, or its negative, survives above $-a-C\log(1+j)$ through $N$ with probability $O_C((1+a)/\sqrt{1+N})$ for $a\ge0$. First use a constant barrier $-a$. Stop upon crossing below $-a$, reaching $\sqrt N$, or reaching time $N$. The stopped variable has mean zero and second moment at most $(a+1)(\sqrt N+1)$ by its two endpoint bounds. The second moment equals the single-step variance times the expected stopped time. Markov on time and the stopped mean for upper exit give the constant-barrier claim. For the moving depth $g(j)=a+C\log(1+j)$ let $\tau$ be the first violation. The constant bound with depth $g(j)$ shows $\mathbb E g(\tau\wedge N)=O_C(1+a)$ by summing the increments of $g$. At $l=\lfloor N/2\rfloor$ the expected displacement multiplied by survival is at most $\mathbb E g(\tau\wedge l)+1$ by the stopped mean. On the rest apply the constant bound at depth $g(N)$ from this displacement. The extra numerator $(1+g(N))\Pr(\tau>l)$ is $O_C(1+a)$, by the trivial bound for $a\ge\log(1+N)$ and the previous constant estimate otherwise. This proves the moving bound.

Given the prefix and the final displacement $s=K_b-\rho b$, split the remaining letters into three parts as equal as possible. The first and reversed last parts must survive moving barriers of initial depths at most $O_D(1+r+m+|s|)$. This follows from (1) using $1+m+j\le(1+m)(1+j)$ at the first end. Read the last part with negated increments. Given these parts, the middle must attain one value, at probability $O((1+b)^{-1/2})$ by the maximum binomial atom. Independence bounds the conditional probability of passing and ending at $s$ by $O_D((1+r+m+|s|)^2(1+b)^{-3/2})$. Each full word has probability $2^{-p_*b+\lambda s}$ with $\lambda=\log_2(\rho/(1-\rho))>0$. Sum the inverse weights for $s\ge-\rho(r+2)$ to obtain (3). The case $m=0$ gives the first part of §1.

## 3. The cost of keeping a translated pair apart

Fix an integer $h>0$. A prefix $u$ of length $m$ at $y$ determines the prefix $u'$ at $y+h$. Call $u$ live if some positive integer representative gives different states at $m$. We claim
$$
 \sum_{u\ {\rm live}}\sqrt{P(u)P(u')}\ll\exp(-c m^{1/3})
 \quad\text{if }\log_2(1+h)\le m^{2/3}.                             \tag{4}
$$
Here $c>0$ is an absolute constant. Before revealing the next bit the earlier bits decide whether the two next parities agree, by the same odd-slope rule. Generate the first word using conditional probability $\rho$ of an odd bit at agreements and $1/2$ at disagreements. Denote its law by $Q$. The weight in (4) equals $Q(u)\,[2\sqrt{\rho(1-\rho)}]^{M}$ where $M$ counts disagreements. We may discard $M>\eta m^{1/3}$ at the claimed cost for any small fixed $\eta>0$.

**Unequal counts.** If the two odd counts at $i$ differ, the chance under $Q$, given the prefix, of $l$ agreements starting at $i$ is at most
$$
                       \rho^{(l-2-\lfloor\log_2 m\rfloor)_+}.
$$
Indeed write the input as $y_0+2^i z$. The two states are affine in $z$ with slopes $3^{k_0},3^{k_1}$, where the $k_j$ are the current counts. Equality of the next $l$ parities requires equality of states modulo $2^l$. Factoring the difference of powers by successive squaring gives
$v_2(3^{k_1}-3^{k_0})\le2+\lfloor\log_2 m\rfloor$.
Thus the indicated many next low bits of $z$ are forced, unless impossible. Those bits specify as many next parity bits of $y$ by odd slope, each costing at most $\rho$. A union bound over starting indices excludes runs of length $\lceil m^{2/3}\rceil$ at cost $O(\exp(-c m^{2/3}))$.

**Equal counts.** Put $R=m^{2/3}$. Under $Q$ the centered partial sums of the first word about their conditional means exceed $R$ in absolute value with probability $O(\exp(-c m^{1/3}))$ by the bounded-increment martingale inequality. Outside that event and the discarded mismatch set, both paths satisfy $|D_i|\le C R$ through $m$, with $C$ independent of $0<\eta\le1$. Use the exact formula
$$
        T^i y=2^{-D_i(y)}(y+F_i(y)),\qquad
        F_i(y)=\tfrac13\sum_{k<i,\ T^ky\ {\rm odd}}2^{D_k(y)}.        \tag{5}
$$
At equal counts the outside factors agree, so the absolute difference of states is at most $2^{CR}(h+2m\,2^{CR})$. Take a representative witnessing liveness. The difference cannot be zero at any earlier date. Hence a further run of $l$ agreements requires a nonzero difference divisible by $2^l$, giving $l\le C' R$ for an absolute $C'$.

There are at most $1+M$ maximal agreement runs in total. With the two run bounds they cannot cover $m-M$ positions for large $m$ and sufficiently small fixed $\eta$. This proves (4), enlarging constants for bounded lengths.

## 4. From prefixes to actual deletions

Count pairs $y,y+h$ passing (1) and still apart at $m\le b/2$. For each prefix the number is at most the smaller of the two completion bounds (3), hence at most their geometric mean. By (4) the sum is
$$
             \ll_D 2^{C_D r}(1+m)^{C_D} B_b\exp(-c m^{1/3}).        \tag{6}
$$
Suppose now that a first meeting occurs with $M_r<n\le2b$ and (2). Formula (5) gives offsets $F_n\ll_D 2^r(1+n)^{D+1}$ on both paths. They are $o(2^b)$ uniformly for such $n,r$ as $b$ grows, since $r\le(2b/C_D)^{1/3}$. Thus the ratio of the two positive quantities $y+F_n(y)$ and $y+h+F_n(y+h)$ lies strictly between $1/3$ and $3$. At a meeting it is an integer power of three, so both counts agree and $h\ll_D 2^r(1+n)^{D+1}$. Take $m=\lfloor n/4\rfloor$. For a large enough constant in $M_r$ the shift condition in (4) holds for all these $h$. Sum (6) over these shifts and over $n>M_r$. The stretched exponential pays for all polynomial factors and for $2^{O_D(r)}$, leaving $O_D(2^{-2r} B_b)$ by increasing that constant once more. Delete both endpoints of these pairs. This completes §1.

The [finite check](check_translated_barrier.py) enumerates whole binary periods, including the differing-count congruence and the exact geometric weights. It provides no numerical value for the asymptotic constants.
