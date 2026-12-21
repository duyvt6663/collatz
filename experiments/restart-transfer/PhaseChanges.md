# Rare changes of the integer lifts in the parity Fourier test

**Written proof for independent review.** We prove an inverse power of arbitrary order at **every** length. The estimate is for individual frequencies and includes an absolute error summed over histories. Summing it over a polynomial range of frequencies is legitimate. Summing that bound over an exponential range would lose the gain.

The main steps are a comparison of two earlier odd counts on **one fixed word** (§§2–3) and a simultaneous application of the several-place Subspace Theorem (§4). The comparison uses the last occurrence of an integer value. This allows repeated visits and works on either side of the critical drift, including zero drift. [Lean](Relaunch/PhaseChanges.lean) checks the finite inequalities in §2. The counting, probability and Subspace Theorem arguments are on paper.

## 1. Setup and result

Use $T(2x)=x$, $T(2x+1)=3x+2$. For a binary parity word of length $n$, put $K_i=\sum_{j<i}w_j$ with indices starting at zero. Its unique input residue in $[0,2^n)$ is
$$
 X=\left[-\sum_{i<n} w_i2^i3^{-K_i-1}\right]_{2^n}.
$$
This follows by iterating the affine expression and reducing modulo $2^n$ or by the binary lifting proof in [ParityExtension](ParityExtension.md). Square brackets denote the least nonnegative residue, division by odd numbers is modular, and logs are binary. Write $e(t)=\exp(2\pi\mathrm i t)$.

Fix $0<\eta<1$, $0<d<1/2$, $M,C>0$ and an integer $D\ge0$. Leave an interval of **even** length $m=b-a\ge\eta n$ free, at positions $a,\ldots,b-1$. All other letters are fixed arbitrarily. In the free interval use independent letters with common odd probability $\rho\in[d,1-d]$. Reveal the count in each of its consecutive pairs, starting at $a$. Denote all this revealed data by $g$.

The remaining random variables are independent fair orders of the mixed pairs. Given $g$ we allow a test $F$ which is a product of real factors of absolute value at most one in those variables. Join two variables if some factor uses both. Require maximum degree at most $D$. Factors and graph can be chosen after seeing $g$. Examples include all restrictions on individual partial counts, any product of parity signs, arbitrary bounded functions of $g$ alone and products of local tests of fixed width.

There exists $c=c(\eta,d,D,M)>0$ such that for every nonzero integer $v$, $u=\nu_3(v)$, and positive odd integer $q=q_0 3^z$ with $3\nmid q_0$, under
$$
 |v|/3^u\le 2^{m-\eta n},\qquad q_0\le 2^{cn},\qquad
 0\le z\le Cn,\qquad u\le (C+2)n,                                    \tag{1}
$$
and **either** of the following two conditions, writing $\alpha=\log 3$,
$$
 \begin{aligned}
  &u\le K_a+z+d\eta n/64,\quad\text{or}\\
  &\rho\le1/\alpha,\qquad
    \log(|v|/q)\ge n-a+\alpha K_a+d\eta n ,
 \end{aligned}                                                       \tag{1a}
$$
we have
$$
 \boxed{\displaystyle
 \sum_g\Pr(g)\sup_F\left|
  \mathbb E\left[F\,e\left(\frac{v[q^{-1}X]_{2^n}}{2^n}\right)
                   \,\middle|\,g\right]\right|\ll_{\eta,d,D,M,C} n^{-M}.} \tag{2}
$$
The choices $q,v$ here are made **before** the sum. One can also fix the count in the free interval with density in $[d,1-d]$ and use the uniform law there, reducing $c$ if necessary. Use the independent law at that density and pay at most $m+1$ to condition on a mode. The count is already determined by $g$.

For fixed polynomial $q,v$ and any fixed positive free fraction, (1) holds for large $n$ after reducing $\eta$. This is how we will remove exceptional lengths from the interval comparison when we allow a fixed positive fraction of paired positions. With the entire word free, frequencies prime to three are permitted up to $2^{(1-\eta)n}$, including even frequencies. At powers of three the location of $u$ matters. The two alternatives in (1a) will leave just a strip around a particular line in the application.

### Previous inputs and scope

* [N2710](https://research-crafter.com/p/collatz/map?step=N2710) gives an upper on the sum of absolute coefficients in a smaller exponential range. It uses pair changes and **separates different frequencies** on one word. That estimate remains useful for very short intervals. Here we need decay at one prescribed frequency, including when it is small.
* [N5857](ParityComparison.md) obtains the two-sided count while revealing all but logarithmically many first letters, with a sparse exception in the length. The tradeoff in (2) concerns the length of the free part. [W2915](https://research-crafter.com/p/collatz/docs/W2915) compares different ternary powers on reversed words and counts sparse carries under a strict bias condition. Our two paths use the same internal letters, with possibly different earlier counts. Their change dates are part of the comparison.
* The use of a last return and a fresh binomial cost has a precedent in [N3169 §§3–5](https://research-crafter.com/p/collatz/map?step=N3169) for the ternary joint problem. Here we compare two earlier counts on a common dyadic inverse word via (5), then count the possible scales of later changes. [W2830](https://research-crafter.com/p/collatz/docs/W2830) and [W2949](https://research-crafter.com/p/collatz/docs/W2949) give stronger rates in their respective ternary and signed primitive settings. The purpose here is to allow the revealed data, real factors and biases in (2), including the critical slope used for heights.
* The method of eliminating possible rational dependencies in §4 is related to [N536](https://research-crafter.com/p/collatz/map?step=N536). We give the argument for our integer differences in full. No computed Fourier norm bound or hypothesis on eventual Collatz outcomes enters (2).

## 2. Two paths completing the same change

Use frequency $f=2v$ for the arithmetic below. At a pair boundary $i$, including the right endpoint of a group of pairs, put
$$
 h_i=n-i,\quad p_i=K_i+1,\qquad
 z_i\equiv f q^{-1}3^{-p_i}\pmod {2^{h_i}},\quad
       -2^{h_i}/2\le z_i<2^{h_i}/2,\quad
 A_i=q3^{p_i}z_i .                                                  \tag{3}
$$
At $i=n$ take $z_n=0$. The integer $A_i$ is the unique value with
$$
 A_i\equiv f\pmod {2^{h_i}},\qquad q3^{p_i}\mid A_i,\qquad
             -q3^{p_i}2^{h_i}\le 2A_i<q3^{p_i}2^{h_i}.              \tag{4}
$$
This uses only that $q$ is odd. If $A_i$ is also divisible by $q3^{p_i+\ell}$ with $\ell\ge0$, it is the value for the count increased by $\ell$ at the same position, by uniqueness and the larger size allowance.

Fix the letters on a group of pairs. Write $s_i$ for the count within the group before boundary $i$. Compare different possible counts $k$ before the group, using $p_i=k+s_i+1$ and the same $q,f$. A change is indexed by its **destination** $i+2$ if $A_{i+2}\ne A_i$.

**Lemma.** On two such paths, suppose $A$ occurs at respective boundaries $t,t'$ and the same $B\ne A$ occurs on each at most $w$ dates later, at possibly different delays. Then
$$
             |t-t'|\le3w,\qquad |k-k'|\le5w .                       \tag{5}
$$

Indeed set $R=|A-B|>0$, $h=n-t$ and $p=k+s_t+1$ on the first path and use primes on the second. On each path (4) gives
$$
      2^h\mid 2^wR,\qquad q3^p\mid R,\qquad R\le q3^{p+w}2^h.
$$
The upper uses the sum of the two half-widths, since after at most $w$ dates the count increases by at most $w$ and the remaining length decreases. By coprimality,
$$
                  q3^{p'}2^h\le 2^w R .
$$
Use the upper from the second path to obtain $2^h\le 2^{h'}6^w$, and from the first to obtain $3^{p'}\le3^p6^w$. Swap the paths. Thus $|h-h'|\le3w$ and $|p-p'|\le2w$. Finally $|s_t-s_{t'}|\le|t-t'|$. This proves (5), including the case where a delay is smaller because the group has ended.

## 3. How many earlier counts allow few changes?

Use a group of consecutive pairs of total length at least a fixed positive multiple of $n$ and disjoint left and right end intervals each of length at least a fixed positive multiple of $n$. Take all endpoints on pair boundaries. Assume the internal word is regular in this elementary sense,
$$
 s_j-s_i\ge (d/2)(j-i)\quad\text{if }j-i\ge n^{1/20}
                  \text{ within the group}.                          \tag{6}
$$
It suffices to impose this at pair boundaries. Consider $k$ in any interval of nonnegative integers of diameter at most $2n^{2/3}$. For some $\kappa=\kappa(d)>0$ and all sufficiently large $n$, there are at most $O(n^{1/4})$ counts $k$ satisfying both conditions below.

1. There are at most $\kappa\log n$ changes in the group.
2. There is **no** boundary in the left end interval having the same value $A_i$ as a boundary in the right end interval.

The onset can depend on the fixed interval fractions. The bound is uniform in $f,q$ with $q$ odd.

### Common endpoints and a change that lasts

If the set is nonempty, choose its **least** count $k_0$. In each end interval this path has a constant stretch of length $\gg n/(1+\log n)$. At its beginning, the integer is divisible by the power of three required at its end, together with the factor $q$. By (6) the count increase there exceeds $2n^{2/3}$ for large $n$. By (4), at the beginning of the stretch **every** count in the set gives that same integer. Thus we have common boundaries $l<r$ with common values $A,C$ respectively and $A\ne C$ by condition 2.

For each $k$ let $t_k$ be the **last** boundary in $[l,r]$ with value $A$. It exists and is strictly before $r$. Every later boundary through $r$ has a value different from $A$, even if there were many earlier returns.

### Separation at a scale

For two different counts in the set put
$$
 L=\max(|k-k'|,|t_k-t_{k'}|),\qquad
 w=2\lfloor L/32\rfloor,\qquad B=16+16/d .
$$
We claim that whenever $L\ge n^{1/16}$, at least one of the two paths has a change at a destination $j\le r$ with
$$
                 L/32\le j-t_k\le B L                               \tag{7}
$$
or the counterpart for $k'$. For large $n$, $L/32\le w\le L/16$. If (7) fails for both, each value is constant from $\min(r,t_k+w)$ up to $r$ or distance $BL$ from $t_k$, whichever comes first, and likewise for $k'$.

These constants must agree. Put $i=\min(r,\max(t_k,t_{k'})+w)$ and $z=2\lceil 2L/d\rceil$. Both paths are constant from their indicated starting boundaries through $\min(r,i+z)$, since $L+w+z<BL$ for large $n$. If this reaches $r$, use the common value there. Otherwise (6) gives $s_{i+z}-s_i\ge L$. At $i$ the path with the smaller count thus holds a value divisible by the factor needed by the larger one. Apply (4). The common value is different from $A$ by the last-occurrence choice. Both paths reached it within $w$ dates of their own $t_k$. Now (5) gives $L\le5w<L$, a contradiction. This proves (7).

### Counting the scales

Put $s_0=\lceil(\log n)/16\rceil$. To each $k$ assign the set of integers $s_0\le s\le\lfloor\log n\rfloor$ for which some change after $t_k$ through $r$ occurs at a distance in
$$
                           [2^s/32,\ 2^{s+1} B].
$$
Each change supplies at most $C_d$ indices for a fixed constant. The assigned sets therefore have size at most $C_d\kappa\log n$. By (7), for any pair with $L\ge 2^{s_0}$, the integer $\lfloor\log L\rfloor$ belongs to at least one of the two sets.

Group counts having the same assigned set $S$. The points $(k,t_k)$ in such a group fit in at most $4^{|S|}$ squares of diameter strictly less than $2^{s_0}$ in the maximum metric. Indeed if the current diameter has binary index $s\ge s_0$, it is attained by a pair and $s\in S$. Split each coordinate range in half. Each of the four resulting diameters is less than $2^s$, removing that index. Repeat. Each final square contains at most $1+2^{s_0}$ different integer counts.

Choose $0<\theta<1/2$ with $H_2(\theta)+2\theta<1/8$, where $H_2$ is binary entropy, and take $C_d\kappa<\theta$. Among $\lfloor\log n\rfloor+1$ possible indices, the number of sets is at most $2^{(\lfloor\log n\rfloor+1)H_2(\theta)}$ by the elementary binomial bound. Multiplying by $4^{|S|}$ and the maximum number per square gives $O(n^{1/4})$, as claimed.

## 4. Equal values across intervals cannot cover most positions

Suppose (1) holds and $f=2v$. For a fixed integer $J\ge1$, assume $q_0\le2^{\eta n/(16J)}$. For all sufficiently large $n$ there cannot be $1\le s\le J$ disjoint intervals of pair boundaries
$$
          a\le l_1<r_1<l_2<r_2<\cdots<l_s<r_s\le b
$$
with
$$
 A_{l_j}=A_{r_j}=Y_j,\qquad
             m-\sum_{j=1}^s(r_j-l_j)\le \eta n/2 ,                   \tag{8}
$$
provided either $K_{l_1}+z\ge u+d\eta n/64$ or $\max_j |Y_j|\le |f|2^{-d\eta n/4}$. These are the two ways we prevent the frequency from being a fixed rational combination of lift differences. No equality at intermediate boundaries is required.

We use [Schlickewei's Subspace Theorem in Bilu, Theorem 2.3](https://smf.emath.fr/sites/default/files/2024-10/AST317__sample.pdf#page=5). For any fixed dimension and independent rational linear forms at each of the places $\infty,2,3$, integer vectors for which the product of all the corresponding absolute values is bounded above by a fixed negative power of their maximum norm are confined to a finite union of proper rational subspaces. One may slightly decrease the exponent to make the inequality strict for large norms.

Put $Y_{s+1}=0$, $l_{s+1}=n$ and $Z_j=Y_j-Y_{j+1}$. For $j<s$, let $g_j=l_{j+1}-r_j$. From (4),
$$
 \begin{aligned}
 2^{n-l_{j+1}}&\mid Z_j,\qquad q3^{K_{r_j}+1}\mid Z_j,\\
 |Z_j|&\le q3^{K_{r_j}+1}2^{n-r_j}(3/2)^{g_j},\\
 |Z_j|_\infty |Z_j|_2 |Z_j|_3 &\le q_0 3^{g_j}.
 \end{aligned}                                                      \tag{9}
$$
Use the size at $r_j$ for $Y_j$ and at $l_{j+1}$ for $Y_{j+1}$, where the odd count has increased by at most $g_j$. For $j=s$ the product is at most $q_0 2^{n-r_s}$, using $Y_s$ at $r_s$. These bounds allow a difference to be zero.

Here are details preventing a dependence among the differences from invalidating the theorem. If (8) occurs infinitely often as $n$ tends to infinity, take $s$ fixed and pass to a rational subspace of **minimal dimension** containing infinitely many of the vectors
$$
                              (f,Z_1,\ldots,Z_s).
$$
On that subspace, $f$ is independent of the span of the $Z_j$ as rational coordinate forms. Indeed any fixed rational expression for $f$ in the $Z_j$ is impossible. In the first case clear denominators and use $\nu_3(f)=u$, since every $Z_j$ is divisible by $3^{u+\lfloor d\eta n/64\rfloor}$. In the second case the right side would be $o(|f|)$. Choose a basis among the $Z_j$ for their span. The selected coordinates together with $f$ identify the subspace with a rational coordinate space. The other differences, including their sum with the selected ones, are fixed rational forms in those selected **difference** coordinates.

At infinity and three use the coordinate forms on this space. At two replace $f$ by $f-\sum_j Z_j=f-Y_1$, keeping the selected difference coordinates. These forms are independent and $|f-Y_1|_2\le 2^{-(n-l_1)}$. By (9) and the bound for the last difference, their product over the three places is at most
$$
 \begin{aligned}
 (|f|/3^u) 2^{-(n-l_1)} q_0^s 2^{n-r_s}
                      3^{\sum_{j<s}g_j}
 &\le 2^{1-\eta n+\eta n/16+(l_1-a)+(b-r_s)+(\log 3)\sum_{j<s}g_j}\\
 &\le 2^{1-\eta n(1-1/16-(\log 3)/2)} .
 \end{aligned}                                                       \tag{10}
$$
The upper factors for unselected coordinates are at least one, so we can include them in this upper. The last exponent has a strictly negative linear coefficient. All coordinates have $O(n)$ bits by (1) and (3). The norms tend to infinity. If some difference is nonzero, in the first case a nonzero selected difference has growing ternary divisibility. In the second case a nonzero integer $Y_j$ forces $|f|\ge 2^{d\eta n/4}$. If all differences vanish, $f$ is a nonzero multiple of $2^{n-l_1}$, with $n-l_1\gg n$ by (8). Thus (10) is bounded by a fixed negative power of the norm. The Subspace Theorem now gives a smaller rational subspace containing infinitely many of the vectors, a contradiction. In dimension one the product formula for a nonzero integer already gives the contradiction. This proves the uniform assertion (8), with ineffective onset.

## 5. Many marked pairs with high probability

For the paired part of the word put $y_i=z_i/2^{n-i}$. Mark a pair start $i$ when $|y_i|\ge1/16$. Write $U$ for the number of marks. For the count $e_i=K_{i+2}-K_i$ in that pair we have
$$
            3^{e_i}y_{i+2}-4y_i\in\mathbb Z.
$$
Indeed reduce the residue at $i$ modulo $2^{n-i-2}$ and compare with that at $i+2$. If both ends are unmarked, the absolute value is less than $13/16$, so this integer is zero and $A_{i+2}=A_i$. Including a possible mark at $b$ there are at most $2(U+1)$ changes in the paired part.

For any fixed $P,L>0$ we claim that with $c$ sufficiently small in (1),
$$
                         \Pr(U\le L\log n)\ll n^{-P}.                \tag{11}
$$
All the constants here can depend on $\eta,d,P,L$. We specify the order of choice and the use of fresh randomness.

Ignore an initial strip of length $\eta n/8+O(1)$ of the free interval. Divide the remainder into a fixed large number $J$ of consecutive pieces of almost equal size. From the beginning of **each** piece set aside a buffer of length $\eta n/(64J)+O(1)$. The remaining group is the one used in §3. Take both of its end intervals of length $\eta n/(64J)+O(1)$. Round throughout to pair boundaries. These intervals fit since $m\ge\eta n$.

Except for a probability smaller than any prescribed inverse power, all groups satisfy (6), the initial strip has at least $d\eta n/16$ ones, and each buffer count is within $n^{2/3}$ of its mean. Also impose $K_i-K_a\le\rho(i-a)+d\eta n/8$ for $a\le i\le b$. These follow from the elementary binomial exponential tails, with at most $O(n^2)$ intervals. For example for $r$ independent letters the probability of a deviation of size $t$ in their sum is at most $2\exp(-2t^2/r)$.

Call a group sparse if it has at most $\kappa\log n$ changes. Say it has a match if there are equal values, one in each end interval. On the indicated regular event, if $U\le L\log n$, at most $C_L=\lceil(2L+3)/\kappa\rceil$ groups fail to be sparse.

* Choose an integer $K>4P+4$. Take $J$ so large that $2(C_L+K)/J<\eta/8$, then take $c\le\eta/(16J)$.
* At least $K$ groups must be sparse **without** a match. Otherwise we could take matches in all but at most $C_L+K$ groups. Their intervals would leave at most
$$
       \eta n/8+3\eta n/64+2(C_L+K)n/J+O(J)<\eta n/2
$$
of the free part uncovered. Under the first alternative in (1a), the initial strip gives $K_{l_1}+z\ge u+d\eta n/64$. Under the second, (4) and the upper count constraint give $|A_i|\le q3^{K_a+1+d\eta n/8}2^{n-a}$ throughout, since $\alpha\rho\le1$. Thus $|A_i|\le |f|2^{-d\eta n/4}$ for large $n$. In either case we contradict §4.
* In a single piece condition on the entire past **before its buffer**. Reveal the internal group word first. For a regular group, §3 bounds by $O(n^{1/4})$ the possible earlier counts, within the allowed buffer range, producing sparsity without a match. Only the total count of the buffer matters for the lifts. Its largest atom is $O(n^{-1/2})$ by the binomial formula and Stirling, uniformly in $\rho$. Thus the conditional probability of this event together with the two local regularity conditions is $O(n^{-1/4})$. There is no conditioning here on the eventual regularity of the entire word.
* On any prescribed $K$ pieces the joint upper is $O(n^{-K/4})$ by successive conditioning. Sum over the fixed number of choices. Restoring the small probability of a regularity failure proves (11).

## 6. From marks to coefficients

A mark at $i$ is predictable before exposing the count in that pair. Let $J_1$ count the marks on mixed pairs. In the original independent law their conditional mixing probability is $2\rho(1-\rho)\ge 2d(1-d)$ at every marked position.

Conditional on $g$, the phase is additive in the remaining choices. An orientation swap changes the argument of $e$ in (2) by
$$
                \pm\frac{[vq^{-1}3^{-p_i}]_{2^{n-i}}}{2^{n-i}}
                \pmod 1.
$$
Twice this difference has distance $|y_i|$ from an integer. In particular at each marked mixed pair the difference is at distance at least $1/32$ from every multiple of $1/2$.

For any allowed test choose an independent set of at least $J_1/(D+1)$ marked mixed variables in its graph, by greedy deletion. Condition on all other orientations. The remaining test now factors into individual real functions bounded by one, times a constant of magnitude at most one. If a change of phase is $x$, the maximum of $|a+b e(x)|/2$ over $a,b\in[-1,1]$ is $\max(|\cos\pi x|,|\sin\pi x|)$ by convexity at the four corners. This is at most $\cos(\pi/32)$ on these variables. This argument would not apply to arbitrary complex factors.

The supremum in (2) is therefore bounded by $\xi^{J_1}$ with $\xi=(\cos(\pi/32))^{1/(D+1)}<1$. For $\theta=1-2d(1-d)(1-\xi)<1$, iterating the predictable bound gives $\mathbb E[\xi^{J_1}\theta^{-U}]\le1$. Split the expectation at $L\log n$ marks, choosing $L$ so that $\theta^{L\log n}\le n^{-M-1}$ and using (11) with $P=M+1$. This proves (2).

## 7. Verification boundary

[The Lean file](Relaunch/PhaseChanges.lean) checks uniqueness and extension of the lift, both divisibilities and the size estimate for a change, the combined bounds and (5). [The arithmetic replay](check_phase_changes.py) independently checks 97,218 pairs of changes and 20,027 lift differences in (9). The replay includes 354 temporary returns, 23,702 comparisons of separated scales and 62,208 conditional sign tests. The sign tests use floating point, and the lift comparisons use integers. These checks do not certify an onset in (8). The use of the Subspace Theorem and the remaining estimates are written arguments.

[UniformIntervals](UniformIntervals.md) gives consequences at signed tests and actual inputs. [UniformLoss](UniformLoss.md) applies them to the age comparison for the Collatz loss rows.
