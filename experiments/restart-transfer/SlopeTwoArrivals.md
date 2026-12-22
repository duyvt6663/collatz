# A growing list of gaps and actual arrivals at 4

**Conditional follow-up to [SlopeTwo](SlopeTwo.md).** Use its project inputs, including the proof of [W3188 §§2–6](https://research-crafter.com/p/collatz/docs/W3188), and the ordinary-density calculation in [N2673 §4](https://research-crafter.com/p/collatz/map?step=N2673). The order of limits in the integer application is first the source cutoff to infinity, then $d\downarrow0$.

## 1. Keeping an opening

Read gaps in inverse order, from the target. Let $Z_{2-d}^P(v)$ be the N2673 limiting mass with its first $q$ inverse gaps equal to $P$. For an opening of any fixed length define

$$
 A^P(v)=\lim_{j\to\infty}
 \int 1_P 1_{U_j^0}(1+X_j)\,dM
$$

with the **unnormalized** reference measure in SlopeTwo. These are the finite projections of a measure $\mathcal A_v$ of total mass $A(v)$, supported on paths with $T_i\ge 2i$ through every date. For some fixed $\eta>0$, uniformly over every root and $0\le q\le d^{-1/8}$,

$$
 \boxed{\quad
 \sum_{|P|=q}\left| Z_{2-d}^P(v)-
       (d-\kappa d^{3/2}) A^P(v)\right|\ll d^{3/2+\eta}.
 \quad}                                                           \tag{1}
$$

In particular the normalized probabilities differ in total variation by $O(d^{1/2+\eta})$ on units. This is an absolute error summed over the whole list. It need not be small relative to an individual rare opening.

Here are details of the extension, since summing a separate uniform error per prefix would fail. Test with an arbitrary real $f$ of modulus at most one on the first $q$ gaps. All error constants below are independent of $f$.

1. In W3188 §2 the convergence of the opening moment with error $O(j^{-1/10})$ allows this factor whenever $q\le j$. In the comparison on a block starting at $j$, $f$ is already fixed by the first $j$ gaps. The independent centered displacement integrates to zero against it. The error on a lost path is still charged to the same **unsigned** loss and the buffer to unsigned survival. The same summation therefore gives a uniform Cauchy bound even for these tests. This is convergence in the sum norm on the countable prefix set, so mass cannot leak on passing to the limit. Consistency and the claimed support follow immediately. Write $A_f(v)$ for the resulting integral.
2. The sharper dyadic error $O_\epsilon(j^{-1/2+\epsilon})$ of N2989 §2 holds with $f$ too. Indeed, for each dyadic scale starting at $j$ compare the buffered moment at the two ends. Keep $f$ in the clock comparison, which sums absolute errors over prefixes. The buffer replacement at the two ends costs $O(j^\epsilon M(U_j^0))$ and the sum over first losses costs the same by disjointness. Sum over the subsequent dyadic scales. For the drifted event the identification with the marked N2673 mass follows from the same unsigned late-minimum error of N2989 §1 once the cutoff exceeds $q$.
3. We need the marked form of W3188 (1) at a critical crossing of length $i$ with terminal trit depth at most $i^{1/3}$. With $q\le i^{.19}$ one may insert $f$ and replace $h(v)$ by $A_f(v)$, retaining a power error. Indeed W3188 §3 observes the first $\lfloor i^{.20}\rfloor$ gaps **exactly**. Multiplication by $f$ therefore costs nothing in the absolute comparison. In §4 the upper and lower mesh errors are bounded by the same positive differences with the opening mark removed. The hidden-block expansion in §5 is unchanged, with the remainder bounded in absolute value as in §6. In the independent middle-kernel evaluation only the opening factor changes. Its leading term is the marked expectation of $1+X_p$ on $U_p^0$, $p=\lfloor i^{.20}\rfloor$. Shifting the opening cut by $f_0=\lfloor i^{.01}\rfloor$ and moving the mesh barriers cost the same errors as without the mark, by $|f|\le1$ and unsigned survival. Apply step 1 to the leading term. The terminal factor and its harmonic normalization are unchanged. This uses the **observed data in the proof** of W3188, since the initial gaps in its stated terminal test are in the opposite order.
4. Now use the parameters in SlopeTwo (2), decreasing its power $c$ if necessary. For $i>K$ the mark satisfies $q\le i^{.19}$. In SlopeTwo (3) replace the mass by the integral against $f$ and $A$ by $A_f$, by step 3. In (4) use step 2 at $N$. The second moment bound in (5), the delay bounds in (8), and all discarded tails are charged to the unsigned event. On the retained terms in (9) step 3 gives the same absolute error per continuation times its independent probability. The final computation therefore gives (1) upon choosing $f$ to be the sign of each discrepancy.

## 2. Counting actual positive integers

Let $v\ge2$ and let $D_d(v)$ be the ordinary density of positive integers reaching $v$ by a shortcut segment whose every suffix has length at least $(2-d)$ times its odd count. This is a condition at arrival. Define

$$
 C_\infty=\sum_{i\ge1}3^{i-1}2^{-T_i},\quad
 R(v)=\int\frac{1}{v-C_\infty}\,d\mathcal A_v,\qquad \alpha=\log_2 3.
$$

Then uniformly in all integer $v\ge2$,

$$
 \boxed{\qquad
 D_d(v)=\frac{2}{(2-\alpha)\ln2}\,
           R(v)(d-\kappa d^{3/2})+O(d^{3/2+\eta}/v).
 \qquad}                                                        \tag{2}
$$

This includes the genuine first-arrival row at $4$, for which $A(4)/4\le R(4)\le A(4)/3$. All counted starts at $4$ reach $1$. No assertion about the complementary paths is required.

Indeed write $\lambda=2-d-\alpha$ and $C_j$ for the partial sum. On the qualifying paths $C_j\le D_\lambda(1-2^{-\lambda j})$, with $D_\lambda=1/[3(2^\lambda-1)]\le3/2$ for sufficiently small $d$. At every positive gap index $j$ the recovered integer is

$$
 2^{T_j-\alpha j}(v-C_j)
 \ge v+(2^{\lambda j}-1)(v-D_\lambda)>v.
$$

Intermediate reverse doublings also stay above $v$. The visit is the first and there is no repeated state before it, even if $v$ itself is periodic. This justifies the disjoint count in N2673. That formula gives the density by integrating $1/(v-C_\infty)$ against the inverse measure of slope $2-d$, with the prefactor in (2). On the limiting measure $C_\infty\le1$. For either measure replace $C_\infty$ by $C_q$, $q=\lfloor d^{-1/8}\rfloor$. The uniform kernel error is $O(2^{-\lambda q}/v)$, since $v-C_\infty\ge v/4$. Apply (1) to the bounded truncated kernel. It may be defined to be zero on words failing the drifted prefix test. The same argument allows any additional bounded mark on these $q$ inverse gaps, with the marked integral in $R(v)$. Starts with fewer than $q$ gaps give zero density for fixed $d,q$ by N2673 §4.

For a unit target $R(v)\asymp1/v$. Normalizing (2) thus gives the same $O(d^{1/2+\eta})$ total variation estimate for the **integer** arrival law, with comparison measure proportional to $(v-C_\infty)^{-1}d\mathcal A_v$. For $3\mid v$ only pure doublings can precede it and the density is zero.
