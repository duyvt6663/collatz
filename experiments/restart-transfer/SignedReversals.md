# A signed test on just one short reversal class

**Conditional written result for review under [N5203](FixedGapTriples.md).** This connects the exact spacing-two identity to Solver 3's [W2394](https://research-crafter.com/p/collatz/docs/W2394). It uses that draft's signed tests and inputs, [N3169](https://research-crafter.com/p/collatz/map?step=N3169) for progression averages, [W1640 (4)](https://research-crafter.com/p/collatz/docs/W1640) for the finite clock and [W2217 §2](https://research-crafter.com/p/collatz/docs/W2217) for the site comparison. It requires **no Gaussian limit**. The one-step recursion and the bound on its discarded endpoint are given here.

Counting unsigned reversals can give a large signal even for a [modified terminal rule](SingleOmission.md). We retain only the direction of a reversal on one class of actual integers. A weighted sum of these directions distinguishes the true failure signal from any binary assignment constant outside finitely many first sites. Arbitrary changes to the dynamics are a different problem.

## 1. Observable

Use $T(2z)=z$, $T(2z+1)=3z+2$. Let $f_t$ indicate no visit to $\{1,2\}$ by date $t$, including date zero, and $c=f_\infty$. Take
$$
 x=65536z+56444,\qquad a=6561z+5651,\qquad z\ge0.
$$
Given any binary table $f$, define $B_f(a)$ from the three bits of $f$ at
$$
                          x,\quad 9x+8,\quad 81x+80 .
$$
Give $010$ weight $+1$, $101$ weight $-1$, and all other triples zero. For the true labels at every integer $s\ge0$, including infinity, [the five exact states](PrescribedTriples.md#1-the-first-two-possible-spacings) give
$$
                 B_{f_{s+16}}(a)= f_s(a)-f_s(3a+2).                 \tag{1}
$$
Indeed $\{1,2\}$ is closed and neither state on the right is in it. The [Lean certificate](Relaunch/ShortReversal.lean) verifies the 16-step identity and the permanent equivalence.

We may prescribe an additional ternary class. For each octave $j\ge 8/\kappa$ take **any** progression $P_j$ modulo $3^{k_j}$ contained in $5651\bmod6561$, with $8\le k_j\le\kappa j$ for sufficiently small fixed $\kappa>0$. It can change with $j$. The choice $k_j=8$ uses the full displayed class. On $1\le u<2$ put $a_j=\lfloor2^j u\rfloor$ and
$$
 B_{j,s}(u)=3^{k_j}{\bf1}_{a_j\in P_j} B_{f_{s+16}}(a_j)
$$
with value zero off the progression. This is the only measurement needed.

## 2. Recover middle-bit contrasts up to bounded total error

For large $J$ and $t\ge\lfloor J/(1-\alpha/2)\rfloor$ with $\alpha=\log_2 3$, allow also $t=\infty$. Choose any set of **distinct** positive integers $b$ with $8/\kappa\le 2b\le\sqrt J$. On $[1,2)$ let $I_{b,i}$ be the $i$-th dyadic interval of length $2^{-b}$, numbered from zero. Write $A_{b,i}(g)$ for half the difference of the means of $g$ on its left and right halves. Give arrays the norm
$$
                 \|a\|^2=\sum_b 2^{-b}\sum_{i<2^b}|a_{b,i}|^2 .
$$
Take $F_{j,s}(u)=f_s(\lfloor 2^j u\rfloor)$ and the actual observations $a_{b,i}=A_{b,i}(F_{2b,t})$. These are exactly the signed middle-bit entries used in W2394. For $H$ uniform on the integers of $[J/4,J/2]$ instead compute
$$
 \widehat a_{b,i}=\frac12\,\mathbb E_H
                \sum_{j=2b}^{H-1} A_{b,i}(B_{j,t+j-2b}) .
$$
Then, uniformly in the allowed choices,
$$
                         \|\widehat a-a\|=O(1).                       \tag{2}
$$

**Recursion.** For $j\ge 2b$ each half-cell is a union of octave-$j$ integer intervals. Its children have labels $f_s(a_j)$ and $f_s(3a_j+2)$ at date $s+1$. Therefore
$$
 A_{b,i}(F_{j,s})-A_{b,i}(F_{j+1,s+1})
        =\tfrac12 A_{b,i}\big(f_s(a_j)-f_s(3a_j+2)\big).            \tag{3}
$$
The right contrast may use $B_{j,s}$ in place of the unrestricted difference with error $O(j^{-5})$. In fact each half contains $2^{j-b-1}\ge 2^{j/2-1}$ consecutive parents. Use the [single-progression comparison](TriplingBalance.md#a-uniform-single-progression-estimate) separately on this interval and its tripled translate, at depths $k_j$ and $k_j+1$. For the second term compare also to stride three on the full translate. Endpoint rounding is exponentially cheap. For these short intervals use $l=\lfloor\delta j\rfloor$ odd updates there with $9\delta+\alpha\kappa<1/2$ and $\kappa$ within the N3169 seed allowance. The word and endpoint errors are exponentially small relative to the interval length. At a finite deadline the comparison keeps the starting halvings and the sum of the odd-to-odd gaps. Thus it evaluates the common resulting label with precisely that number of steps subtracted from $s$. By halving no hit occurs before this cut. This is the joint time and residue comparison, as in [W2082 §2](https://research-crafter.com/p/collatz/docs/W2082). Summed over $j$ the error per coordinate is $O(b^{-4})$, bounded in the array norm.

**Terminal term.** Telescoping leaves $A_{b,i}(F_{H,t+H-2b})$. For a common function $g$ the array of these contrasts has norm at most $\|g\|_2$ by orthogonality of the Haar functions $2^{b/2}({\bf1}_{I_{\rm left}}-{\bf1}_{I_{\rm right}})$. This proves the terminal bound immediately at infinity. For finite $t$ compare to $F_{H,t+H}$, the same function for all $b$ at fixed $H$. For each $b$ the squared error at that level is bounded by the fraction of octave $H$ entering within $\sqrt J+2$ steps of $t+H$. Averaged over $H$ this is $O(J^{-1/2})$. Indeed for each integer shift of magnitude at most $\sqrt J+3$ use W1640 (4) with the schedule $H\mapsto t+H+\mathrm{shift}$ of slope one, accounting for the one-step distinction between first entry and hitting one. Each shift costs $O(1)$ summed over octaves, since uniform and reciprocal weights are comparable. There are at most $\sqrt J$ choices of $b$. Sum and apply Jensen to the averaged array. This proves (2).

## 3. A necessary signed limit for any one failure

Use exactly the levels and functionals $\Psi_p$ of W2394 §1. In that notation $n\sim\log_2\ln J$ counts its disjoint windows and $b\le2K$ with $4K\le\sqrt J$. Hence each $b$ is used at most once. For any fixed $0<\epsilon<1/2$, those functionals have maximum norm $O(n^{-1/2+\epsilon})$. By (2) and W2394 (2),
$$
 \boxed{\quad\max_p\left|\Psi_p(\widehat a)-
                \sum_{3\nmid v}\frac{c(v)}{v^2}\right|\to0 .\quad}   \tag{4}
$$
This holds at the permanent labels and uniformly at the indicated finite starting dates. At finite $t$ the triples use the specified clock $t+j-2b+16$ and can be evaluated by finite iteration. Their three entries have one common deadline. The deadline varies across the measurements.

Any failure gives a positive right-hand sum, since a positive orbit eventually has an odd departure and its next value is prime to three. Thus it would suffice to make even **one** allowed signed test tend to zero along a subsequence. This upper remains open.

## 4. What the test rejects

Apply the same construction with a static binary label $f=g\circ V$, where $V$ is the first W2217 site with the parameters of W2394. Use $f$ itself for every measurement. Then (2) still holds. Here are details since (1) need not hold at every start.

At each $j$ truncate by instead using the first site of size $\le2^{j/4}$, with default zero if absent. This auxiliary label is invariant above $2^{j/4}$. Use just this label in the one-level comparison (3), including both adjacent octaves and the high triple. All 16 steps and the progression comparisons stay above the cutoff. The probability that truncation changes any individual label in an unrestricted octave of comparable height is $O(2^{-\gamma j/4})$ by W2217 §2, since it requires $V>2^{j/4}$, where $\gamma=1-H_2(\theta)>0$ is its site-count exponent. The same estimate before progression normalization applies to the fixed affine samples in (1), by bounded multiplicity and comparable heights. Consequently the normalized measurement error has $L^2(du)$ norm $O(3^{k_j}2^{-\gamma j/8})$, exponentially small after reducing $\kappa$. The unrestricted errors are smaller. Projection onto any one level of the Haar array is a contraction, so these additional costs are summable over $b$ and $j\ge2b$. The untruncated contrasts now telescope, with one common terminal function. This proves (2) for the static label.

By W2394 the original functionals give zero for assignments constant outside the sites below $2^R$ with its growing cutoff $R$. Thus the tests (4) on the signed triples give $o(1)$ on all these assignments, even if selected separately for each table. This includes every fixed finite list of false site labels of this form. We make no assertion for arbitrary false labels supported on infinitely many sites, or for all perturbations of the map. The [finite checks](check_signed_reversals.py) test the recursion, the clocks, the common endpoint estimate and the sign in (1).
