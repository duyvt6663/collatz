# A sparser bound for the unchanged long return rule

**Conditional proof for review.** The argument uses [N536 §1](https://research-crafter.com/p/collatz/map?step=N536), [W1239 §§3–5](https://research-crafter.com/p/collatz/docs/W1239) and the shifted norm of [W616 §1](https://research-crafter.com/p/collatz/docs/W616). See also the mesh version in [W2555 §4](https://research-crafter.com/p/collatz/docs/W2555). The optional second bound assumes the additional [W636](https://research-crafter.com/p/collatz/docs/W636) interpolation and numerical inputs of W1239. I have not regenerated the Fourier certificates or formalized these project inputs.

Use $T$ with the odd step $(3x+1)/2$ and the even step $x/2$. Let $K_i(x)$ count odd inputs among the first $i$ departures. Take the long rule of [W3107 §2](https://research-crafter.com/p/collatz/docs/W3107) with $K=2^{20}$ and $p=.630929$. The set $E$ consists of $x>K$ for which the first $i>0$ with $K_i(x)\le pi$ either does not exist or has $T^i x\le K$. Neither the rule nor its floor is changed.

For every interval $J$ of $Y\ge2$ consecutive positive integers,

$$
 \boxed{\qquad |E\cap J|\ll Y^d,\qquad
 d=.926516\quad\text{or with the additional input }d=.925214.\qquad} \tag{1}
$$

The same bound holds for the occupied comparison values of W3107. Its previous exponent was $.934351$. The result is ineffective. The same proof bounds starts satisfying $K_i(x)>pi$ through $107000b$ in **any** interval of length $2^b$, regardless of the interval's location.

## 1. Finding windows at a slightly lower slope

Write $\alpha=\log_2 3$, $\Delta=1-\alpha p$, $q=.63092375$, $\rho=1-\alpha q$. Let $b\ge40$, $N=107000b$. Every trigger $x\ge2^b$ satisfies the required strict inequalities through $N$. Indeed at a first violation $i\le N$, $K_i\ge p(i-1)$ and
$T^i x\ge 3^{K_i}2^{b-i}>K$. Even the rational lower $\alpha\ge569/359$ suffices.

Put $h=\lfloor b/31.00006\rfloor$. Begin at zero and take a window of $h$ steps. From the end $e$ of each window jump to the **last** minimum of $K_i-qi$ in $[e,N]$ and start the next window there. Keep 47 windows. A jump of length zero is allowed. We may include a final jump for bookkeeping.

* Every nonempty window prefix of length $a$ has more than $qa$ odd steps. For the first window this follows from the stronger original condition.
* Every suffix of a jump of length $a$ (here $a$ denotes the suffix length) has at most $qa$ odd steps. Thus the gap ends at a minimum of the log multiplier relative to the gap.
* At a new start $j$ after $m$ windows, $pj\le K_j\le mh+q(j-mh)$. For $m\le46$ this gives $j+h\le N$ since $47(1-q)/(31(p-q))<107000$.

Let $L=47h$, $G$ the sum of gap lengths, $v_i=\alpha k_i-h$ the log multiplier of window $i$ with $k_i$ odd steps, and $V=\sum v_i$. The lower at the very end and the total gap loss give

$$
 V\ge(\rho-\Delta)G-\Delta L.                                      \tag{2}
$$

[Lean](Relaunch/ReturnSlots.lean) checks the floor implication, selection, suffix and prefix conditions via the last-minimum definition, and the integer inequality behind (2) for every $31h\le b$. In particular the windows fit even when the lower slope is touched repeatedly.

## 2. Paying for the loss of height

Partition into polynomially many classes by all boundary times, gap counts and the counts on a mesh inside each window with widths at most $\mu b+1$, for fixed small $\mu>0$. Use a bounded number of parts. Write $d_j=\alpha K_j-j$. The contribution of a gap $[e,j]$ to $T^j x-2^{d_j-d_e}T^e x$ is at most $(j-e)/3$, since each odd departure contributes $2^{d_j-d_i}/3$ for some $i\in[e,j)$. A trailing gap requires no output test.

Apply W1239 §§3–4 to the class. In detail, enlarge the connections across gaps by nonnegative smoothing of width $2(N+1)$ and the initial interval by smoothing of width $2^b$. The first Poisson calculation retains just the centered frequency and passes it through the gap multiplied by $2^{d_j-d_e}\le1$. Thus every positive length gap has fixed Fourier label zero in the projection, and the first phase lies in an interval of length less than $2^{-b}$. The bound is $2^b$ times a polynomial times the sum over surviving tuples of $\prod_i M_i(m_i)$, where $M_i$ is the supremum of the absolute window coefficient over the outgoing phases as in W1239 §4. This step uses the gap suffix inequality. The projection below allows $d_j$ to be negative.

Fix the labels of any 16 consecutive windows cyclically, leaving $31h$ bits. All retained boundary heights are at least $-\Delta(L+G)$. For each projection the number of tuples over any one specified value is

$$
 \le 2^{[31h-b+\Delta(L+G)+\varepsilon b]_++O(1)}
 \le 2^{\Delta G+\varepsilon b+O(1)} .                              \tag{3}
$$

Here $31h+\Delta L\le b$ since $47\Delta<.00006$. For uniformity in N536 §1 round the deficit $\Delta(L+G)/b$ **up** on a fixed grid of mesh $\varepsilon/2$ and use margin $\varepsilon/2$. There are finitely many cases since $\Delta N<.129b$. Fix further low bits until injectivity applies. This proves (3).

As in W1239, raise the product of the 16 assigned coefficients in each of the 47 projections to power $1/16$, then use Hölder with 47 factors. Each window is assigned 16 times. Each factor before taking the 47th root pays at most the multiplicity (3). Thus that multiplicity is paid **once**, and the rest is bounded by $\prod_i\|M_i\|_{47/16}$ with counting measure.

## 3. Balancing the two costs

Put $a=16/47$, $\gamma=\log_3(63/37)$, $g=1+\log_2(.37)+\gamma-\log_2(R)/20$ with $R=1.022002$ or $1.00990165$ respectively. Every word with the required mesh counts has local minimum in window $i$ at least $-\rho h-\mu b-1$, by matching the mesh endpoints to the original path. The shifted mesh estimate and variation bound of W1239 §5 therefore give

$$
 -\log_2\|M_i\|_{47/16}
 \ge gh+(\gamma-a)v_i-a(\rho h+\mu b)-O(\log b).
$$

Here the integrated estimate gives $gh+\gamma v_i$. The degree of the numerator polynomial costs at most $a(v_i+\rho h+\mu b)+O(\log b)$ on taking the supremum on each cell. The mesh counts are fixed before concatenation of the W616 estimates.

Use (2) and (3). The total saving in the base-two log of the count, relative to $b$, is at least

$$
 \begin{aligned}
 &[g-(\gamma-a)\Delta-a\rho]L\\
 &\quad+[(\gamma-a)(\rho-\Delta)-\Delta]G
       -(\varepsilon+47a\mu)b-O(\log b).
 \end{aligned}                                                     \tag{4}
$$

Crucially the coefficient of $G$ is positive, exceeding $4\cdot10^{-9}$. Thus long gaps pay for the loss of precision in the projection. Take $\varepsilon=\mu=10^{-10}$. After inserting $L=47b/31.00006+O(1)$ the coefficient on $b$ exceeds $.0734843325$ or $.0747869288$, respectively. The [rational checks](check_long_trigger.py) bound the logarithms by series with a geometric remainder. They also replay the selection on finite admissible words.

This proves the prefix estimate. For (1) cover the part above $2^b$ with at most two intervals of length $2^b$ for $b=\lfloor\log_2 Y\rfloor$, and sum over dyadic bands below that. The bounded number of affine comparison progressions in W3107 §3 gives the occupied-value version.

## 4. Consequences for weights and inverse paths

* Use (1) in W3107 (9)–(11) with $l=0$. The discarded tail at relative cutoff $R_0$ is $O((1+\log R_0)R_0^{d-1})$ relative to the failure mass in that test. This still allows either sign for individual comparisons.
* The exponent also replaces $.934351$ in the long-rule tail estimate [W3136 (2)](https://research-crafter.com/p/collatz/docs/W3136). The longer horizon in our bound needs a check here. For $r$ concatenated crossings of total time $t$ and multiplier $M$, set $U=(3/2)^r/M$. At fixed $t,k$ and one root, the recovered inputs lie in an interval of length $O(U)$ by W3136 §2. They also lie in an interval of length $O(2^{\Delta t})$. Indeed every nonempty forward prefix has positive score. Dividing the affine correction by $M$ gives at most $\frac13\sum_{i<t}2^{\Delta i}$, using the reciprocals of the prefix multipliers before odd departures. Lift the root to a large positive representative as in W3136. Use the smaller of the two bounds. At its dyadic scale $b\le\Delta t+O(1)$, all $107000b$ required steps are available for large $t$. Distinctness and the prefix estimate therefore bound the count by $O(U^d)$. For $s>d$ the weighted count is $O((3/2)^{rd}M^{s-d})$. Sum geometrically in $k$ using $M\le(3/2)^r2^{-\Delta(t-r)}$, then over $t\ge r+D$, to obtain $O_s((3/2)^{rs}2^{-\Delta(s-d)D})$.
* The same interval argument in [ReturnPowers §1](ReturnPowers.md) replaces the multiplicity $O(D)$ there by $O(D^d)$ at this slope. Thus in its condition (1) one may replace $(p_{\rm norm}-2)_+$ by $(d(p_{\rm norm}-1)-1)_+$, by choosing $l>h>d(p_{\rm norm}-1)$ with $l>1$. The original square bound uses none of the conditional inputs of this note.

The support bound is absolute. It supplies neither a fraction of the triggers that merge nor a bound ruling out a single missed component.
