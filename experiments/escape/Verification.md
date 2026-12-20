# Lean verification of the escape test and a uniform truncation bound

The full inverse sum converges. **Its limit is zero if and only if every positive Collatz orbit is bounded.** Lean checks both statements and a moving-set version of the test. The problem of proving the limit zero remains open. Boundedness alone would also leave nontrivial cycles to exclude.

The starting point is [N2782, sections 1–4](https://research-crafter.com/p/collatz/map?step=N2782). The proof below uses a different estimate for the contribution from large starts. It does not require a verification floor, an assumed distribution of parities or the fractional-grid argument.

## 1. Which sum is checked?

Write $T$ for the shortcut map, called `T₁` in Lean. It halves even inputs and takes odd $x$ to $(3x+1)/2$. Let $K_n(x)$ count odd inputs at dates $0,\ldots,n-1$. Work with positive integer starts and destinations. Set

$$
 w_n(x)=\frac{3^{K_n(x)}}{2^n T^n x},\qquad
 V_n(y)=\max_{T^n x=y}w_n(x),\qquad
 Q_n=\sum_{y=1}^{3^n}V_n(y).
$$

Every preimage in this box has $x\le2^ny\le6^n$, and $2^ny$ is one. [Rows](../../Collatz/Escape/Rows.lean) proves in `V_spec` that the implemented finite maximum is exactly the one above. [Fibers](../../Collatz/Escape/Fibers.lean) shows that summing the maxima is equivalent to taking the largest total over lists of starts with distinct final images. A tie contributes once.

[Score](../../Collatz/Escape/Score.lean) uses the project's logarithmic identity to prove `score_eq`. The equivalent formula is

$$
 w_n(x)=\frac1x \exp\left(-\sum_{\substack{0\le i<n\\ T^i x\ {\rm odd}}}
 \ln\left(1+\frac1{3T^i x}\right)\right).
$$

In particular the weight decreases weakly with time and never exceeds $1/x$. If a path stays below $B$, each odd input contributes at least $\ln(1+1/(3B))$. The correction tends to infinity by the logarithmic identity, so the weight tends to zero. This part covers any bounded orbit, regardless of which cycle it enters. The lemma `bounded_iff` transfers boundedness between the shortcut and the project's original map.

## 2. A quantitative input tail

Let $Q_n^{[X]}$ use only starts $x\le X$ in each maximum, with zero for an empty fiber. For every $n$ and every positive integer $X$, [Variation](../../Collatz/Escape/Variation.lean) proves `cut_le` and `cut_power`,

$$
 0\le Q_n-Q_n^{[X]},\qquad X\big(Q_n-Q_n^{[X]}\big)^{50}\le940^{50}.
$$

Thus the error is at most $940X^{-1/50}$. The exponent in N2782 (5) is $1/(36\log_2 6)\simeq0.010746$. Here a stronger bound holds on the geometric grid $X=2^{38j}$,

$$
 Q_n-Q_n^{[X]}\le E_j,\qquad E_j=552(75/128)^j.
$$

The argument has three parts.

1. **Count distinct images.** In [Bands](../../Collatz/Escape/Bands.lean), `wide_card` bounds the number of starts below $d2^{23j}$ with distinct $23j$-step images by $3d\cdot4915200^j$. Paths with at most $14j$ odd inputs have fewer than $2d\cdot3^{14j}$ possible images. For the rest, sum $(2/3)^e$ over parity words, where $e$ counts evens. Each word occurs at most $d$ times. These starts have $e\le9j$ and $(5/3)^{23}\le4915200(2/3)^9$. Both contributions fit the bound.
2. **Weight the bands.** In [Tail](../../Collatz/Escape/Tail.lean), `reciprocal_tail` works for any list of at most $3^n$ starts with distinct $n$-step images and $x\ge2^{38j}$. When $23j\le n$, images are already distinct at date $23j$. A band $2^k\le x<2^{k+1}$ with $k\ge38j$ costs at most $6(75/128)^j$ in reciprocal weight. Group 38 consecutive bands and continue at $j+1$. When $n<23j$, the whole remainder costs at most $3^{23j}/2^{38j}\le(75/128)^j$. Since $228+552(75/128)\le552$, the sum is at most $E_j$.
3. **Pass to any cutoff.** Use one winning start for each destination. Dropping the starts above $X$ costs at most their total weight. Take $j=\lfloor\log_{2^{38}}X\rfloor$ and use $2^{38}(75/128)^{50}<1$ and $2^{38}552^{50}<940^{50}$.

The constants are explicit and large. For example, the displayed error bound with coefficient 940 first drops below 1 only for $X>940^{50}$.

## 3. Limit and moving sets

A path that escapes never repeats. On any finite list of its states, every fixed iterate is injective. Choose a horizon with $3^n$ at least the length of the list and apply the reciprocal estimate at $j=0$. This gives $\sum_i1/T^ix\le552$ and hence $w_n(x)\ge e^{-184}/x$ for every $n$. [Charges](../../Collatz/Escape/Charges.lean) also shows that the fraction of dates $n\le i<2n$ with $T^i x\le Mi$ tends to zero for any fixed natural $M$.

For arbitrary $B_n\subseteq[1,3^n]$, `row_zero_iff` proves

$$
 \sum_{y\in B_n}V_n(y)\to0
 \quad\Longleftrightarrow\quad
 \text{every escaping }x\text{ satisfies } T^nx\notin B_n
 \text{ for all sufficiently large }n.
$$

The positive lower bound proves necessity. For sufficiency use a fixed finite list of small starts. Each one is either bounded with weight tending to zero, or eventually outside the selection. The uniform input tail controls the rest. Taking full boxes gives `Q_zero_iff` for the project's `NoDivergentOrbits`.

To see that $Q_n$ always converges, `Q_later` gives $Q_m\le Q_n+E_j$ whenever $m\ge n\ge76j$. Indeed $x<2^{38j}$ implies $T^nx\le2^nx\le3^n$, so the earlier row covers all the small starts, with at least as much weight. Taking $j=\lfloor n/76\rfloor$ bounds all upward increments by a summable sequence. Nonnegativity then bounds total variation. The formal conclusions are `Q_variation`, `Q_converges` and `subsequence_iff`. It would suffice to force $Q_n$ to zero along a single subsequence tending to infinity.

By applying the moving-set result to the complement, [Capture](../../Collatz/Escape/Capture.lean) proves that a selected sum tends to the full limit exactly when each escaping start eventually has its endpoint included. The theorems `aligned_limit` and `record_alignment` give sufficient conditions after advancing samples to a common final date. The latter assumes the stated record gains and sample eligibility. The [two-suffix construction](Second-suffix.md), its entropy estimate and their use in [the observation windows](Terminal-alignment.md) are written arguments.

## 4. A test at one finite index

[Certificate](../../Collatz/Escape/Certificate.lean) uses the rational upper estimate

$$
 U_j=Q_{76j}^{[2^{38j}]}+E_j.
$$

It dominates every $Q_m$ for $m\ge76j$ and has the same limit. For any positive integer $B$, **one** index $j$ with $2^{266}B U_j<1$ would exclude unbounded trajectories from all starts through $B$, since $2^{-266}\le e^{-184}$. The theorem `certificates_iff` says that the existence of such an index for every $B$ is equivalent to `NoDivergentOrbits`. It does not produce the indices. Even at $B=1$, the error term alone prevents success before $j=357$, since $2^{266}552(75/128)^{356}\ge1$. At the first possible index the cutoff is already $2^{13566}$. Direct enumeration is impractical.

## Scope and replay

Run `sh experiments/escape/verify.sh` from the project root with the pinned dependencies. The [entry point](../../Collatz/Escape.lean) prints 22 axiom reports. The script checks the new modules with warnings treated as errors and replays each with `leanchecker`. Run `sh experiments/escape/check.sh` for the separate exact-arithmetic examples.

This formalizes the equivalence, convergence, finite variation, a replacement for the input tail and the extensions listed above. The explicit decomposition by escaping classes in N2782 (6), its rival estimates and the separate cross-date test of N2795 are outside this formalization.
