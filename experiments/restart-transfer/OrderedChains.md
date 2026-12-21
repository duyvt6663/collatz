# Long chains with a concentrated delay at a higher floor

**Conditional written reduction for independent review under [N5091](OrderToFloor.md).** Use [N5011](EndpointBoxes.md) with its stated inputs and [the smooth comparison](SmoothTripling.md), including its Baker–Wüstholz input. The directed paths use [the landing graph method](LandingChains.md). The new points are a higher floor, arbitrary polynomial length, and marking the full positive boxes among the edges.

## Test

Use a **common** ternary class per level and put
$$
 h=2\lfloor\sqrt j/2\rfloor,\quad p=\lfloor\nu\sqrt j\rfloor,\quad G=p+1,\quad
 \alpha=\log_2 3,\quad \rho=1-\alpha/2,\quad n=j-\rho h-p.
$$
The variable $X$ is as in N5011, on one progression modulo $3^{3h/2}$ in $[2^n,2^{n+1})$ up to bounded endpoint shifts. Use the small $r/G$ regime there. Mark a start if it obeys the two full boxes with low successes and high failures, as well as the ordering and small-floor conditions of N5091. Outside the original level no start is marked.

Fix any $A>0$, put $L=\lfloor j^A\rfloor$, $B=(\log j)^2$, $s=\lfloor\sqrt j\rfloor$. Choose a large fixed $D$ depending on $A$. For each start draw an edge from the actual first entry of $X$ into $[1,Y]$ to that of $3^G X-1$, where
$$
                        Y=2^{n-D\sqrt j}.
$$
Use the same progression extended to $[2^{n-1},2^{n+2}]$ for auxiliary edges. Require a directed path of $2L+1$ edges centered on the marked start’s edge, with the following properties.

* All starts on the path agree modulo $2^s3^{3h/2}$. Every landing lies in $(Y/2,Y]$. Consecutive edges agree exactly at the intermediate landing. All $2L+2$ landings are distinct and pairwise separated by at least $Y/j^{C_A}$ for a fixed $C_A$.
* On each edge, high entry is later than low entry by
$$
          \frac{\alpha G}{\rho}+O_A(j^{1/4}\sqrt{\log j})
$$
steps. Up through the earlier entry the high trajectory has adjusted count lead $G+O_A(j^{1/4}\sqrt{\log j})$.
* Every contiguous segment containing the center has at least its length divided by $B$ marked edges. In particular there are at least $(L+1)/B-1$ other marked starts on each side. Between successive marks a reverse switch is necessary, by the shared landing labels.

**Upper bound.** Among all original inputs, the fraction that are marked yet lack such a path is $O_A(1/B)$. Consequently if even one permanent failure exists the proportions of marked starts admitting these paths still have divergent sum with weight $1/j$. The bound for this restricted event remains open. The graph also includes unmarked edges, and the intermediate switches may lack the full boxes.

### Why the shorter progression depth is permitted

In [N4953 (4)](TileChoice.md) the prescribed binary depth $h+p$ and ternary depth $h$ are now $O(\sqrt j)$, well below the linear allowance, and the same adjusted counts $h/2,h/2+p+1$ satisfy its deviation condition. The comparison error in (3) of [PowerRuns](PowerRuns.md) is still absorbable by small $\nu$ as the kernel errors from the depths only decrease. In the level sums there the shifted index before rounding now has form $j+b\sqrt j+\text{constant}+O(1)$ for bounded $b$. This still gives bounded multiplicity. The stride, translation and length bounds in PowerRuns and [EndpointBoxes](EndpointBoxes.md) use only the same upper bounds on $h$. This proves the full-box divergence with the stated choice. In N5091 the size of $h$ is used only to guarantee sufficiently many terms, a sufficiently small first seed exponent and comparability of $n,j$, all preserved here. This applies the original comparison directly with a fresh choice of the allowed depths.

## 1. Concentration before first entry

On the extended progression the first $\lceil C\sqrt j\rceil$ bits of each arm separately are uniform up to exponentially small error for any fixed $C$ by odd lifting. Take $C$ large compared with $(D+\alpha(\nu+1))/\rho$. Except on a fraction $O_A(j^{-A-5})$, each odd count through this time differs from half its date by $O_A(j^{1/4}\sqrt{\log j})$ by the binomial tails and a union bound. For either arm $z$ the logarithm at any such date $t$ is
$$
          \log_2 z-\rho t+O_A(j^{1/4}\sqrt{\log j}).
$$
Indeed halving alone keeps all values above $2^{n-O_A(\sqrt j)}$, making the sum of the logarithms of the odd correction factors negligible. Both arms cross the floor by the chosen time, and each crosses by halving to $(Y/2,Y]$. Subtract their logarithmic equations to get the asserted delay and use the odd counts for the lead. Remove exceptional edges.

## 2. Balance in a strip of depth proportional to the square root

Use weights $\phi(\log_2 X-n)/X$ on the extended progression with a fixed nonnegative smooth function of integral one supported in $(-1,2)$ and bounded below on $[-1/4,5/4]$. Normalize to total weight one. These weights dominate the uniform original-level weights up to a fixed factor and are bounded above by a constant times uniform extended-level weights. Work separately on each class modulo $2^s$.

For any bounded real test of absolute value at most one on landing vertices (including a symbol for never entering), pull it back by the first entry to a function $f$ of the start. It is invariant under the shortcut above $Y$. We claim that the conditional expectations of $f$ on the two arms differ by $O_A(j^{-A-5})$, uniformly even if the test depends on the class.

After $s$ steps the two counts $k_i$ are fixed in the class, $i=0,1$. Put $a_0=0,a_1=G$. Neither arm can have entered by this time, since $D>2$. The images have the form
$$
          v=3^{a_i+k_i}2^{-s} X+E_i,\qquad |E_i|\le 2^{s+2},
$$
and form progressions of stride $3^{3h/2+a_i+k_i}$. Translations and weight changes are exponentially negligible. Indeed the centers have log coordinates $n_i=n-s+\alpha(a_i+k_i)$, so $|n_i-n|\le C_0\sqrt j$ for an absolute $C_0$, and on the weight support $|E_i|/v\le2^{-n+O(\sqrt j)}$. The original weight after substitution is a constant factor times $\phi(\log_2 v-n_i)/v$ up to this relative scale of error in total mass, by bounded derivative. Thus compare smooth means at these two centers.

Here is the strip version of [SmoothTripling](SmoothTripling.md) needed for that comparison. Take the local scale $J=\lfloor D\sqrt j/2\rfloor$ and translated log coordinate $t=\log_2 v-(n-J)$. The invariance threshold now lies below local level zero. For a fixed power $R$ and $J/2\le t\le2J$, the [single-progression estimate (3)](TriplingBalance.md#a-uniform-single-progression-estimate) applies on the translated intervals with error $O_R(J^{-R})$ for stride exponent at most $\delta_R J$. Indeed in its proof take the odd update count $l=\lfloor\lambda J\rfloor$ with $5l<J/4$. All states up to $5l$ are above $Y$ by halving. The word counts and endpoint errors only improve because the absolute interval length has the extra factor $2^{n-J}$. The seed comparison is unchanged. Take $D$ sufficiently large after $R$ so both exponents fit.

The harmonic identity and smooth derivative argument of [SmoothTripling](SmoothTripling.md#smoothing-the-harmonic-identity) now apply in the local coordinate to $F(t)=f(\lfloor2^{n-J+t}\rfloor)$, extended by zero where necessary. Indeed the two shifts $1,\alpha$ and the Fourier multiplier are unchanged. For centers in $[0.9J,1.1J]$ the identity holds throughout a distance $J/8$ of the center. Integrate there by parts with its interval error $O_R(J^{-R})$, and use the Schwartz tail of the fixed-kernel inverse multiplier outside, giving derivative $O_R(J^{-R})$. On the inner region split into intervals of length at most one. For the fixed Schwartz test, the sums of the suprema of the function and its derivative on these unit intervals are bounded. Both $n_i-(n-J)$ are in that center range for large $D$. Integrating the derivative and using the progression estimate again gives $O_R(J^{1-R})$ for the difference of normalized smooth means. Choose $R>2A+12$. This proves the claim.

Taking the test to be the sign of the vertex imbalance in each class and averaging over classes bounds the total absolute imbalance by $O_A(j^{-A-5})$. Removing the exceptional edges in §1 costs at most twice their mass in additional imbalance.

## 3. Separation along walks and retention of marks

On any remaining edge from $a$ to $b$ let $d$ denote the entry delay and $g$ the difference in adjusted counts at the two respective entries. By §1 both are positive integers of order $\sqrt j$. The affine formulas give
$$
                \log_2(b/a)=\alpha g-d+O_A(\sqrt j/Y).
$$
The correction includes the initial $-1$ and the odd correction factors, using that every state before either first entry exceeds $Y$ on its own trajectory. On any nonempty walk of length at most $2L+1$ the totals $g_*,d_*$ are positive and $O_A(j^{A+1/2})$. By the [linear-forms bound](SmoothTripling.md), $|\alpha g_*-d_*|\gg_A j^{-B_0(A+1/2)}$ with its fixed exponent $B_0$. This dominates the accumulated logarithmic error. Thus the endpoints have distance at least $Y/j^{C_A}$ for sufficiently large $C_A$. Apply this to each subwalk.

Finally apply the [weighted path decomposition](LandingChains.md#4-keeping-switches-on-both-sides-of-a-central-edge) to each class. The first and last $L$ positions of open paths together cost $O_A(L j^{-A-5})$ in edge mass. Cycles can be used with wraparound since every cycle has length greater than $2L+1$. Flag a marked occurrence if it lies in any interval of at most $2L+1$ consecutive edges with fewer marks than its length divided by $B$. In a path of length $m$ such occurrences number at most $2m/B$ by an inclusion-minimal interval cover, of multiplicity at most two. A cycle costs at most $4m/B$ by doubling it. The weighted total cost is $O(1/B)$. Every marked edge with no suitable occurrence contributes its full weight to these losses. The remaining centered paths have all required properties. The normalization comparison on the original level and $\sum_j 1/(jB)<\infty$ conclude the proof.

## 4. Longer common words

The same test allows the chain to share almost a linear number of binary digits. Keep $h,p,G,n$ and the original marks unchanged. Choose any $s$ with
$$
       \lfloor\sqrt j\rfloor\le s\le j/(\log j)^2
$$
and replace the high floor by $2^{n-Ds}$. The error in the delay and count lead is now $O_A(\sqrt{s\log j})=o(G)$. Indeed in §1 use $\lceil Cs\rceil$ bits, still uniform up to exponentially small error. The binomial union bound gives the new error. The individual entry dates are $O_A(s)$ and their difference and the adjusted count difference are still of order $\sqrt j$. In §2 both stride exponents and both center displacements are $O(s)$, so use $J=\lfloor Ds/2\rfloor$. This gives at least the same balance precision. In §3 the log error per edge is $O_A(s/Y)$, still exponentially small. All exclusions are uniform in this preselected $s$.

One may even require the paths simultaneously for **every** integer $s$ in this range, allowing a different path for each. For this last version replace the density requirement on each segment by its length divided by $j(\log j)^2$, and take $A>1$ to retain many marks. The proof with this larger denominator and a union bound over the at most $j$ choices give the original summable loss.
