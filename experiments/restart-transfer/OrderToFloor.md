# The order persists to a small floor on both families

**Written proof for independent review under [N5011](EndpointBoxes.md).** In addition to [N3330](https://research-crafter.com/p/collatz/map?step=N3330) and [AffineFamilies](AffineFamilies.md), this uses the joint seed estimate [N3169](https://research-crafter.com/p/collatz/map?step=N3169). No joint comparison of two actual trajectories is assumed. We use the synchronized single-arm comparisons of [LandingTable §3](LandingTable.md#3-a-smaller-floor-and-a-shorter-deadline-on-surviving-pairs).

## Result

Take the two sets $\mathcal L,\mathcal H$ of [BoxOrder](BoxOrder.md) with the parameters of N5011 and $G>2r$. Take $\beta$ sufficiently small after the fixed tile exponent $M/j$ is specified. Use the tile-averaged probability of N5011, allowing a different prescribed ternary class in every tile. Put
$$
          L=\lceil(\log j)^{10}\rceil,\qquad Y=2^{3L},
          \qquad d=\lfloor(\log j)^2\rfloor .
$$
Except on a fraction $O((\log j)^{-2})$ of the sample, **if the sets separate**, the following all hold.

* Every arm enters $[1,Y]$. For each $v\in\mathcal L$ and $w\in\mathcal H$, the adjusted odd count of $w$ exceeds that of $v$ by more than $d$ at **every** date through the earlier of their first entries. The adjusted count is the initial exponent of three in the slope plus the odd count since launch.
* At those dates the high value exceeds $3^d$ times the low value. Consequently **all** low entries occur at least $d$ dates before **any** high entry. The labels can be in either order.

This is a bound on the removed fraction, uniform over the selections, after averaging tiles. It preserves the conditional divergence criterion of N5011. It leaves open the upper bound when the low entries succeed and the later high entries fail.

## 1. Representatives and the initial comparison

Write $\alpha=\log_2 3$, $\rho=1-\alpha/2$ and $N=j-\rho h-p$, so $X$ is on the scaled level $[2^N,2^{N+1})$ up to bounded translations. The tiles have length $2^M$ before scaling. Choose $s=\lfloor\sigma j\rfloor$ with $\sigma$ sufficiently small compared with $M/j$ and the seed allowance in N3169 at power five. Choose $\beta$ sufficiently small as well. Take $u=\lfloor M/4\rfloor$. We can ensure the number of terms in each progression is at least $2^{0.9M}$.

Use uniform low $s$ bits of $X$ and uniform tile index. The error relative to sampling the selected class uniformly per tile is exponentially small, since the stride $3^{3h/2}$ is odd. At date $s$ keep one representative per distinct form in each set. Both lists are functions of the low bits alone. Their expected combined size is $O(1)$ by [AffineFamilies (1)](AffineFamilies.md), since the exponent spans, log list sizes and log offsets are all $O(\sqrt j)$. Duplicates have identical values and adjusted counts at every later date. No arm enters the floor by $s+u$ by halving.

By [BoxOrder (2)](BoxOrder.md), except on a fraction $O(j^{-1/4})$, separation implies the required adjusted order through $s+u+\lfloor M/16\rfloor$. This uses only the first half of the available bits. For every arm $z=3^aX+b'$ write
$$
     T^t z=3^{a+K_t(z)}2^{-t}X+E_z(t).
$$
We may require all $|E_z(t)|$ at $s\le t\le s+u+\lfloor M/16\rfloor$ to be at most $j^{12}$ outside probability $O(j^{-4})$. Indeed after the $O(\sqrt j)$ initial blocks' time in [AffineFamilies §2](AffineFamilies.md), its contraction (4) bounds the expected sum of square roots of absolute offsets over distinct forms by $O(j)$ at each of these dates, using the trivial exponent span $O(j)$ and (2) there for an incomplete block. Apply Markov and a union bound. At earlier dates the bound $2^{O(\sqrt j)}$ suffices, by the individual square-root estimates and a union over $2^{O(\sqrt j)}$ arms. The linear terms through $s+u+\lfloor M/16\rfloor$ are exponentially large by halving. The value assertion follows on this initial segment.

### The first coupling removes the tile restriction

Fix just the low $s$ bits and one representative. We do not condition on separation, order, or successful later comparisons. With $k=K_s(z)$ its state is uniform on one progression of stride $3^{3h/2+a+k}$ over the image of the selected real tile scaled first by $3^{h/2}2^{-h-p}$ and then by $3^{a+k}2^{-s}$. The translation is $O(2^{O(s+\sqrt j)})$ and dropping it costs exponentially little. The log length of the image is $M-\rho h-p-s+\alpha(a+k)\ge0.9M$.

By the [one-progression comparison](LongSeparation.md#forgetting-a-seed-after-half-a-block), the trajectory from that state can be coupled with one from an unrestricted integer on the same image interval so that **the values agree at all elapsed dates from $u$ onward**, except with probability $O(j^{-5})$. For clarity, take $l=\lfloor M/40\rfloor$ odd updates, at most $l$ initial halvings and at most $4l$ further steps to the output odd integer. The total is below $u$. Take $3h/2+a+k\le\delta_5 l$, possible by the small choices of $\beta,\sigma$. The shift and relative word errors in the linked proof are exponentially small using interval **length** in their denominators. N3169 preserves the sampled total as well as the final residue in the comparison. In detail, first couple the number of initial halvings identically up to the word errors. Conditional on this number, couple the sum of the odd-to-odd gaps and the final ternary residue jointly. For the unrestricted comparator one can first average the same comparison over its initial seed classes. Given agreement of these data, the two unshifted output laws are uniform on the same odd progression over the same real interval, so couple the output values identically. This matches the actual sampled odd integer and elapsed time up to the listed costs. After a match at that common time the rest is deterministic.

The scaled tiles have equal real lengths and partition the octave of log size
$$
                    N_0=N-s+\alpha(a+k)\asymp j.
$$
Averaging over the uniform tile index therefore gives an unrestricted integer $U_0$ on this octave up to exponentially small rounding error. The same representative index and exponents were fixed on all tiles. This argument applies separately to each representative. One may generate all the auxiliary couplings conditionally on the actual input by disintegrating their individual laws. Only their marginal error probabilities are used.

## 2. An itinerary of unrestricted windows for one arm

Starting with $U_0$, use the following iteration. Put $S_0=0$. At log size $N_i\ge L$ expose $r_i=\lfloor\lambda N_i\rfloor$ low bits of the unrestricted draw $U_i$, for fixed sufficiently small $0<\lambda<1/100$. Let $k_i$ count odds in those steps. Put
$$
 S_{i+1}=S_i+r_i,\qquad N_{i+1}=N_i-r_i+\alpha k_i .
$$
Given the exposed prefix, $T^{r_i}U_i$ is uniform in one class modulo $3^{k_i}$ on the new octave up to a shift of at most $2^{r_i}$. Couple it with the new unrestricted draw $U_{i+1}$ so that their trajectories agree from elapsed date $\lceil N_{i+1}/2\rceil$ onward. The cost is $O(N_{i+1}^{-5})$ by the same comparison and the exponentially small shift error. Choose $\lambda$ so $k_i$ satisfies the seed allowance even at $k_i=r_i$.

In this construction $U_i$ is unrestricted conditional on the **earlier exposed prefixes**, without conditioning on any successful couplings. Indeed given those prefixes and the next prefix the two laws to be coupled are exactly the foregoing progression and unrestricted laws. Draw from the coupling conditional on the realized progression point. This gives the claimed next marginal. Earlier matching conditions are dropped in estimating every error probability.

Stop when the next size falls below $L$, calling the last processed index $I$. Abort also at a violation of
$$
      (1-2\lambda)N_i\le N_{i+1}\le(1-\rho\lambda/4)N_i.
$$
This violation costs $O(\exp(-cN_i))$ by the fair binomial bound with exponentially small rounding. There are $O(\log j)$ stages before termination or an error, so all these costs are $o((\log j)^{-2})$. We may omit the final coupling below $L$.

Put $b_i=S_i+\lceil N_i/2\rceil$. The integers $b_i$ are nondecreasing because $N_{i+1}\ge N_i-r_i$. On success the actual trajectory at date $s+v$ equals $T^{v-S_i}U_i$ for every $v\ge b_i$, by induction, including the initial tile match. For $i=0$ it already agrees from $v=u$.

### A covering with room on both sides

Use windows in the elapsed coordinate $v$. For each $i$ take
$$
       [b_i,b_i+3H_i],\qquad H_i=\lfloor N_i/12\rfloor ,
$$
and call $[b_i+H_i,b_i+2H_i]$ its middle. The middles overlap as $i$ increases, since $b_{i+1}-b_i\le r_i+1$ and the sizes decrease by at most a factor $1-2\lambda$ per step. More explicitly, the next left endpoint is at most $b_i+r_i+1+H_i\le b_i+2H_i$, and its right endpoint is at least $b_i+H_i$. At the final right endpoint of a middle the actual value is below $Y$ since $N_I<L/(1-2\lambda)$, $U_I<2^{N_I+1}$ and fewer than $N_I$ steps have followed. Here $T(z)\le2z$.

For the initial stretch use windows of the same shape starting at $u,u+H_*,u+2H_*,\ldots$ with $H_*=\lfloor M/32\rfloor$, stopping as soon as their middles cover up to $b_0+H_0$. These use $U_0$ alone. Their number is bounded independently of $j$, and all end before $0.9N_0$. Their middles begin inside the initial order range of §1. In particular the middles cover every later date up to first entry. For each window $[b,b+3H]$ the state at its start has a low $3H$-bit law dominated by twice the fair law, before imposing coupling success. Indeed $U_i$ is unrestricted and the starting elapsed time from $U_i$ plus $3H$ is below $0.9N_i$. The odd slope after any fixed initial prefix proves the claim. This applies conditionally on the earlier exposed prefixes that determine the window.

### Offsets and count increments

For each window require that every subinterval of length $q\ge1$ has odd count within $C\sqrt{q\log j}$ of $q/2$, costing $O(j^{-5})$ per window for large $C$ by the fair law and a union bound. On success, every interval of length $q$ between elapsed time $u$ and first entry on this arm therefore has centered count at most
$$
                            C'\sqrt q\log j .                     \tag{1}
$$
Indeed the windows cover this whole segment. Partition the interval using at most $O(\log j)$ pieces and apply Cauchy–Schwarz. This estimate holds for the actual trajectory at **all** subintervals, including those selected using another arm.

Its multiplier on such an interval is at most
$$
              2^{-\rho q+\alpha C'\sqrt q\log j}\le 2^{C''(\log j)^2}.
$$
The offset at date $s+u$ is bounded by §1. Expanding the affine recursion, every later offset through first entry is this starting offset times a multiplier plus at most $O(j)$ terms each bounded by half a multiplier. Hence
$$
                          |E_z(t)|\le2^{C_3(\log j)^2}             \tag{2}
$$
throughout that segment. All times used are $O(j)$ by geometric decrease.

## 3. A fresh test covering every possible opponent

At the start of a window $[b,b+3H]$ on a low arm let its state be $A$. Test it against the entire family
$$
  3^g A+c,\qquad 0\le g\le P,\qquad |c|\le 2^P,\qquad
                     P=\lceil C_4\sqrt H\log j\rceil,
$$
with $C_4$ a sufficiently large constant. Count the low arm with initial exponent zero and each rival with initial exponent $g$. Declare an exception if a rival comes within $d$ in absolute adjusted count during the middle $[H,2H]$ but has not aligned with $A$ by $3H$. This test depends only on the low $3H$ bits by cancellation at equal counts. Auxiliary representatives can be taken large and positive when testing forms.

Its probability is
$$
                         O\left(\frac{(d+\sqrt{\log j})\log j}{\sqrt H}
                                          +j^{-4}\right).           \tag{3}
$$
Indeed $P=o(H)$ uniformly since $H\gg L$. By [AffineFamilies (1)](AffineFamilies.md) the expected number of distinct forms at $H$ is $O(1+P/\sqrt H)=O(\log j)$. The expected sum of square roots of the offsets at every date from $H$ to $3H$ is $O(H)$ by the same contraction argument as in §1, since its initial contraction ends in $O(P)$ steps. Thus all current offsets during these dates are bounded by $j^{12}$ except with probability $O(j^{-4})$. Given the prefix through $H$, for each distinct representative stop at its first approach in the middle. Under the polynomial offset bounds through that stop, the raw offset at gap $g'$ is at most $2\cdot3^{|g'|}j^{12}$. At least $H$ bits remain. N3330 gives conditional cost $O((d+\sqrt{\log j})/\sqrt H)$ for still avoiding alignment. Sum over the representatives. These estimates use the fair experiment, then the bounded probability ratio for the whole test.

The sum of $1/\sqrt H$ over a successful itinerary is $O(1/\sqrt L)$ by geometric decrease and the bounded number of initial windows. Thus (3) in total costs $O((\log j)^{-2})$. Equivalently sum conditional estimates on the histories of exposed prefixes until the first size violation, with no requirement of successful matches. All one-arm errors can now be summed over the original representatives at date $s$, whose expected number is bounded. No uniformity conditional on an opponent is needed.

## 4. Why the test catches a first approach

Suppose the sets separate. Fix any one high and low pair of representatives. Suppose its first approach to adjusted gap at most $d$ occurs beyond the initial range, at date $t$ no later than either of their first entries. Take the low arm's window with $t-s$ in its middle. At date $s+b$ the high arm then equals $3^g A+c$ with $g>0$ by the earlier order. By (1) on **both** actual trajectories between $s+b$ and $t$, the gap there satisfies
$$
                        g\le d+2C'\sqrt{2H}\log j .
$$
The offset $c$ is integral and bounded by $(1+3^g)2^{C_3(\log j)^2}$ by (2) and cancellation of the initial linear parts. Thus the high arm belongs to the tested family for large enough $C_4$. The gap at $t$ is exactly $d$ since it changes by at most one per step. Separation forbids a meeting at any future common date. This gives precisely the exceptional event in (3).

Until the earlier first entry, including that date, both actual values are at least $Y/2$ since the crossing is a halving. The offset bound (2) is negligible there. The ratio of the linear terms is at least $3^{d+1}$, so the actual ratio is greater than $3^d$. The earlier entry must belong to the low arm, and at least $d$ further steps are needed for the high arm by halving. This proves the claims for every pair.
