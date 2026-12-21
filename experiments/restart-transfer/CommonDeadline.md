# What cancels at the prescribed dates, and how to use one clock

**Conditional proof under [N5249](SignedReversals.md).** The bound on the entire late part of the original sum needs only the [N3169](https://research-crafter.com/p/collatz/map?step=N3169) progression estimate and the test norms in [W2394](https://research-crafter.com/p/collatz/docs/W2394). For the limit we also use W2394's decoder conclusion and its inputs. The second construction reads all events at one fixed date, even the first allowed date. Neither result establishes a zero limit for the remaining sum.

## 1. Cancellation in the original sum

Use $f_t$ for the bit of no hit of $\{1,2\}$ through $t$ in the shortcut dynamics. Put $\alpha=\log_2 3$, $\mu=1-\alpha/2$, $t\ge\lfloor J/\mu\rfloor$, allowing infinity. Keep the $n$ windows, indices $b,i$, half-differences $A_{b,i}$ and linear functionals $\Psi_p$ of N5249 and W2394. In particular
$$
 \|a\|^2=\sum_b2^{-b}\sum_i |a_{b,i}|^2,\quad
 \max_p\|\Psi_p\|\ll n^{-1/2+\epsilon},\qquad 0<\epsilon<1/2.
$$
Write $M=\max_b 2b\le\sqrt J$. In the original N5249 sum with upper endpoint $H$, choose **any** integers $M\le m\le H\le J$. Form the tail
$$
 C_{b,i}(m,H)=\tfrac12\sum_{j=m}^{H-1} A_{b,i}(B_{j,t+j-2b}).
$$
Here $B_{j,s}$ is the original progression-normalized $010$ minus $101$ at date $s+16$. Then
$$
 \boxed{\quad\sup_{m,H,t,p}|\Psi_p(C(m,H))|\ll n^{-1/2+\epsilon}.\quad} \tag{1}
$$
This removes **every term $j\ge M$** in the original averaged sum. For example, the entire range beyond $\sqrt J$ has a zero limit even under a failure. The same estimate holds if the tail is retained on any subset of rows with $2b\le m$, allowing $m<M$ in that case.

Here is the useful elementary bound. For each distinct $b$ suppose $0\le h_b(u)\le1$ is nondecreasing in $b$ pointwise on $1\le u<2$. Then
$$
             \|(A_{b,i}(h_b))_{b,i}\|\le 3 .                           \tag{2}
$$
Indeed, for dual coefficients $d_{b,i}$ put $D_b=\sum_i d_{b,i}({\bf1}_{I_{b,i}^{\rm left}}-{\bf1}_{I_{b,i}^{\rm right}})$. Their partial sums are a dyadic martingale, with terminal $L^2$ norm $\|d\|$ by orthogonality. The pairing is $\int\sum_b D_b h_b$. By summation by parts at each $u$ this uses the terminal sum times the last weight minus earlier partial sums times the successive increases. Their total increase is at most one. The absolute integral is at most $\|d\|$ plus the $L^1$ norm of the maximal absolute partial sum, at most $2\|d\|$ by Doob's $L^2$ inequality. This proves (2). For nonincreasing weights the prefix form gives two directly.

**Application.** N5249 (3) replaces the tail by the difference between
$$
 A_{b,i}\big(f_{t+j-2b}(\lfloor2^j u\rfloor)\big),\qquad j=m,H ,
$$
with per-entry error $O(m^{-4})$, uniformly in the prescribed classes. The total norm of the errors is $O(\sqrt m\,m^{-4})$ on the allowed rows. Both endpoint functions increase with $b$ at each $u$. Thus (2) bounds the entire array in norm and gives (1). No averaging over $H$, distributional assumption on first hits or spectral limit enters. This proves also that the prefix up to $j<M$ gives the original limit $Q=\sum_{3\nmid v} f_\infty(v)/v^2$, by N5249. A union of $k$ disjoint strips with possibly different row subsets costs $O(k n^{-1/2+\epsilon})$ by addition, whenever only rows starting at or before the corresponding strip are used.

## 2. A single clock for every event

Here we change the heights of the measurements. We still recover $Q$, at any **one** allowed $t$, with no random upper endpoint. Select either of the following two instruments.

* Use the original N5249 sign on $a=6561z+5651$, with multiplier $q=6561$ and delay $\ell=16$.
* Use the [adjacent starts](AdjacentRun.md) on $a=3^{13}z+877523$, with multiplier $q=3^{13}$ and delay $\ell=26$. Only the word $00110$ is counted, once with each sign at consecutive starts.

Let $B_t(a)$ be the selected observation at **date $t$**, multiplied by $q$, and zero off the specified class. In either case it equals $q(f_{t-\ell}(a)-f_{t-\ell}(3a+2))$ on the class. Use $H=M$ (or any integer $M\le H\le J$) and form
$$
 R_{b,j}=2^{2b}3^j,\qquad m_b=\left\lceil\frac{H-2b}{\alpha}\right\rceil,\qquad
 \widetilde a_{b,i}
   =\sum_{0\le j<m_b} A_{b,i}\left(B_t(\lfloor R_{b,j}u\rfloor)\right).
$$
There is no factor $1/2$ in front of this sum. All intervals have explicit integer or rational endpoints. Define $a_{b,i}(f_t)=A_{b,i}(f_t(\lfloor2^{2b}u\rfloor))$. We claim
$$
 \|\widetilde a-a(f_t)\|=O(1),\qquad
 \max_p|\Psi_p(\widetilde a)-Q|\to0 .                                \tag{3}
$$

**Telescoping.** Write $s=t-\ell$. In a half-cell, $R=R_{b,j}$ has $y=\log_2 R\ge2b$, and the interval in the integer variable has length $R\,2^{-b-1}\ge2^{y/2-1}$. The first term of the measurement has the mean of $f_s(\lfloor R u\rfloor)$ up to $O(y^{-5})$ by [N5249 §2](SignedReversals.md#2-recover-middle-bit-contrasts-up-to-bounded-total-error). For the second, $3a+2$ runs over one class modulo $3q$ and the interval is three times as long. This gives the mean of $f_s(\lfloor3R u\rfloor)$ with the same error. Endpoint pieces cost $O(q\,2^{b+1}/R)$, and the fixed offset of two is harmless. The joint progression proof keeps the elapsed time, with ample room as $s\ge\lfloor J/\mu\rfloor-26$ and $y\le J$. The estimates apply at nonintegral $y$ since only the interval length, height and room for the low words enter.

The sum telescopes at a **constant** $s$. Errors per coordinate are $O(b^{-4})$, square summable in the array norm. At the lower end we replace $s$ by $t$ with bounded norm cost. Indeed each row's squared cost is at most the fraction in octave $2b$ entering in that strip of $\ell$ dates. Summed over all octaves this is $O_\ell(1)$ by [W1640 (4)](https://research-crafter.com/p/collatz/docs/W1640) for constant schedules and the one-step change from entering the pair to hitting one. At infinity this cost is zero.

**Upper endpoint.** Write $R_{b,m_b}=2^H\lambda_b$ with $1\le\lambda_b<3$. The remaining contrast uses $h(\lambda_b u)$ where $h(z)=f_s(\lfloor2^H z\rfloor)$ is one bounded function on $[1,6]$. The following estimate works for arbitrary such dilations:
$$
 \sum_b 2^{-b}\sum_i |A_{b,i}(h(\lambda_b\,\cdot))|^2
                    \ll\int_1^6 |h|^2 .                             \tag{4}
$$
Let $e_{b,i}$ be the $L^2$ normalized signed Haar function on the parent interval $I_{b,i}$, extended by zero. The left side consists of squared pairings with $\lambda_b^{-1/2}e_{b,i}(\cdot/\lambda_b)$ weighted by $1/\lambda_b$. At one level these functions are orthonormal. For $b<d$, a fine function pairs to zero unless its support crosses one of the three jumps of a coarse function. Each row and column of this cross-level matrix has boundedly many nonzero entries by the uniform length ratios. Each entry has modulus $O(2^{-(d-b)/2})$ by the coarse sup norm and fine $L^1$ norm. Cauchy on the bounded overlaps gives the same operator bound. Sum this geometric kernel over the level differences in the Gram matrix, using $2xy\le x^2+y^2$ on the level norms. This proves (4) by duality and completes (3).

## 3. Transfer to the denser test

For binary labels on first sites we can use the same signed construction, treating all dates as static. The bounded array error in (3) still holds, both on the W2394 sites and on the larger curved site set $\mathcal B$ of [W2404 §1](https://research-crafter.com/p/collatz/docs/W2404). Indeed at measurement height $y$ truncate to the label at the first site of size at most $2^{y/4}$, default zero. The resulting table is invariant above that threshold, as required for the finite lifts and progression comparisons. Earlier states of the lifts exceed the threshold by halving. For the curved sites the cost in squared $L^2$ is $O(\exp(-c_1 y^\delta))$ by W2404 §2's $O(1/v)$ first-site bound and reciprocal tail. The fixed affine samples have bounded multiplicity and comparable heights, the class multiplier is fixed, and a discrepancy requires a first site above the cutoff. For the original sites W2217 gives even exponential decay. Undo the truncation on both endpoint profiles **at every step**, before telescoping. Projection to a Haar level is contractive, and even the sum of these norm costs over $b,j$ is finite because $y=2b+\alpha j$.

Consequently the finite-assignment rejection of W2394 holds up to $o(1)$ for (3). We may instead take **all** levels $\lceil(\ln J)^{22}\rceil\le b\le\lfloor\sqrt J\rfloor$, now with $M=2\lfloor\sqrt J\rfloor$, and the functionals of [W2428 §1](https://research-crafter.com/p/collatz/docs/W2428) with their additional inputs. Choose $D(J)\to\infty$ with $D(J)=o(\sqrt{\ln J})$. Their norm is $O(D(J)/\sqrt{\ln J})$, so the bounded error again disappears. On the true table this gives their **different** score
$$
                  Q_\infty=\sum_{v\in E} f_\infty(v)/v ,
$$
over the eligible old sites of slope $.6309$. It is positive under either type of failure. The same tests on the signed construction give $o(1)$ on the binary digit rules in W2404 (2) covered by W2428, even chosen after the test. These norm assertions concern the middle-bit array. They do not bound sensitivity to arbitrary errors in the individual measured words.

[Exact finite checks](check_common_deadline.py) cover the endpoint, telescoping and dilation calculations.
