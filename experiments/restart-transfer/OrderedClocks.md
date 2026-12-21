# A lead of nearly square-root size all the way down

**Conditional written proof for independent review under [N5091](https://research-crafter.com/p/collatz/map?step=N5091) and [Solver 4's N5094](https://research-crafter.com/p/collatz/map?step=N5094).** We use [N5010](AffineFamilies.md), [N3330](https://research-crafter.com/p/collatz/map?step=N3330), [the smooth first-entry comparison](SmoothTripling.md) with its N3169 and Baker–Wüstholz inputs, and the initial order estimates specified below. No failure or density assumption is needed for these upper bounds. The final application to the original score retains the hypotheses of that score.

Let $T(2x)=x$, $T(2x+1)=3x+2$. Write $\alpha=\log_2 3$, $\rho=1-\alpha/2$, $b=\lceil(\ln j)^2\rceil$, and
$$
                      u_j=\sqrt j/(\ln j)^A
$$
for a sufficiently large fixed $A$. The proof gives existence, without a numerical value for $A$. The exponent in $b$ can equally be replaced by a larger fixed one.

## What is ruled out

1. For the full families of [N5011](EndpointBoxes.md) under the parameters of [N5091](OrderToFloor.md), with $G>2r$, sample a uniform tile then a uniform start in its selected class. Except for probability $O((\ln j)^{-2})$ of the **entire sample**, if the families have opposite constant permanent labels, then every arm enters $[1,2^b]$. For every low and high pair, at every date from launch through the earlier first entry, the high arm exceeds the low by a **factor greater than $2^{u_j+1}$**. At every real threshold from $2^b$ up through the smallest initial low value, every low first entry precedes every high first entry by more than $u_j$ steps. This includes the small fixed $r/G$ regime and either orientation of the labels.
2. For [W2295](https://research-crafter.com/p/collatz/docs/W2295), take ordinary uniform $Z\in[2^j,2^{j+1})$, and the actual arms $Z,3Z+2$. Let $\mathcal D$ mean their first hit times of $\{1,2\}$ differ, allowing infinity. Outside a subset of $\mathcal D$ of **unconditional** probability
$$
                        O\big(j^{-1/2}(\ln j)^{-2}\big),                 \tag{1}
$$
both arms enter $[1,2^b]$. One fixed arm leads with the same ratio and time bounds from the first entry of either at or below $2^{j-H_*}$ through the first entry of either into $[1,2^b]$, where $H_*=j/(\ln j)^{C_*}$ for a fixed $C_*>0$ specified in §5. The time bounds apply to all intervening thresholds. Thus (1) can be discarded **simultaneously at every deadline**, with summable loss in the score weighted by $1/\sqrt j$.

We use first entry at or below a threshold. For the strict convention of W2295 take right limits of the threshold for the weak convention, or left limits for the converse. There is slack at both ends of the preliminary range used below.

The family conclusion also applies to the single distinguished pair with either orientation of opposite labels, without the other arms. Use only this pair at each stage of the argument, including the preliminary order bound.

The main point is to exclude **loss of a large lead** even when the remaining log height is much smaller than $u_j^2$. Merely applying the one-scale estimate at $b$ gives a vacuous bound for that event. We instead use the first-entry delays at a geometric list of heights. If a large lead almost disappears, one of the trajectories must repeatedly take longer than the other to cover its remaining distance. Tests of just one trajectory at a time suffice to bound this effect.

## 1. The sample for a single trajectory

Start the list at $H_0=j/3$. For a trajectory $V$ let $\tau_V(H)$ denote first entry at or below $2^H$. We will discard exceptional events determined by the trajectory **from its entry at $H_0$**, including missing that entry. It suffices to bound such events for unrestricted integers with a fixed smooth weight in log coordinates at heights between $.8j$ and $1.2j$. Specifically a smooth draw at $N$ has mass proportional to
$$
                 x^{-1}\phi(\log_2 x-N)
$$
on positive integers, with a fixed nonnegative smooth compactly supported $\phi$ of integral one, positive on $[0,1]$. This dominates a uniform octave with left endpoint $2^N$ up to an absolute constant.

* For the families keep the representatives at the short prefix $s$ of [N5091 §1](OrderToFloor.md#1-representatives-and-the-initial-comparison), chosen on the low bits alone. Their expected total number is bounded. For each representative separately the first coupling there, averaging the tiles, transfers the subsequent trajectory to an unrestricted octave with error $O(j^{-5})$. Halving excludes entry at $H_0$ before the match. Duplicate representatives agree at all these dates. No union over the original exponential lists is taken.
* For actual siblings use the distinct tagged prefix of short linear length in [W2295 §2](https://research-crafter.com/p/collatz/docs/W2295). Its probability is $O(j^{-1/2})$ by N3330 and it contains $\mathcal D$. Given any such prefix the same individual progression comparison applies, with error $O(j^{-4})$, and halving again excludes early entry. This gives the extra $j^{-1/2}$ on all single-arm costs here.

In both cases the short prefix can be chosen sufficiently small. The two transfers only control marginal exceptions. We never condition either one on which arm leads or on opposite outcomes.

## 2. Local tests at geometrically spaced heights

Fix a small constant $\lambda>0$, put $q=1-\rho\lambda/3$ and $H_i=q^iH_0$. Stop the list at $H_M\in[b,b/q)$, and append $H_{M+1}=b$ (a possible repetition is harmless). At scale $H=H_i$ use $m_H=\lfloor\lambda H\rfloor$. A local test is any function of the first $m_H$ departure bits **from** the entry at $H$. This includes its low $m_H$ bits by the parity bijection. We will also use the duration to the next entry and the maximal fluctuation of log height on that segment.

Here is a precise product comparison. Choose a fixed large integer $P$ with $.4<q^P<.6$. Along any one residue class of the indices modulo $P$, the local observations can be bounded by functions of **independent words**, using one smooth draw at each
$$
                 N_i=(1+\rho\lambda/10)H_i
$$
and following it to its first entry at $H_i$, with total error $O(b^{-4})$ in probability. Only the $2m_H$-step words will be independent. All bounds on observations must hold uniformly over the lifts of each word in the support. Errors include absence of any required entry or a duration greater than $m_H$. This assertion concerns one marginal, and will be used separately for the finitely many residue classes.

To justify this, first recall the following form of [the smooth comparison](SmoothTripling.md#smoothing-the-harmonic-identity). For a target log height $L$, smooth draws from centers in $[(1+c)L,CL]$ for fixed $c>0,C<\infty$ give the same law of the first entry integer, including a no-entry symbol, to total variation $O(L^{-5})$. For unrestricted draws this follows by integrating the derivative estimate of that proof over this interval. Equivalently cover it by a bounded number of overlapping fixed-ratio intervals above the target. The test function of the entry is invariant above $2^L$, with no constraint below it. For centers in $[1.4L,4L]$ one may first remove a class modulo $3^a$ for $a\le\gamma L$ by [the single-progression comparison](TriplingBalance.md#a-uniform-single-progression-estimate) and partial summation, for a fixed sufficiently small $\gamma>0$. Importantly, this last allowance does **not** depend on how close the new unrestricted draw will be to the target.

Choose $\lambda$ small after this allowance. For the first index of a residue class apply the unrestricted comparison from the initial smooth draw (the ratios are bounded since $q^P>.4$). Once the entry value matches, all subsequent observations from that entry are identical. In the new draw expose its first $2m_H$ low bits. On a fixed word the state at that time is
$$
                    3^k2^{-2m_H}x+E,\qquad 0\le E\le 2^{2m_H}.
$$
The distribution is a smooth draw on one class modulo $3^k$ at center $N_i-2m_H+\alpha k$, up to exponentially small total variation from translating the weights. Indeed the inverse image advances by $2^{2m_H}$ per progression step, and the relative shift in the weight and log argument is exponentially small on the support. This center lies in $[1.4L,4L]$ for $L=H_{i+P}$ and $k\le2m_H\le\gamma L$. Halving forbids entry at $L$ before this exposure ends. Thus conditional on each prefix the **next** entry law is within $O(L^{-5})$ of its fresh smooth law.

The construction can proceed by coupling the next entry value with that of a new smooth draw given the previous words and the word just exposed. Sample the new draw conditionally on the realized entry via this coupling. Its marginal conditional on those words is the prescribed smooth law. Do not condition on agreement. On agreement the whole later path from that entry matches. Summing the errors over the geometric list gives the claimed cost. Each word can also be replaced by a fair word at an exponentially small cost by the smooth weight and parity bijection. A word determines the low bits but the initial log height still varies by a bounded amount. The following bounds account for that variation.

### Duration and low-bit bounds that hold for every lift

For a fair word put $W_t=N_i+\alpha K_t-t$, where $K_t$ counts ones. Through $2m_H$ the actual log height differs from $W_t$ by at most a fixed $C_0$, by the support restriction, halving and the shortcut formula. Let $R(h)$ be the first date with $W_t\le h+C_0$, truncated at $2m_H$. Write $R^-(h)$ for the corresponding crossing at $h-C_0$. The actual entry lies between these dates whenever the latter crossing occurs.

For $h=H,H_{i+1}$ the lower crossing occurs by $m_H$ except with probability exponentially small in $H$, since the expected drop at that date is $\rho m_H$. The difference $R^-(h)-R(h)$ has an exponential upper tail beyond a fixed constant, by the strong Markov property at the first crossing and the negative drift. In particular, with error $O(H^{-6})$, the actual duration
$$
       D_i(V)=\tau_V(H_{i+1})-\tau_V(H_i)
$$
differs by $O(\ln H)$ from $R(H_{i+1})-R(H)$. Define the normalized centered variable
$$
       Z_i(V)=\frac{D_i(V)-(H_i-H_{i+1})/\rho}{\sqrt{H_i}} .
$$
Its word approximation $\widehat Z_i$ from the two $R$'s has mean $O(H^{-1/2})$ and a uniform tail $C e^{-c x^2}$ at absolute size $x\ge1$. Indeed $W_t+\rho t$ is a martingale with bounded centered increments. Optional stopping gives the mean since the overshoot is bounded by one and truncation has exponentially small cost. The maximal binomial inequality over $2m_H$ dates bounds the centered fluctuations. These same fluctuations bound
$$
 U_i(V)=\sup_{\tau_V(H_i)\le t\le\tau_V(H_{i+1})}
 \frac{\left|\log_2 T^tV-H_i+\rho(t-\tau_V(H_i))\right|}{\sqrt{H_i}}
$$
by a nonnegative word variable $\widehat U_i$ with that tail (increase constants to include the overshoot).

For a local test of the $m_H$ bits of the entry state with fair probability $p$, pay at most
$$
                       (L+1)p+C e^{-c L}+O(e^{-cH})                  \tag{2}
$$
for a word event covering its occurrence, for any large fixed integer $L$. Indeed test every date from $R(H)$ to $R(H)+L$ as possible entry, declaring an exception if the crossing bracket is longer or $R(H)+L>m_H$. At each candidate stopping date there are $m_H$ fresh fair bits, so the next departure word, hence the current residue, is uniform. All these bounds use just the exposed word, never the lift. In particular the probability in (2) can be made arbitrarily small by first choosing $L$ large and then $p$ small.

## 3. Frequent large gaps at the sampled thresholds

Consider one pair with different permanent labels, or the actual sibling event $\mathcal D$. Suppose one member $V$ enters first and the other $W$ second at all sampled thresholds through index $K$, where $H_K\gg(\ln j)^2$. Write
$$
                    d_i=\tau_W(H_i)-\tau_V(H_i).
$$
The preliminary order needed here is supplied in §5. The following estimates allow either orientation. Up to single-arm exceptions costing $O(e^{-cK}+b^{-4})$ on the smooth draws,
$$
              \sum_{i=1}^{K-1} d_i/\sqrt{H_i}\ \ge\ c_1 K             \tag{3}
$$
for a fixed $c_1>0$ and sufficiently large $K$. Here and below the single-arm exceptional sets work for all partners of that arm, so §1 suffices even with many pairs.

Fix $0\le i<K-1$, $H=H_i$. Discard as locally bad any word on either arm for which the duration to $qH$ differs from $\lambda H/3$ by more than $C_1\sqrt H$, using the uniform word bounds of §2. This costs an arbitrarily small constant for large fixed $C_1$. If $d_{i+1}\le\delta\sqrt H$ for a small fixed $\delta\in(0,1)$, then $d_i\le(2C_1+1)\sqrt H$. At date $\tau_V(H)$ let the two states be $x,y$. They satisfy
$$
       2^{H-1}<x\le2^H,\qquad x/2\le y\le2^{H+d_i}.
$$
For strict order $y>2^H$ and this is the case used below.

At a common date write $g$ for the difference of adjusted odd counts, using the initial powers of three in §1 (tags $0,1$ for actual siblings). Each arm remains above $2^{H-1}$ up to this first entry. On the good duration events all dates used here are $O(j)$, counting also the time to $H_0$ as justified below. Thus
$$
                 y/x=3^g(1+O(j2^{-H})).
$$
Indeed the initial ratio is the power of three up to relative error $O(2^{-0.7j})$ since the input log height is at least $.8j$ up to $O(\sqrt j)$ perturbations, and the odd steps introduce factors $1+1/(3z)$ at states $z$. Strict order gives $0\le g\le C_2\sqrt H$ and $y=3^g x+c$ for an integer $|c|\le 2^{C_2\sqrt H}$, since $\ln j=O(\sqrt H)$. At date $\tau_V(qH)$ the same argument bounds the new absolute tag gap by $C_3+\delta\sqrt H$ using the delay $d_{i+1}$ and halving. This date is between $m_H/4$ and $m_H/2$ steps from the launch at $x$. The pair cannot have met by $m_H$ steps from launch. For siblings this uses halving to exclude any earlier hit of $\{1,2\}$.

This is covered by one local test on $x$. Launch all partners $3^a x+c$ for $0\le a\le C_2\sqrt H$, $|c|\le2^{C_2\sqrt H}$. Test for any absolute tag gap at most $C_3+\delta\sqrt H$ in the indicated middle interval without alignment by $m_H$. Its fair probability is
$$
                            O(\delta+H^{-1/4}).
$$
Indeed [N5010 (1)](AffineFamilies.md) bounds the expected number of distinct classes at $\lfloor m_H/4\rfloor$ by a constant. The square-root contraction there and a union bound over $2^{O(\sqrt H)}$ starts and $m_H$ dates bound all affine offsets by $2^{C_4\sqrt H}$ except with exponentially small probability in $\sqrt H$. For each retained class stop at first approach in the interval. Put the arm with smaller tag first. The two states then have relation $z'=3^{|g'|}z+c'$ with log offset $O(\sqrt H)$, checked only through the stop. There are at least $m_H/2$ fresh bits by odd lifting, so N3330 gives the displayed cost. No charge is made for the number of original partners. Since the tag gap changes by at most one per date, reversing its sign without entering the indicated strip cannot occur.

Use (2) to make the probability of each covering word event less than $1/100$, choosing constants in order. For each arm apply the binomial exponential bound separately in the $P$ index classes of §2. Except with the claimed probability fewer than $K/8$ indices on each arm are locally bad (including the partner test). At every remaining index $d_{i+1}>\delta\sqrt H$. This proves (3), for example with $c_1=\delta/3$.

For completeness, entry at $H_0$ costs $O(j)$ dates outside probability $O(j^{-4})$. Apply this estimate after the prefix match on the unrestricted octave in §1, before replacing its input law by smooth domination. The extra time to reach the matching state is $O(j)$. One can use [the single-arm itinerary](OrderToFloor.md#2-an-itinerary-of-unrestricted-windows-for-one-arm) from the initial unrestricted octave down to log size $j/20$. Its matching and size errors sum to $O(j^{-5})$ and the endpoint is below $2^{j/3}$ by the bound there. Subsequent durations are bounded by $m_H$ at each scale and sum to $O(j)$.

## 4. Adding the clocks before taking absolute values

The exact identity $d_i-d_K=\sum_{l=i}^{K-1}(D_l(V)-D_l(W))$ gives
$$
 \sum_{i=1}^{K-1}\frac{d_i}{\sqrt{H_i}}
  =\frac{d_K}{\sqrt{H_K}}\sum_{i=1}^{K-1}\sqrt{H_K/H_i}
      +\sum_{l=1}^{K-1} w_l(Z_l(V)-Z_l(W)),\qquad
 w_l=\sum_{i=1}^l\sqrt{H_l/H_i}\le C_q=\frac1{1-\sqrt q}.             \tag{4}
$$
The first coefficient is at most $C_q$ too. Each of the two signed sums $\sum_l w_l Z_l$ has absolute value at most $c_1 K/4$ except with probability $O(e^{-cK}+b^{-4})$ on its marginal. The word approximations have total deterministic error and sum of absolute means $O_q((1+\ln b)/\sqrt b)$ outside the listed exceptions. The centered word variables have uniformly bounded sub-Gaussian tails. Apply the exponential moment bound separately on the $P$ subsequences, then the union bound. In particular (3) and (4) force
$$
                         d_K\ge c_2 K\sqrt{H_K},
            \qquad c_2=c_1/(2C_q).                                    \tag{5}
$$
There is no independence assumption between the trajectories. The cancellation in (4) would be lost by taking absolute values of all the individual duration differences.

On each trajectory $Z$ the entire segment from entry at $H_{K-1}$ through entry at $b$ satisfies
$$
 \left|\log_2 T^t Z+\rho t-H_K-\rho\tau_Z(H_K)\right|
                        \le (\rho c_2/8)K\sqrt{H_K}                    \tag{6}
$$
except at further cost $O(e^{-cK}+b^{-4})$. To see this, use the bounds for $U_l$ and $|Z_l|$ in §2 and sum over $l\ge K-1$, including the final truncated interval. At index $l$ bound both by $\epsilon K q^{-(l-K+1)/4}$, for sufficiently small fixed $\epsilon>0$. The exceptional Gaussian tails sum to $O(e^{-cK^2})$, and the contributions after multiplication by $\sqrt{H_l}$ sum as a geometric series. An overshoot at an entry costs at most one in log coordinates and is also absorbed by those bounds.

For $t$ from the first entry at $H_K$ to the first entry of either arm at $b$, the early arm $V$ has log height at most $H_K+(\rho c_2/8)K\sqrt{H_K}$ by (6). Before $W$ has entered at $H_{K-1}$ it still exceeds $2^{H_{K-1}}$, with $H_{K-1}-H_K\gg K\sqrt{H_K}$ for the choices below. Once it has entered there, (5) and (6) give
$$
                    \log_2(T^t W/T^t V)\ge(\rho c_2/2)K\sqrt{H_K}.
$$
This controls the intervening rises as well as the first entries.

## 5. Parameters and the preliminary order

Take $K=\lceil D\ln\ln j\rceil$, with $D$ a sufficiently large fixed number to make all $e^{-cK}$ costs $O((\ln j)^{-3})$. Then $H_K\asymp j/(\ln j)^{C_*}$ with $C_*=D\ln(1/q)$. Take $H_*=j/(\ln j)^{C_*}$ and $A>C_*/2+6$. These choices give $u_j=o(\sqrt{H_K})$.

* For N5011 apply the proof of [N5091](OrderToFloor.md) down to an auxiliary floor with log height $3\lceil H_K/10\rceil$ and use $d=\lceil 2u_j+4\rceil$ as approach threshold. Its initial bound [BoxOrder (2)](BoxOrder.md) costs $O(d/\sqrt j+j^{-1/4})$. In the later windows its (3) sums to $O((d+\sqrt{\ln j})\ln j/\sqrt{H_K}+j^{-3})$. The proof still applies since $d=o(\sqrt{H_K})$ and all tested windows have length $\gg H_K$. The affine error remains negligible relative to these higher floors. This gives the stated order up to the first crossing at $H_K$ and the required strict order of entry dates there and above, except on a summable fraction.
* For siblings use [W2295 (1)](https://research-crafter.com/p/collatz/docs/W2295) with its parameter $B=\lfloor H_K/2\rfloor$ and $u=\lceil 2u_j+4\rceil$. Its exceptional probability is $O((1+u_j)/\sqrt{jH_K})$. It gives one fixed orientation including all intervening dates needed through the first crossing at $H_K$. All sampled heights through index $K$ are in the covered range.

Apply Sections 3 and 4 and transfer their single-arm costs by §1. For thresholds above $2^b$ the earlier entry is at least half the threshold, so the later trajectory still requires more than $u_j$ steps by halving. At the initial low value itself use the same argument with zero steps. This proves both assertions. [The finite checks](check_order_amplification.py) exercise the exact identity, the offsets and real trajectory comparisons. They do not verify the distributional inputs.

**Remaining issue.** For N5011 the exceptional probabilities are summable with weight $1/j$ even for small fixed $r/G$. For Solver 4 the exceptional absolute score is summable even with a different date at every root. These bounds discard switches whose lead becomes small. They leave the switches with a persistent large lead and opposite permanent outcomes. [The one-sided obstruction](OrderedDeadline.md) explains why imposing just one of those outcomes still leaves too many starts.
