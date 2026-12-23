# Short tests at each landing and a uniform first-hit expansion

**Proof for independent review.** Use [EarlierVisits](EarlierVisits.md), including $M,q,\Delta,R,\delta_q,\sigma$, the strict landing $H$, and its hypothesis from [N2673](https://research-crafter.com/p/collatz/map?step=N2673). We exploit a shorter test here. At $q=.60$ with a window of just **one bit length**, the error from arrivals before landing at any prescribed target $v$ falls to $O(v^{-.7402})$. This includes every possible cycle vertex. We give a uniform approximation of the first-hit event using a finite set of source labels. The subsequent paths of those labels are still unrestricted.

## 1. A local deadline that does not skip a label

Fix $0<C\le1/\Delta$ and set $r(u)=\lfloor C\log u\rfloor$. A label is a floor point or an integer $u>M$ passing $K_i(u)>qi$ through $r(u)$, stopping the test at first floor entry if earlier, including that step. Write $\mathcal L_C$ for these labels, $H_C$ for first arrival and $V_C$ for the label reached. They include $\mathcal A_q$, so $H_C\le H$.

From a nonlabel $u$, jump to the **first** $n>0$ with $K_n(u)\le qn$. This occurs by $r(u)$ and no later than floor entry. All suffixes to that point have nonpositive score, hence the endpoint is strictly smaller than $u$ by the inverse estimate in EarlierVisits §1. No label has been skipped. Indeed at $0<i<n$ the intermediate value $y=T^i u$ satisfies
$$
                   y\ge 2^{-\Delta i}u,\qquad r(y)\ge r(u)-i.
$$
The test at $y$ can still see the end of the jump, and fails there or earlier. Concatenation keeps the low bound on every suffix to a completed endpoint. It follows that iterating the jumps until the first label computes exactly $H_C$.

The same procedure without the window limit computes $H$. Before $H_C$ both procedures take the same jumps. Any visit at $j<H_C$ is in one unfinished jump, possibly at its initial point. The initial date $l$ is the last minimum of $K_i(x)-qi$ through $j$. All later dates up to $j$ are strictly above that level.

## 2. The improved per-target estimate

With $u=T^l x$, $t=j-l$, $k=K_t(u)$, $v=T^j x$, $z=k-qt$, we have
$$
        k\le qn\le qC\log u\le qC(\log v+t-\alpha k).
$$
The last inequality follows from the nonnegative affine correction. Consequently
$$
 z\le \min\left((1-q)t,\
       \frac{qC\log v-q(1-C\Delta)t}{1+\alpha q C}\right).          \tag{1}
$$
The two lines meet at $t_0=qC\log v/(1+(\alpha-1)qC)$. For $C<1/\Delta$, they have strictly opposite slopes. At fixed $t$, sum [EarlierVisits (7)](EarlierVisits.md) over $k$ satisfying (1), dropping the factor $2^{-\delta_q\sigma s}$. Since $z$ increases by one, this is a geometric sum. It gives
$$
  \Pr_X(\tau_v<H_C,\ \tau_v-l=t)
     \ll_{q,C} v^{-\kappa_C}2^{-c|t-t_0|},\qquad
              \kappa_C=\frac1{1+(\alpha-1)q C},
$$
where $c>0$ can be chosen depending only on $q,C$. Indeed $R(1-q)t_0=(1-\kappa_C)\log v$. Thus for **every** integer $X\ge1$,
$$
                   \boxed{\Pr_X(\tau_v<H_C)\ll_{q,C} v^{-\kappa_C}.} \tag{2}
$$
At the endpoint $C=1/\Delta$ use $\kappa_C=\sigma$ and EarlierVisits (6) instead. At $C=1$ and $q=.60$ the exponent is $.74020477\ldots$. The statement concerns actual first hits with the shorter test. Its label set is larger than the original one.

## 3. A finite list that works for every destination

Put $\zeta_C=\delta_q\min(1,C)$. The count through $L$ of labels in $\mathcal L_C$ is $O_{q,C}(L^{1-\zeta_C})$. In an octave of bit index $b$, all large label candidates must pass the first $\lfloor b\min(1,C)\rfloor$ tests, even with the floor rule. Indeed a high path has size at least $2^{b-\Delta i}$ through the tested dates and cannot have entered the floor during those dates. Use the parity bijection and the entropy bound. For every sufficiently large label $\ell$, each input landing there has all suffixes to $\ell$ low. Thus N2673 gives
$$
      \Pr_X(V_C=\ell)\ll_q 1/\ell,\qquad
      \Pr_X(V_C>L)\ll_{q,C} L^{-\zeta_C}.                            \tag{3}
$$
All these estimates are uniform in $X$.

For $a\ge0$ use the mark $M_{v,a}(x)=\mathbf1_{\tau_v(x)<\infty}W_{\tau_v(x)}(x)^a$, zero on a miss, with the empty product one. Thus $a=0$ tests an actual arrival. Set
$$
     \lambda_{\ell,a}(X)=\mathbb E_X[\mathbf1_{V_C=\ell} W_{H_C}^a].
$$
Then for **all positive $v,L,X$**,
$$
  0\le \mathbb E_X M_{v,a}
       -\sum_{\ell\le L}\lambda_{\ell,a}(X) M_{v,a}(\ell)
       \ll_{q,C} v^{-\kappa_C}+L^{-\zeta_C}.                         \tag{4}
$$
Indeed the unrestricted list gives the mark at the first visit **at or after** $H_C$. On a path with an earlier hit the difference lies in $[0,1]$, even if the path makes a full lap and returns. Apply (2) and (3). There is no error dependence on $a$, no period factor and no dependence on how $L$ varies with $v$.

For another version take the long test $H$ throughout, replacing $\kappa_C$ by $\sigma$ and $\zeta_C$ by $\delta_q$. With $C>1$ fixed sufficiently close to one and $q$ sufficiently close to $1/\alpha$ from below, one may also improve $\zeta_C$ in (3)–(4) to a fixed number **above** $1-H_2(1/\alpha)$, by the longer prefix count in [LinearRecords §3](LinearRecords.md). This option uses N2710 and has ineffective onset.

## 4. Passing to ordinary means

Under the fixed-prefix renewal limits in N2673 §§3–4, **all** the means in (4) have ordinary limits for each fixed parameter and target, as do the corresponding marked pre-landing means. Here are details because a first hit before a possible return matters.

Start with the long landing $H$ and a fixed landing label $\ell$. Inputs already on the floor contribute zero limiting density. From above the floor we only need $\ell>M/2$. For an above-floor label all low-suffix representations into $\ell$ are first landings. Every earlier value exceeds $\ell$ and fails the strict test on the way to $\ell$. For a floor endpoint one must also require earlier values above $M$. The reverse inequality $y_{H-i}\ge 2^{\Delta i}(\ell-D_q)$ makes this an inspection of finitely many last steps. The representation renewal can be applied also when $\ell\le 2D_q$ by restricting to the prescribed final histories as follows.

For clarity, one may simply take $M>4D_q+4$ throughout this limiting argument. Then $\ell>2D_q$. For any smaller allowed $M$, the same proof works directly with the positive denominator $\ell-D_q>1$ in N2673 §4, replacing its coarse $\ell/2$ lower bracket. In either case, fix the first $m$ gaps read backwards from $\ell$. These determine at least the last $m$ shortcut steps, and truncate the correction in $W_H$ with error at most $D_q 2^{-(1/q-\alpha)m}/\ell$. For fewer than $m$ odd steps the number of representations through $X$ is $O_{\ell,m}((1+\log X)^{m+1})$ by (1) of EarlierVisits, on the landing family. For fixed $m$ one can pass to the limit summed over gap prefixes by the fixed-depth absolute domination in N2673 §4. Equivalently first bound the unbounded gaps by truncating the summable renewal sources there. This gives ordinary means with any finite last history and any fixed continuous mark of $W_H$. A mark at one of the last finitely many dates is also allowed by dividing out the known positive final product.

For the short rule, ignore occurrences of short labels above $L$ before or at $H$. This changes the first short label if and only if the original first one is above $L$, counting an empty retained list as a change. Its cost is uniformly small by (3). Any occurrence of $y\le L$ before or at $H$ has at most $(\log L)/\Delta$ steps left, by $H(y)=H(x)-i$ for such a visit at date $i$. Hence the first retained label, its mark and its position relative to any fixed target visit through $H$ can all be checked on a finite last history, increasing $L$ to include the target. The long landing labels themselves can be truncated by the long version of (3). This proves the assertions for the landing and pre-landing means.

For the unrestricted first-hit mark, split at $H$. A hit before $H$ has just been treated. If there is no such hit, the answer is $W_H^a M_{v,a}(\ell)$, a bounded mark with a fixed constant for each label, regardless of the subsequent orbit. Use the same truncation. This is an existence proof of the means and does not decide the continuation of a particular label. Ordinary convergence implies logarithmic convergence by partial summation. In particular the first-hit moments in [W3050 (7)](https://research-crafter.com/p/collatz/docs/W3050) can also be used in the ordinary mean, with their stated return factors on odd targets.

## 5. Returning to the long test

There is a power estimate for the cost of inserting the shorter test on **all** targets of a shell. Uniformly in $X$,
$$
  \sum_{Y\le v<2Y}\Pr_X(H_C\le\tau_v<H)
             \ll_{q,C} (1+\log Y)Y^{-\sigma\zeta_C}.                 \tag{5}
$$
Indeed, by [EarlierVisits (5)](EarlierVisits.md) the first short label $u$ on such a path is at least $Y^\sigma/2$. Its remaining time to the long landing is $H(u)=O_q(\log u)$, independently of the initial input. Sum this many visits against (3) on doubling shells of $u$. This also bounds absolute differences for the marks. It is a uniform estimate as $X$ varies, so it survives passage to the means.

[Lean](Relaunch/IncomingWindow.lean) proves the deadline, no-skip and concatenation implications for rational parameters using $r(u)=\lfloor\log_2(u^A)\rfloor/B$ with integer division. [The replay](check_incoming_words.py) checks accounting across repeated hits. No limiting claim is formalized here.
