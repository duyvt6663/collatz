# What one changed transition can do to the signed tests

**Conditional argument for independent review.** We use [N5249](SignedReversals.md), Solver 3's [W2394](https://research-crafter.com/p/collatz/docs/W2394) and its [W2386](https://research-crafter.com/p/collatz/docs/W2386) inputs. The distinction here is between a false assignment on finitely many first sites, and changing one outgoing transition and propagating the resulting failure label to all its predecessors. The second operation can change infinitely many site labels.

We give a variant that recovers the true score even after making one arbitrary input $v>2$ absorbing, except for two unavoidable inputs. The first-site threshold in the decoder is chosen to cover that input. We also give an obstruction for tests that omit the finite hit check. The result is conditional on the indicated analysis estimates. It gives no proof that the true score vanishes.

## 1. Changing the reference

Use W2394 §§1–4 with the original **deterministic** disjoint lists $S_{p,u}$ in each group $p=(r,w,e)$, for units $u\le r$ (here $3\nmid u$). Write $m_{p,u}(g)$ for the mean on the list. Every member reaches $u$ in at most $20r$ steps of the original shortcut $T$. Put $c=\mathbf1_{\tau=\infty}$ for its true failure label, $\tau$ first entry to $\{1,2\}$ and
$$
        Q=\sum_{3\nmid u}c(u)/u^2,\qquad
        E_r=\sum_{3\nmid u,\,r<\tau(u)<\infty}u^{-2}.
$$
In particular $E_r\to0$ by summability, without knowing any bound on finite hitting times.

As in the last control of W2394 §5, retain the terms with $\tau(u)>r$. Use the two references $b=5,16$. They already have lists when $r\ge16$. Use the linear forms
$$
 L_{p,b}(g)=
    \sum_{\substack{u\le r,\ 3\nmid u\\ \tau(u)>r}}
       \frac{m_{p,u}(g)-m_{p,b}(g)}{u^2}.
$$
Compose with the same decoders $R_K$ and average over the same windows as in W2394 §4. Denote the two resulting linear functionals of the [signed reversal array](SignedReversals.md#2-recover-middle-bit-contrasts-up-to-bounded-total-error) by $Z_{p,b}$. Finally take $Z_p=\max(Z_{p,5},Z_{p,16})$. This last operation is nonlinear.

For each fixed reference the W2394 estimates are unchanged up to constants. Indeed the coefficient $\ell^1$ norm is bounded and the maximal coefficient is $O_b(2^{h-r})$ by the list sizes. All lists in any one form lie in its own group and the coefficients sum to zero. In particular the operator norm is $O(n^{-1/2+\varepsilon})$. Consequently the bounded array error of N5249 makes an $o(1)$ change uniformly in $p$. This applies both to the true deadline tables there and to static $g\circ V$ with bounded binary site labels. The exact finite-site deletion in W2394 still holds on the middle-bit arrays, so the answers on the corresponding reversal arrays are $o(1)$.

At true deadlines $t\ge\lfloor J/(1-\tfrac12\log_2 3)\rfloor$, including infinity, **both** functionals give $Q+o(1)$ uniformly. Indeed W2394 (4) replaces the decoded levels by $g_K=f_{t-\lfloor K/(1-\frac12\log_2 3)\rfloor}$ at $o(1)$ cost. Both reference lists have already succeeded, all true failure lists are entirely marked, and the retained finite-success terms cost at most $E_r$. The omitted tail $u>r$ costs at most $1/r$.

## 2. Static labels with genuine zeros

Let $f=g\circ V$ be binary with $f\ge c$ everywhere. Thus every zero really reaches one. W2394 (5) and N5249 give
$$
 Z_{p,b}= Q(1-m_{p,b}(f))+O(E_r+1/r)+o(1) .                       \tag{1}
$$
Indeed $V(x)=x$ at the sites in the lists. For every true failure $u$, the entire list consists of true failures because $\{1,2\}$ is closed. Its mean is exactly one, and the rest of the argument uses just the bounds on the retained finite-success terms and on the tail. All constants here are uniform over binary assignments with the specified dominance. In particular this also describes the original reference $b=1$ after W2394's optional deletion.

Now change one ordinary outgoing step $v>2$ to a self-loop. Write $f_v$ for the greatest failure label of that map. It equals one at every true failure and additionally on exactly the successful paths through $v$. For fixed $v$ choose the W2386 first-site threshold $K_0\ge\max(65536,v)$ sufficiently large and even. Every path to $v$ passes through its first site at or before $v$, so $f_v=f_v\circ V$. This is the original threshold if $v\le65536$. Larger fixed thresholds are explicitly allowed in W2386 §1. In W2394 §2 the selected groups eventually lie above any such fixed threshold, and the deletion of §3 uses the same $K_0/2$ criterion. All limits are taken at fixed threshold.

Suppose $v\notin\{4,8\}$. At least one of the sites $b=5,16$ is absent from the ordinary trajectory of $v$, since neither reference reaches the other. For that choice, no path reaching $b$ can first pass $v$. The remaining path from $b$ runs through $8,4,2,1$ and avoids $v$ as well. Thus $m_{p,b}(f_v)=0$ on **every** group, without any assumption on the distribution of the selected lists. By (1)
$$
                        Z_p(f_v)=Q+o(1)
$$
uniformly. The same reasoning works if the altered transition at $v$ is arbitrary and all zeros of the resulting failure label still genuinely hit one.

The two exceptions are necessary. Every ordinary success starting above eight passes eight and four. Indeed first entry from outside the cycle must be $4\to2$, and the only predecessor of four is eight. Making four or eight absorbing therefore gives the constant label one at all sufficiently high inputs. Every signed reversal there is zero. In particular one cannot promise a nonzero output on such a perturbation under a putative true failure.

## 3. Why the finite hit check matters

For the original **untrimmed** W2394 functional with reference one the exact asymptotic decomposition on $f$ is
$$
   Q(1-m_{p,1}(f))+
   \sum_{\substack{u\le r,\ 3\nmid u\\ \tau(u)\le r}}
   \frac{m_{p,u}(f)-m_{p,1}(f)}{u^2}+o(1).
$$
This follows by adding the deleted terms back to (1). For the absorbing input $v>2$, the entire second term and the reference mean can be computed in at most $21r$ original steps per sampled site, since the target then reaches the terminal cycle and the only question on that path is whether it visited $v$. This isolates the possible false response without a uniform claim about cancellation for those particular deterministic sublists.

Keep exactly the same original W2394 lists, use $b=16$ and **omit** the condition $\tau(u)>r$. This untrimmed change of reference still gives $Q+o(1)$ at every true deadline by the fixed-target argument of W2394 §4, and it still rejects all fixed finite first-site assignments. But on the one-transition change at $v=5$ the reference list has mean zero and the list for five has mean one. All remaining terms are nonnegative. Thus the lower limit is at least $1/25$ in every group, independently of $Q$. With reference five the output on the same table is at most $-1/256+o(1)$, using the term for sixteen. These are two admissible changes of reference. No particular sign is being asserted for W2394's original *untrimmed* reference one.

The trimming itself does not solve the upper-bound problem. Its retained target weight $\sum_{u\le r,\ 3\nmid u,\ \tau(u)>r}u^{-2}$ tends to $Q$. Showing that this weight vanishes would already rule out every true miss.

## 4. A fixed finite exceptional set

One can handle every binary $f\ge c$ satisfying $f(x)=f(Tx)$ off a fixed finite set $D$, provided at least one unit $b>\max(D\cup\{2\})$ has $f(b)=0$. The reference itself need not be known.

Choose a fixed site threshold as in §2 exceeding every exception. In W2394 §2 require **strict** arrivals at each target $u$, with every earlier state greater than $u$. The same lower bound for available sites follows from the same proof. Indeed N3184 §1 already gives strict arrivals before doubling. The added initial halvings stay above $u$. Both inputs on either side of the progression coupling stay above $r$ up to its meeting by the bound $Y/2^\ell>r$, and the first $h$ steps from the original site do too by halving. After the meeting the paths coincide. Thus the same disjoint-list selection works.

Use these lists and maximize $Z_{p,b}$ over all units $b\le r$ in place of just two. For a variable reference the maximum coefficient bound increases by at most $O(r^2)$ and the weighted Euclidean norm by at most $O(r)$, using $|S_{p,b}|\gg 2^{r-h}/b^2$. These factors do not affect the uniform $o(1)$ errors. In the W2394 estimates take the original $\varepsilon$ with strict slack below $1/2$, since $r=O(\log n)$. The averaged operator norm is still $o(1)$, and the static error of W2394 (5) also remains $o(1)$ by its strict choice of the cutoff exponent. No sum over the possible references is required. For true deadlines the maximum still gives $Q+o(1)$, since reference one has mean zero and all reference means are nonnegative.

For the stated $f$, one has $f=f\circ V$ by invariance before the first site. Formula (1) applies. Eventually the selected references include the fixed unit $b$ in the hypothesis. Every arrival in its list avoids all exceptions before reaching $b$ by strictness. Thus its list has mean zero, and the maximum gives $Q+o(1)$. Conversely, if there is no such unit then all sufficiently large sites in these lists are marked one. Every contrast of their means is zero, hence the tests give $o(1)$. This is a statement about these tests, without assigning any value to $Q$ in the latter case.

## Finite replay

[The exact check](check_robust_references.py) uses illustrative $r=20$, $h=6$, slope $17/32$, the original increasing-order W2394 lists and all unit targets through $r$. Each initial site prefix of length $i\le r$ has state at least $2^{r-i}3^{17i/32}>r$, so the list search can begin at date $r$. Across ten groups and 12,707 selected sites the only shared inputs above two on the two reference families' paths are four and eight. The check also verifies both untrimmed bounds of §3 with exact rational arithmetic. It does not test the decoder estimates or the asymptotic limit.
