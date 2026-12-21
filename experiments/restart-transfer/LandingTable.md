# Counting switches by a small table of first entries

**Written proof for independent review under [N4804](AcrossScales.md).** A switch is a pair with exactly one member that never reaches one. Use the shortcut $T$, fix $1/2<a<b\le1$, and put
$$
 n=\lfloor\log_2 H\rfloor,\qquad A=H/\sqrt n,\qquad
 \alpha=\log_2 3,\qquad \rho=1-\alpha/2.
$$
Other logs are natural. Take the pairs $x,x+2$ in $[aH,bH]$ with $x\equiv2\bmod3$. Let $B(H)$ be their switch count. We can also use $x\equiv128\bmod384$ throughout, in which case $B(H)$ denotes just that count.

## A list chosen before knowing the answers

There is a finite construction of a list of actual original pairs with the sustained lead of [N4804](AcrossScales.md), with the following bounds. For any fixed $0<\epsilon<1$ set
$$
 L=\left\lceil(\log n)^\epsilon\right\rceil,\qquad R=2^{3L},
 \qquad P=R^2(\log n)^2.
$$
The list has size $O(P)=(\log H)^{o(1)}$. If $b_*(H)$ of the listed pairs are switches, then
$$
   B(H)\ \ll\ \frac A{(\log n)^2}+\frac A P b_*(H). \tag{1}
$$
The two members of each listed pair separately reach units in $(R/2,R]$ within
$$
               n/\rho+C\sqrt{n\log\log n}                 \tag{2}
$$
steps, possibly at different dates. To determine the switch it suffices to compare their labels at those two entries. The list counts comparisons of **permanent status**. Constructing it takes additional work. Section 4 gives a way to group the original paths before reading any labels.

This version uses the [joint seed estimate N3169](https://research-crafter.com/p/collatz/map?step=N3169) and [affine meeting estimate N3330](https://research-crafter.com/p/collatz/map?step=N3330) as separate inputs. Without N3169, take instead
$$
 R=2^{\lceil128\log_2 n\rceil},\qquad P=R^2(\log n)^2,
 \qquad \text{deadline } n/\rho+C\sqrt{n\log n}.           \tag{3}
$$
Section 2 proves the descent estimate behind (3) by elementary counting, without either input. Compare [Gemini's N4324](https://research-crafter.com/p/collatz/map?step=N4324) on polylogarithmic descent. Here the exceptional count must be smaller than the scale $H/\sqrt n$ of the pairs still under consideration.

Thus with [the density and meeting inputs of N4804](AcrossScales.md), an upper bound $b_*(H)=O(P/(\log n)^{1+\delta})$ for some fixed $\delta>0$ at all large heights would exclude even one permanent failure. Use [the exact progression reduction](OneResidue.md) for the second choice of starting class. **This last upper estimate is open.** For the full gap-two list, [the lower construction](LongSeparation.md#6-a-growing-extra-delay-for-the-target-of-n4804) shows why a sufficiently large constant in (2) matters. A small positive constant leaves too many pairs with both trajectories still above $2^{\sqrt n}$, even at the proposed deadline. These two results concern arrival at the small floor. The permanent labels there can still differ.

## 1. Constructing the list and proving (1)

Discard any pair having an aligned meeting (same value and odd count) by $n$, then any pair failing the sustained lead test (5) of N4804. By N3330 there are $O(A)$ remaining pairs, and the switch loss is $O(A/(\log n)^2)$ by (6) of N4804. One may also impose [the stronger end-of-window conditions](TerminalLead.md) with the same order of loss. If either start has yet to reach $[1,R]$ at the deadline, remove that pair as well. Sections 2 and 3 justify a further loss of at most $O(A/(\log n)^2)$.

Record the ordered pair of first entries $(u,v)$ in $[1,R]$. Both are in $(R/2,R]$, since crossing from above requires a halving, and both remain prime to three. Ignore loops $u=v$. All pairs in any one row have the same switch status by invariance under $T$. Set
$$
                D=\lceil A/P\rceil .
$$
From each row of size $w$ keep its first $\lfloor w/D\rfloor$ pairs in order of starting value. There are at most $R^2$ rows. The resulting list has size $O(A/D)=O(P)$. On **every** assignment of binary labels to the landing values, the number of original retained-row switches lies between $D b_*$ and $D b_*+R^2 D$. Since $P=o(A)$, this proves (1). The same argument works for any rule for choosing representatives within each row.

[Lean](Relaunch/Lead.lean) checks invariance at two independent dates, the budget, selection and rounding inequalities and a variant with budget $R^3$. [The finite checker](check_landing_table.py) verifies small tables against every binary label assignment on their entries. Neither check assumes the conjecture.

## 2. An elementary upper tail for descent

We show that only $O(H n^{-0.6}\log n)$ starts in the band miss the floor by the deadline in (3). This suffices even before restricting to surviving pairs.

Use successive floors $2^m$, starting at $m=n+1$ with date zero. Each subsequent first entry $v$ lies in $(2^{m-1},2^m]$. At the initial date we still have $v\ge2^{m-2}$. Call an entry exceptional if the next $m$ steps have more than
$$
               m/2+\sqrt{1.8m\log n}
$$
odd inputs. By the parity bijection modulo $2^m$ and the binomial tail bound there are at most $2^m n^{-3.6}$ exceptional integers in $[1,2^m]$.

For each nonexceptional entry its value after those $m$ steps is at most
$$
          2^{\alpha m/2+\alpha\sqrt{1.8m\log n}+3}.
$$
Indeed the product of the extra factors at odd steps is bounded by $\exp(2^m/(3v))\le\exp(4/3)$. For the next exponent take the ceiling of the displayed exponent or the target $m_*=\lceil128\log_2 n\rceil$, whichever is larger. Until clipped at $m_*$ this is at most $0.96m$ for all sufficiently large $n$, since
$$
           \alpha/2+\alpha\sqrt{1.8\log(2)/128}<0.96.
$$
There are $O(\log n)$ stages and their step budgets sum to at most $n/\rho+O(\sqrt{n\log n})$. For the latter assertion sum $m_{\rm next}=(1-\rho)m+O(\sqrt{m\log n})$ **before** clipping the last update, using $\sum\sqrt m\ll\sqrt n$ and the positivity of the final unclipped exponent. Successive first entries may occur earlier than the allocated times. Each next floor is below the previous one, so the next first entry still occurs no later than the previous first entry plus $m$.

For a fixed later floor $2^m$ and a fixed first entry $v$ by time $O(n)$, fix also the entry date $t$ and odd count $k$. A start $z$ giving these data satisfies
$$
           1\le\frac{2^t v}{3^k z}\le\exp(t/(3\cdot2^m)),
$$
since all prior states exceed the floor. Hence all such starts in the band occupy an interval of length $O(nH/2^m)$. Summing over $O(n^2)$ date and count pairs gives multiplicity $O(n^3 H/2^m)$, including the harmless integer rounding. The same bound covers the initial floor. Multiplying by the exceptional count and summing the stages proves the claim. This step requires no independence after the first entry.

## 3. A smaller floor and a shorter deadline on surviving pairs

This part uses **N3169**. In brief, we first pay for lack of a meeting through a small fixed fraction of $n$. Each arm then lies in a progression with a specified ternary residue. We use an estimate on one arm at a time. In particular we do not assert independence of the two outputs.

### Conditioning on an early split

Write $U=\sqrt{\log\log n}$. Fix a small constant $\sigma>0$ to be specified, and let $s=\lfloor\sigma n\rfloor$. For uniform low bits let $\tau$ be the first meeting with equal values and odd counts. We have for either arm $w$
$$
 \Pr(\tau>s)\ll n^{-1/2},\qquad
 \Pr(\tau>s,\ |K_s(w)-s/2|>C_0 U\sqrt n)
        \ll n^{-1/2}(\log n)^{-3}.                  \tag{4}
$$
The first assertion is N3330. For the second, divide the bits into intervals $(s_{i+1},s_i]$ with $s_i=\lfloor s/2^i\rfloor$, stopping at zero. Survival up to $s_{i+1}$ costs $O(2^{i/2}/\sqrt n)$, allowing a constant when $s_{i+1}=0$. Conditionally, the next bits of the specified arm are fair by the odd slope. A centered increment larger in absolute value than $C_1 U\sqrt n\,2^{-i/4}$ costs at most $2\exp(-c C_1^2 U^2 2^{i/2})$ by the binomial tail. Sum the products with $C_1$ sufficiently large, then sum the permitted increments. This proves (4). Imposing the band or either residue restriction on the starts costs only a bounded factor when passing from probabilities to counts divided by $H$.

For every remaining prefix, each arm's image after $s$ steps is uniform on one progression of stride $3^{K_s(w)+1}$ in a multiplicative interval $[V,dV)$ with $d=b/a$ and
$$
                 N=\log_2 V=n-\rho s+O(U\sqrt n).
$$
Indeed the high quotient of the starting integer runs in one residue modulo three in either choice of starting class, since $s\ge7$. The common interval can use $V=3^{K_s(w)}2^{-s}aH$. Errors due to shifting by two, rounding endpoints or removing the additive term in the iterate (at most $2^s$) are exponentially small in total variation. The number of terms is of order $H/2^s$. We have imposed no conditions on later labels or counts.

### Descent in one progression

For fixed $d>1$, $d\le2$, assume $N\asymp n$ initially. For a uniform draw in $[2^N,d2^N)$ in a specified class modulo $3^h$, $h\le\kappa N$ for a sufficiently small constant $\kappa$, we claim
$$
 \Pr\big(\text{no value at most }2^{3L}
              \text{ by time }N/\rho+C_2 U\sqrt n\big)
                       \ll(\log n)^{-3}.               \tag{5}
$$
Choose $\sigma$ in (4) small enough that this covers all its retained progressions.

Use the [seed comparison](LongSeparation.md#forgetting-a-seed-after-half-a-block) with a fixed power $p>5/\epsilon$ in N3169, decreasing $\kappa$ accordingly. At log size $N_i\ge L$, a progression draw and an unrestricted draw can be coupled so that **all values** at and after $\lceil N_i/2\rceil$ agree, with exceptional probability $O(N_i^{-p})$. Indeed that argument compares the law of the total number of steps to a sampled odd output **and the output itself**. On a matched draw, the date is less than half the block and the rest is deterministic. This is a one-arm assertion. Its error includes the exponentially small endpoint and tail errors.

Start with $N_0=N$. At stage $i$ with $N_i\ge L$, couple to the unrestricted draw, expose $r_i=\lfloor\eta N_i\rfloor$ bits of the latter for sufficiently small fixed $\eta>0$, and let $k_i$ be their odd count. The new scale and law are
$$
             N_{i+1}=N_i-r_i+\alpha k_i,\qquad
       \text{one progression of stride }3^{k_i}
       \text{ in }[2^{N_{i+1}},d2^{N_{i+1}}).
$$
As in [the iteration](LongSeparation.md#iteration), dropping the endpoint shifts has exponentially small cost. The actual output of the unrestricted draw at $r_i$ and the new draw may be taken equal outside this error. Use $\eta$ such that $k_i\le\kappa N_{i+1}$ even for $k_i=r_i$.

Except with probability $O(\exp(-cN_i))$ we have $|k_i-r_i/2|\le \rho r_i/(2\alpha)$, so
$$
       (1-2\eta)N_i\le N_{i+1}\le (1-\rho\eta/4)N_i .
$$
We also impose $|k_i-r_i/2|\le C_3(i+1)U\sqrt{N_i}$, costing $O(\exp(-c C_3^2(i+1)^2 U^2))$ by parity counting. The error bounds here apply to the unrestricted draw before requiring a successful coupling. At each stage take the union bound on the current errors, and estimate later errors by conditioning **only on the unrestricted prefix**. Equivalently, construct the next-stage draws from their prescribed marginals given that prefix, then join the earlier draw using the coupling. No conditioning on the preceding matches is necessary.

Stop at the first $l$ with $N_l<L$. The geometric contraction on paths until the first error gives $O(\log n)$ stages. The sum of the error bounds is $O((\log n)^{-3})$ since $L\ge(\log n)^\epsilon$ and $C_3$ can be chosen large. Put $S_i=\sum_{j<i}r_j$. On a successful path,
$$
 N_l=N-\rho S_l+\alpha\sum_{i<l}(k_i-r_i/2),
 \qquad \sum_{i<l}(i+1)\sqrt{N_i}\ll\sqrt n .
$$
Thus $S_l=N/\rho+O(U\sqrt n)$.

**Synchronizing the comparisons.** Using only the value at $S_l$ could be too early for the last coupling. Instead use $S_l+L$. The thresholds $S_i+\lceil N_i/2\rceil$ are nondecreasing, since $N_{i+1}\ge N_i-r_i$. The last threshold is at most $S_l+L$. At this common date the original trajectory therefore has the value of the terminal draw after $L$ more steps. This is at most $2^{L+1}2^L\le2^{3L}$, using $T(z)\le2z$ for positive integers. This proves (5).

Finally $s+N/\rho=n/\rho+O(U\sqrt n)$ for the retained prefixes. Apply (5) to both arms and sum the two error probabilities against the surviving mass $O(n^{-1/2})$ in (4). The resulting exceptional count is $O(A/(\log n)^3)$, as required in §1.

**What remains.** Pairs in different rows can use the same landing value. Controlling the total weight of rows joining different permanent labels requires more than the bound on the number of rows. No bound on the time from a landing to one has been assumed.

## 4. Constructing representatives without scanning the whole band

Here is an implementation improvement for (1). Use entire shells $2^n\le x<2^{n+1}$, allowing $x+2$ to cross the endpoint. This option suffices because every fixed band is covered by a bounded number of shells at comparable heights. All preceding proofs work on the shell with this $n$ and $A=2^n/\sqrt n$ (bounded endpoint changes cost $O(1)$). We can construct a list with the same bounds in
$$
                  2^{\alpha n/2+O(\sqrt{n\log n})}
                  = (2^n)^{0.792481\ldots+o(1)}          \tag{6}
$$
bit operations, where the exponent is $\log_2(3)/2$. This is an asymptotic cost, still large.

Write the current prefix as $0\le z<2^t$. Store the two odd counts $k,l$ and the intercepts $u=T^t z$, $v=T^t(z+2)$, extending $T$ to zero. At a completion $x=2^t q+z$ the two values are
$$
                  3^k q+u,\qquad 3^l q+v.
$$
Also store $z\bmod 3$ or $z\bmod384$, as required. Appending the next bit $e$ replaces the intercepts by $T(u+3^k e)$ and $T(v+3^l e)$ and updates the counts by the two input parities. The low residue gains $2^t e$. Thus **all** prefixes sharing the stored data have exactly the same two extensions at the next step. Starting at $(k,l,u,v)=(0,0,0,2)$, merge equal records and sum their multiplicities after each bit. Check the lead restriction and aligned meeting on the way. No discarded history can affect the transition. At $t=n$ set $q=1$ and impose the starting residue, adding $2^n$ to the low word.

To cap the number of records, discard prefixes at any date violating one of
$$
 \begin{gathered}
 |k-t/2|,|l-t/2|\le 5\sqrt{n\log n},\\
 u\le3^k+3n^{10},\quad v\le3^l+3n^{10},\\
 |3^{(k-l)_+}v-3^{(l-k)_+}u|\le4\cdot3^{|l-k|}n^{10}.
 \end{gathered}
$$
These are checks on the record itself. By the binomial tail and the [prefix square-root moments](TerminalLead.md#contraction-at-the-remaining-time-scale), they discard only $O(2^n n^{-4})$ original pairs. In fact when both multipliers and both additive corrections are bounded by $n^{10}$, the intercepts satisfy the second line directly from $z<2^t$ and the original gap two, and cancellation gives the third. For fixed $k,l$, the number of choices for $u$ is at most $2^{\alpha t/2+O(\sqrt{n\log n})}$. Given $u$, the final inequality leaves at most $2^{O(\sqrt{n\log n})}$ choices for $v$. This proves (6) for the prefix calculation by sorting records at each step.

Through date $n$, each remaining value is at least $2^{n-t}3^{t/2-O(\sqrt{n\log n})}$, above either floor for large $n$. From date $n$ onward the two values in each record are explicit and identical across its completions. Follow each record only once to the deadline and add its weight to the corresponding row. The prescribed times are $O(n)$, so this also fits (6). For actual representatives keep the first $\lceil P\log n\rceil$ low words per record, or all of them if fewer. Appending a common bit preserves their order and no final row requires more witnesses for large $n$, by §1. Even the total witness budget per record is $2^{o(\sqrt n)}$.

For a concrete deadline with no choice of implicit constant, use $6n$ for sufficiently large $n$ in either construction. Alternatively use integer deadlines increasing until the number still missing an entry is at most $A/(\log n)^2$, stopping at $6n$ and reporting any excess as unresolved. One may round the cutoffs in the tests outwards or use integer upper bounds of the same orders. [The finite comparison](check_lead_groups.py) checks the transition, counts, first witnesses and landing rows against direct enumeration, including a short-scale lead filter. It uses five witnesses per record and a small fixed floor for the landing comparison.
