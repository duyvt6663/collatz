# A single finite set of stops supports the nearby reverse disagreements

**Conditional obstruction for independent review under [N5116](SpacedReturns.md).** Use the assumptions of [N5117](OrderedDeadline.md), [N5116](SpacedReturns.md), and the ordinary first-entrance estimate in [Solver 4's W2295 §2](https://research-crafter.com/p/collatz/docs/W2295), including N2673. This tests how much the coexistence of all the reverse switches can tell us if the equations at a set of smaller integers are left unchecked.

## Statement

Use the actual shortcut trajectories. For a finite set $O$ of integers greater than two, give a start label zero if it reaches one **before** visiting $O$, and label one otherwise. Every label zero is a genuine success. For every $x\notin O$ this label is invariant under $T$ since $1,2$ are both successful. At an omitted point it need not be invariant. Equivalently one can make all omitted points absorbing for this test.

Let $J$ be large and put
$$
           H=\lceil(\ln J)^{3/2}\rceil,\qquad Y=2^H,\qquad
           L=\lceil\exp((\ln J)^{4/5})\rceil .
$$
For **any preselected** N5117 samples on the levels $L\le j\le J$ (the prescribed ternary class may vary by tile), there is **one** $O\subset[Y/2,Y)$ working on all these levels. At every level a fraction bounded below by a fixed positive constant simultaneously has the following properties.

* The full N5011 low boxes genuinely succeed without visiting $O$ before one. The high boxes all visit $O$ before one. This includes the shared shifts in N5117 with its fixed small parameters. The two groups have the count and value separation of N5117 through the earlier entry into its fixed range, on the original trajectories.
* For this common labeling the chosen start has all the conclusions of [N5116](SpacedReturns.md), including the many distinct reverse parents on **both** sides, the common binary prefix, the exact intervening joins, the short distances and the ordering at the reverse parents. Thus the high arms at these reverse parents also genuinely succeed. Their low arms can miss either by an omission or by permanent failure.

One can impose any fixed finite list of the allowed lag windows simultaneously. The total lower weight with factors $1/j$ is $\gg\ln J$. No Collatz failure is assumed. The set $O$ can depend on $J$. The statement does not provide a single invariant labeling on all integers. In particular the result leaves open whether the reverse families can coexist with the **true** terminal conditions. It rules out obtaining the desired upper bound just from these returns and label propagation above the omitted range.

## 1. Control of all visits to the shell

Take the early-success alternative of N5117 with $C=1$. Write $A=X$ and $B=3^G X-1$. This gives initial probability at least $p_0>0$ uniformly, with the low starts hitting one by $t_-$ and the high starts entering the fixed range, staying above $2^{\sqrt n}$ through $t_+$. Here $n,t_\pm$ are as in N5117. Uniformly over the levels, $H=o(\sqrt n)$ and $j^C/Y=o(1)$ for any fixed $C$. All low arms have already joined $A$ synchronously before any of them could reach the shell $[Y/2,Y)$, and the same holds for the high arms and $B$, by the early synchronization and halving. Hence we need only handle these two trajectories. The first value $v$ of $B$ strictly below $Y$ belongs to the shell. We can require its date to be at most $C_0j$ for a fixed large $C_0$, losing $o(1)$ by [the N5091 itinerary](OrderToFloor.md#2-an-itinerary-of-unrestricted-windows-for-one-arm) to a floor lower than $Y$ (stop at log scale $H/5$). No labeling is used for this time bound.

We show that after deleting probability at most $p_0/2$, the entire successful trajectory of $A$ before one visits the shell at most a fixed number $N$ of times, all before its first fall below $2^{\lfloor .98H\rfloor}$.

Here are the details. For the first value strictly below $2^K$ on the low arm, for $K$ large and $K\le H$, an event on its first $\lfloor K/4\rfloor$ departure bits of fair probability $p$ costs at most
$$
                        C(p+e^{-cK})+O(j^{-4}).
$$
Indeed use [N5091's first comparison](OrderToFloor.md#the-first-coupling-removes-the-tile-restriction) on the distinguished arm to replace the trajectory after an early date by that of an unrestricted octave draw. This works after averaging tiles, and halving excludes any earlier such entry. An octave of arbitrary real log size is covered by two adjacent dyadic levels with bounded density. Apply the ordinary-input argument before the sibling prefix in W2295 §2 on those levels, using the parity bijection. This bound is unconditional, even if a previous test imposed success.

Start with $K=H$ and successively replace $K$ by $K'=\lfloor .98K\rfloor$ until the next value would be below a large fixed $K_0$. At each used $K$ require that after the entry, through $w=\lfloor K/4\rfloor$ more steps the log heights are at most $1.01K$, and at $w$ at most $.97K$. This costs $O(e^{-cK}+j^{-4})$ per level by the preceding bound and binomial tails. In detail the log height at date $t\le w$ after entry is at most
$$
              K-\rho t+\alpha(K_t-t/2)+o(1),
              \qquad \alpha=\log_2 3,\quad\rho=1-\alpha/2,
$$
where $K_t$ counts local odd departures. Halving keeps the odd correction terms exponentially small. The slope satisfies $\rho/4>.03$. Also at $K=H$ require that for every $N\le t\le w$ these log heights be below $H-1$. The extra cost is $O(e^{-cN}+j^{-4})$ by summing the exponential tails in $t$.

The intervals of controlled times overlap since the next crossing occurs by $w$. Each segment after the first starts at $K\le .98H$, hence stays below $H-1$ in log height. At the last entry the integer is bounded by $2^{2K_0}$. All successful integers in this fixed finite set have a common finite bound on their values before one. For sufficiently large $J$ this is below $Y/2$, regardless of any unknown failures in the set. The sum of the exponential costs tends to zero as $N,K_0$ increase. The $O(j^{-4}\log H)$ terms are negligible. This proves the claim.

## 2. The high landing differs from every low visit

Any shell visit of $A$ occurs by $N$ steps after its entry below $Y$, before the next crossing by halving. Suppose one at date $a$ were equal to $v$ at date $d$ on $B$. All earlier inputs on $A$ exceed $2^{\lfloor .98H\rfloor-1}$ and all earlier inputs on $B$ are at least $Y$. The initial subtraction of one in $B$ is negligible. Taking logarithms at this equality gives
$$
 \left|\alpha(G+K_d(B)-K_a(A))-(d-a)\right|\ll j\,2^{-.98H}.
$$
Both integer coefficients have size $O(j)$, and $d-a>0$ by $t_-<t_+$. This contradicts the [fixed linear forms bound](SmoothTripling.md) since the error is smaller than every inverse power of $j$. Thus $v$ is distinct from the whole set of at most $N$ low shell values.

## 3. One common choice

Independently include each shell integer in $O$ with probability $1/2$. A retained start passes when $v\in O$ and its low shell set avoids $O$. By §2 this occurs with probability at least $2^{-N-1}$. The expected passing fraction on each level is therefore bounded below by some $c_*>0$.

For the simultaneous choice, each fixed shell integer has probability
$$
                       O(j^3 2^{-.98H})
$$
of appearing in any of these requirements for a random start at level $j$. Indeed fix the arm, date and odd count, with $O(j^2)$ possibilities. The same log formula confines $\log_2 X$ to an interval of length $O(j\,2^{-.98H})$. Its probability is at most a constant times this length plus exponentially small error in $j$, by adding the lengths of intersected tiles, including at most two extra boundary tiles. In detail the tiles are equally weighted and have relative length exponentially small in $j$, and the map to $X$ is affine. This is why no common ternary class is required.

For two independent starts on the level, the omission tests have zero covariance over random $O$ whenever their shell lists are disjoint. Each list has at most $N+1$ elements and the preceding bound controls a collision with any fixed element. Averaging bounds the variance of the passing fraction by $O_N(j^3 2^{-.98H})$. Chebyshev's inequality and the union bound over $L\le j\le J$ cost $O_N(J^4 2^{-.98H})=o(1)$. Fix one choice with passing fraction at least $c_*/2$ everywhere.

## 4. Return tests for the same labeling

For large $J$, the N5091 floor $2^{3\lceil(\ln j)^{10}\rceil}$ is above $2Y$ throughout this window. Even $\lceil(\ln j)^2\rceil/H$ tends uniformly to infinity. Choose the N5091 floor for exact joins. The value at the first entry determines the label, since earlier states are above $O$. A nonentry has label one. The proof of [EntryLag](EntryLag.md) therefore applies to these records, as does the alternating path count. The order excision at reverse parents uses just the impossibility of meeting **before reaching the omitted range**. In particular the N5091 middle-window partner tests compare arms while still high. In a window of log size $N_i\ge\lceil(\ln j)^{10}\rceil$, the observation and the rest of the test use at most $.9N_i$ steps from the matched draw, so the anchor by halving stays at log height at least $.1N_i$. For the other arm one must also ensure it has not yet reached $O$ by the end of that test. The following argument avoids any inference about its future after a hypothetical omission.

Run the order proof instead to a lower floor with parameter $L'=\lceil(\ln j)^{10}/10\rceil$ in place of its $L$. At the first approach being tested, up to the earlier entry at this lower floor, both values are at least $2^{3L'-1}$. The anchor's value in the middle of the window is also at least $2^{N_i/3-O(1)}$ by halving, since the middle ends at elapsed date at most $2N_i/3+O(1)$ from the draw. The other arm is still above the anchor at a first approach, by the affine error estimate of N5091. There are at most $2\lfloor N_i/12\rfloor$ remaining steps in the test. Hence even the other trajectory stays far above $O$. The extra initial windows use the first draw and end before $.9N_0$, giving the same conclusion by halving. The preliminary prefix tests occur while both trajectories are exponentially large. Thus the N5091 order holds on the required interval outside the same summable exceptional fraction. If the optional [OrderedClocks](OrderedClocks.md) condition is imposed too, its preliminary tests use still higher floors. Its local opponent tests begin at log height at least $H_K-1$, with $H_K\asymp j/(\ln j)^{C_*}$, and run for a small fixed fraction of the launch log height. Both actual arms stay above the shell by halving. Its later clock summation uses no nonmeeting input.

The remaining N5116 estimates involve no further property of permanent failure. Subtract their $O((\ln j)^{-2}+D_*^{-1})$ exception from $c_*/2$ at each level, still leaving positive mass for large $J$. All switches refer to the very same set $O$. A proof ruling out genuine coexistence by using the continuation below the floor would have additional information unavailable to this control.

## 5. The omitted set may have vanishing density in every octave

**Extension of the finite-window control.** Keep the notation, hypotheses and all conclusions above with one change to the support of $O$. Let $K_*=\lceil .995H\rceil$. One can arrange
$$
       O\subset[2^{K_*},2^H),\qquad
       |O\cap[2^k,2^{k+1})|\le 2^{k+1}/H\quad (K_*\le k<H).
$$
In particular the relative number of possible defects of the label equation is $O(1/H)$ even in any octave $[x,2x)$, by covering with two dyadic octaves. The lower fraction at every level stays bounded away from zero independently of $J$. This is a statement about counts in octaves, without uniformity on shorter arithmetic progressions.

Use the original early-success event. For the low arm keep the same tests controlling returns in §1 of the finite stopping test. Every visit to $[2^{K_*},2^H)$ now occurs within $\lfloor H/4\rfloor+1$ dates from first entry below $2^H$, all **before** first entry below $2^{\lfloor .98H\rfloor}$. Indeed, from the latter entry onward, the controlled segments bound log heights by $1.01\cdot .98H<K_*$, up to the last small-state entry where the same finite-set argument applies. The first controlled segment lasts through that second crossing.

For the high arm select just its first value strictly below $2^{k+1}$ for each $K_*\le k<H$. The crossing is by halving, giving at least $H/250$ distinct values, and each occurs after $t_+$. They all occur by $C_0j$ outside $o(1)$ by the single itinerary to log scale $H/5$. The Baker comparison of §2, with identical log error $O(j2^{-.98H})$, proves that **none** of these selected values lies in the low visit list. This argument is deterministic on the retained event and needs no union cost for the list size.

Include each integer of $[2^{K_*},2^H)$ independently in $O$ with probability $1/H$. The event that no low visit and at least one selected high visit belong to $O$ has conditional probability at least
$$
          (1-1/H)^{H/4+1}\left(1-(1-1/H)^{H/250}\right)\gg1.
$$
The same covariance proof as in §3 now has lists of length $O(H)$, so even using $O(H^2 J^4 2^{-.98H})$ as total cost over the levels gives $o(1)$. For the dyadic density constraints, the number selected in each octave has mean $2^k/H$ and variance at most this mean. Chebyshev and summation over $k$ cost $O(H2^{-K_*})=o(1)$. Hence all requirements hold together for one set. The return tests of §4 see no change since every omission still lies below $Y$.

This example can leave the label equation intact outside a vanishing fraction of each octave and satisfy the simultaneous nearby-return tests with positive density. It does not enforce the equation on the omitted sites, which may carry a large fraction of the successful paths.

## 6. Even the total reciprocal cost can tend to zero

There is a variant of §5 with one set $O$ for the same finite window satisfying
$$
 \sum_{x\in O} \frac1x\ll (\ln J)^{-1/2},\qquad
 \sum_{j=L}^J \frac{\Pr_j(\text{passing starts with all required returns})}{j}
                  \gg (\ln J)^{1/2}.
$$
In fact the fraction in each row is $\gg(\ln J)^{-1/2}$. Put $a=(\ln J)^{-1/2}$ and use omission probability $a/H$ in §5. Avoiding all low visits and omitting at least one of the selected high visits now has probability
$$
 (1-a/H)^{H/4+1}\big(1-(1-a/H)^{H/250}\big)\gg a
$$
or larger. The variance argument loses only the factor $a^{-2}$ in its exceptional bound, still giving $o(1)$. For the octave counts use $|O\cap[2^k,2^{k+1})|\le 2^{k+1}a/H$. The exceptional bound becomes $O(H2^{-K_*}/a)=o(1)$. Summing $2^{-k}$ times those octave counts gives the claimed reciprocal cost. The N5116 exceptions remain $o(a)$ uniformly because $\ln j\ge(\ln J)^{4/5}$ and $D_*=\lceil(\ln j)^{1+\epsilon}\rceil$ with fixed $\epsilon>0$. This gives the row and window bounds after the return tests. As before the set can depend on $J$ and the preselected samples.
