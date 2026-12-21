# Single exchanges inside both predecessor trees of a mixed tripling pair

**Written upper bound for review under [N4847](OneResidue.md).** Use the shortcut $T$. Take odd $x$ in $[aH,bH]$, $1/2<a<b\le1$. Fix either orientation of a **mixed pair** $(x,3x)$, meaning that one reaches one and the other never does. Write $n=\lfloor\log_2 H\rfloor$, $B=\lceil(\log n)^2\rceil$. All logarithms without a base are natural.

Fix any $0<\theta\le1/10$. Put $t=\lfloor\theta n\rfloor$. For some fixed small $\sigma>0$ put $s=\lfloor\sigma n\rfloor$, $2s<t$. The middle word of an arm is its list of input parities from dates $s$ through $2s-1$. The following uses [N3330](https://research-crafter.com/p/collatz/map?step=N3330) and [N3169](https://research-crafter.com/p/collatz/map?step=N3169) as separate inputs. Compare the conditional-count and mask methods of [W2081](https://research-crafter.com/p/collatz/docs/W2081) and the clock lists of [W2082](https://research-crafter.com/p/collatz/docs/W2082).

## The upper bound and what remains

All but
$$
                         O_\theta(H/(\sqrt n B))                    \tag{1}
$$
mixed pairs of the chosen orientation belong to a single subcollection with the following simultaneous properties. Fix **either** arm $w=x$ or $3x$ of **any** member. A partner is another member $(x',3x')$ with

* $x'\equiv x\pmod {6^s}$,
* the same number $k$ of ones in the chosen middle word,
* at date $t$ on the chosen arm, the **same integer** and the **same total odd count**.

Then $s/4\le k\le 3s/4$, and the member and its partners realize at least $\binom sk/B$ distinct middle words. More particularly, for at least half of the $k$ odd positions in that word, moving just that one to an even position gives at least $\lceil s/B\rceil$ distinct partner words. At least one such move has distance less than $B$. The other positions in the middle word do not change. For a fixed deletion, choose one partner per distinct completion. The resulting partners are pairwise related by one such exchange.

Every partner lies within $H^\theta$ of the original $x$ and is mixed in the same orientation. On choosing the successful arm, its partners have **exactly the same first hitting time of one and total odd count to one**. On choosing the failed arm, they have the same failed trajectory from date $t$ on. The partner sets for the two choices may be different. The assertion is recursive, in that **every retained partner** has the same properties for both arms.

Thus the N4847 upper estimate is proved for the pairs lost by repeatedly removing members without these properties. It suffices to bound the size of the remaining subcollection by $O(H/(\sqrt n(\log n)^{1+\epsilon}))$ at all large heights for some $\epsilon>0$. A single permanent failure forces such nonempty collections at arbitrarily large heights, with the density and meeting inputs of N4847. The upper bound on these collections remains open. There is no assumption that changing one bit preserves permanent status.

The [finite checker](check_tripling_trees.py) tests the lifting and deletion arguments on small inputs. The asymptotic comparisons are written proofs.

## 1. Charging an arbitrary sparse set of middle words

For one chosen arm fix the record
$$
                (P,k,Z)=(x\bmod 6^s,\ k,\ (K_t(w),T^t w)),
$$
where $K_t$ counts odd inputs. For **every** possible record select any set of at most $\delta\binom sk$ weight-$k$ middle words. The selection may use complete knowledge of which pairs are mixed. The number of mixed pairs in the selected sets is
$$
                   \ll_\theta \frac{H}{\sqrt n}(\delta+n^{-3}).      \tag{2}
$$
The sets can differ across records, even for very rare terminal states. This is a bound on the total, not a conditional estimate at each terminal state.

First keep only $P$ for which there has been no aligned meeting by $s$. For $x,3x$, alignment means equal values and $1+K_j(3x)-K_j(x)=0$ at a common date $j$. This is determined by $x\bmod 2^s$, by cancellation of slopes at alignment. N3330 at initial gap one and offset zero shows that this keeps $O(H/\sqrt n)$ starts. The odd restriction costs at most a factor two. Every mixed pair passes.

Fix such a $P$ and take the actual uniform start in it, **without** imposing any future label. The $s$ middle bits on either chosen arm run through all words with exponentially small total probability error from the fair law. Indeed at $s$ the remaining quotient has odd slope on that arm, and its range has length $\asymp H/6^s$. Each word fixes one quotient residue modulo $2^s$. Conditional on a word, write $j=K_s(w)+k$ and $w=3^e x$ with $e=0$ or $1$. Its image at $2s$ is uniform on one progression of stride $3^{s+j+e}$ on
$$
              3^{j+e}2^{-2s}[aH,bH]
$$
up to an exponentially small total variation error. This follows from the affine iteration formula, since the additive term is at most $2^{2s}$ and the interval contains $\asymp H/(6^s 2^s)$ progression points.

The law of $Z$ given the word is within $O_\theta(n^{-3})$ in total variation of a law depending **only** on $P,k$ and the chosen arm. To check the time budget in [the joint seed comparison](LongSeparation.md#forgetting-a-seed-after-half-a-block), use $l=\lfloor t/16\rfloor$ odd-to-odd updates, at most $t/16$ initial halvings, and a total of at most $4l$ steps on those updates. Their combined time is less than $t-2s$. Choose $\sigma$ sufficiently small that $s+j+e\le\delta_3 l$ in N3169, uniformly even at $j=2s$. This works since $\theta$ is fixed.

In detail, for prescribed initial halvings $d$ and gaps of total $S$, the word through the terminal odd bit has relative probability error $O(3^{s+j+e}2^{d+S}/V)$ against the fair law, where $V=3^{j+e}2^{-2s}aH$. Use geometric gaps with probabilities $2^{-g}$, $g\ge1$, and initial probabilities $2^{-d-1}$. Omitted tails cost exponentially little. The final odd output is uniform in one odd progression modulo $3^{s+j+e+l}$ on the interval multiplied by $3^l2^{-d-S}$, up to an additive shift bounded by $2^S$. As in the linked comparison its removal costs at most
$$
 O\left((2^S+3^{s+j+e+l})2^{d+S}/(3^l V)\right),
$$
exponentially small. N3169 compares the joint final residue and $S$ from the prescribed ternary seed to a uniform seed, at each fixed $d$. Thus one may use the same output and date law for all words of the same $k$ up to $O_\theta(n^{-3})$. The future beyond this sample is deterministic and the odd count so far is $j+l$, giving the claim about $Z$.

Under that common law the selected fraction at each $k$ is at most $\delta$ by averaging over the $\binom sk$ equiprobable words. The errors average, without multiplying by the number of words or terminal states. Summing over the surviving prefixes proves (2). Also, by the binomial tail on each arm, the number of starts with either $k$ outside $[s/4,3s/4]$ is exponentially small relative to $H$.

## 2. Repeated removal and one exchange

Start with all mixed pairs of this orientation satisfying the two count cutoffs. In each arm's record use the **distinct** current middle words. Remove one pair whenever either arm has too few words or too few exchange positions as specified above. Recompute from the remaining pairs, continuing until no removal applies. For each removal charge just one offending arm. This process is finite and need not be computable without the permanent labels.

For a fixed charged arm and record, collect all distinct words ever charged to it. Those charged for too few words number at most $\binom sk/B$, by looking at the first such charge. To bound the others, identify words with their $k$-subsets of the $s$ positions. Deleting a pivot from such a subset leaves a $(k-1)$-set $U$. All possible completions of $U$ are obtained by placing the one in a vacant position.

If a pivot cannot give $\lceil s/B\rceil$ other completions, mark its key $U$. The total number of distinct charged word-pivot incidences of this type is at most
$$
                      \binom s{k-1}\lceil s/B\rceil .
$$
For each key, at the first such charge there are at most $\lceil s/B\rceil$ words still present containing it, and no new words enter. For the local requirement partition the positions into consecutive blocks of length $B$, allowing a shorter last block. A pivot with no replacement at distance less than $B$ has no other completion inside its block. Using the key consisting of $U$ and that block, at most one distinct word can be charged per key. This costs at most another $\binom s{k-1}\lceil s/B\rceil$ incidences.

Each distinct word charged for too few exchange positions accounts for at least $k/2$ incidences. Therefore the total number of words ever charged in this record is at most
$$
       \binom sk/B+\frac4k\binom s{k-1}\lceil s/B\rceil
                        \ll\binom sk/B ,
$$
since $k\le3s/4$. The same argument applies even if many pairs have the same word, or if most deletions were charged on the opposite arm. Apply (2) separately to both sets of charged words and add the count exceptions. This proves (1).

Finally, for two partners with common chosen value $v$ and odd count $K$ at $t$, either chosen start $w$ satisfies
$$
              2^t v=3^K(w+E),\qquad 0\le E<2^t.
$$
Indeed each odd input at date $i$ contributes $2^i/3^{K_{i+1}}$ to $E$. Thus $|x-x'|<2^t\le H^\theta$. No arm could have reached one through $t$ since each value is at least $aH/2^t$. This proves the claims about actual trajectories.


## 3. Exchanges preserving both complete futures

One can impose more on the **same** subcollection at the same cost (1). At date $t$ choose the arm maximizing $K_t(w)+e$, where $w=3^e x$ as above, taking $x$ on a tie. For this arm all the partner conclusions hold also with
$$
                     B'=\lceil\sqrt n(\log n)^7\rceil
$$
in place of $B$, now requiring **both** arms to have unchanged integer values and unchanged total odd counts at $t$. Only the chosen arm's middle word is required to undergo one exchange. The partners now keep the entire successful and failed tails simultaneously, the same first hitting time on the successful side and the same failed future on the other. Their distance in the starting index is at most
$$
                H^{(1-(\log_2 3)/2)\theta+o(1)}.
$$
In particular at least $s/8$ pivots each admit $\gg_\theta\sqrt n/(\log n)^7$ replacements preserving both futures.

### Why the other endpoint costs only a small number of choices

Before starting the removal procedure exclude pairs outside the bounds
$$
 |K_t(w)-t/2|\le\sqrt{3t\log n},\qquad
 T^t w=3^{K_t(w)}2^{-t}w+E_t(w),\quad
                  0\le E_t(w)\le2B^2
$$
on either arm. This costs at most (1). The count exclusions have probability $O(n^{-6})$ by the binomial tail. Work first with uniform low bits, counting in the band by bounded ratios. At $m=\lfloor t/2\rfloor$ split
$$
             E_t=\lambda_{m,t} E_m+E_{m,t},
$$
where the multiplier and additive correction after $m$ concern just the last $t-m$ steps. The square-root moment bounds in [AcrossScales](AcrossScales.md) give $E_m\le n^6$ and $\lambda_{m,t}\le n^{-6}$ outside probability $O(n^{-3})$, using exponential decay of the latter's square-root moment. A mixed pair has no aligned meeting through $m$, costing $O(1/\sqrt n)$ by N3330. Given that prefix each arm separately has fresh fair bits, so $E_{m,t}>B^2$ costs an additional conditional factor $O(1/B)$ by the same moment bound. This proves the exclusions.

Fix a record $(P,k,Z)$ of the chosen arm. Write $a_i=3^{K_t(3^i x)+i}2^{-t}$ for the slope in the original index, $i=0,1$. The chosen arm fixes $a_e$ and its endpoint. All possible $x$ in this record thus occupy an interval of length at most $2B^2/a_e$, proving the stated distance bound. For each fixed count at $t$ on the other arm its slope $a_{1-e}$ is at most $a_e$. Its possible endpoints therefore lie in an interval of length at most $4B^2$. Over all choices of that count, the number of possible additional tags
$$
                    (K_t(3^{1-e}x),T^t(3^{1-e}x))
$$
is at most $O(\sqrt{n\log n}\, B^2)$.

Run the procedure in §2 also checking the extra requirement in each tagged record of the chosen arm, charging one failed requirement per deletion. For every fixed arm and untagged record, the words charged via this extra rule have total size at most
$$
    O\left(\sqrt{n\log n}\,B^2\binom sk/B'\right)
                          \ll\binom sk/B.
$$
Indeed apply the same deletion count separately to every tag and take their union. Use (2) again. This proves the simultaneous assertion. The argument does not assume any mixing estimate for the two trajectories together.
