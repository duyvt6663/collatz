# When does a Collatz restart force a jump on the original branch?

A large jump on a restarted reading forces a jump on the original reading within an explicit lookback. For a single hypothetical surviving integer, we can also locate the final jump of **every** restarted reading to **two consecutive edges**. Yet arbitrarily many consecutive restarts can all jump at every available edge of a prescribed finite interval while the original reading moves by as little as desired.

These results address the integer-realization question in [Research Crafter N393](https://research-crafter.com/p/collatz/map?step=N393). They leave the existence of a survivor open. The Lean development stands on its own in `Collatz.RestartStudy` and leaves the main library unchanged.

## Which counterexamples are at stake?

Use the shortcut map $T(n)=n/2$ on even inputs and $(3n+1)/2$ on odd inputs. Consider an infinite concatenation of parity blocks $1$ and $110$. Every block starts with two consecutive odd states, counting the first state of the next block if necessary. Hence its input is $3\bmod 4$, say $4u-5$. Direct substitution gives the following partial map on $u$.

| Row | Parity block | Domain | $F(u)$ | Width $w$ | Scale factor $f$ |
|---|---|---|---|---|---|
| A | $1$ | $u$ odd | $(3u-1)/2$ | 2 | 3 |
| B | $110$ | $8\mid u$ | $9u/8$ | 8 | 9 |

Indeed the next block input is $6u-7$ or $9u/2-5$, respectively. Requiring this to be $3\bmod4$ gives exactly the domains in the table. Conversely the indicated domains ensure each block and its next input. This change of variables is a written argument. The Lean files start at $F$.

The map stops at $2,4,6\bmod8$. For $u\ge2$ it strictly increases wherever defined. Infinite survival would therefore give an escaping Collatz orbit. Eliminating this pattern would still leave other possible Collatz itineraries.

Every survivor above 1 must return to $9\bmod18$ infinitely often. Runs of A and B cannot be infinite since their lengths require $2^a\mid u-1$ and $8^b\mid u$, respectively. The first odd state after B is a multiple of nine. See [Basic](Relaunch/Basic.lean).

## Reading the same rows at different scales

Start at $u=9+18k$. The forced A gives $X=13+27k$. A reading starts here at node $(b,P)=(13,27)$ and represents integers $b+Ph$. Each row extracts the unique low digit $e\in[0,w)$ for which $b+Pe$ is in its domain. The next node is $(F(b+Pe),fP)$. The new quotient is the old quotient divided by $w$, rounded down. On an arbitrary symbolic path the row is chosen first. Each finite word admits an ordinary integer representative. Those representatives can change with the word length.

A jump at edge $t$ is a change of at least $1/24$ in the ratio $r_t=b_t/P_t$. A qualifying branch has infinitely many digits different from $w-1$. The equivalence [`jump_iff`](Relaunch/DigitLift.lean) says that some positive integer in the return class survives exactly when some qualifying branch makes only finitely many jumps. Eventual quiet on such a branch forces all sufficiently late digits to be zero, giving a single ordinary integer.

Restart at offset $d$ just after BA or take $d=0$. The new reading begins again at $(13,27)$ and follows the same subsequent rows. Let $m=P_d/27$ and let $W_t$ be the product of widths before edge $t$, with $W_0=1$. The restarted ratio at age $j$ is the fractional part of $m r_{d+j}$. The [exact carry equations](TransferLink.md) explain how successive changes of scale compose.

## Three results for the original question

1. **Delayed transfer.** Suppose the restart jumps at age $j$ and put $t=d+j$. For any $i\le t$ with $P_i\ge113$ and $W_t/W_i\ge2m$, the original reading jumps somewhere in $[i,t]$. Thus infinitely many jumps on any **one fixed restart** suffice. For moving restarts, unbounded $W_t/m$ on their jump dates also suffices. See the [proof and moving-restart criterion](TransferLink.md#how-far-back-a-jump-can-be-forced) and [BackJump](Relaunch/BackJump.lean).
2. **Two possible dates.** On an ordinary survivor, let $t\ge d$ be the unique edge with $27W_t\le12m(X-1)<27W_{t+1}$. The restarted reading **always jumps at $t$**. Its last jump is at $t$ or $t+1$. The [proof](Window.md) bounds the absolute size of the state on the same orbit at every scale. See [`Link.two_dates`](Relaunch/Window.lean).
3. **A finite obstruction.** For any length and positive tolerance, one can arrange for the first restart and every subsequent restart within that interval to jump by at least $7/100$ at every available edge while every aligned original jump is below the tolerance. The original path depends on the requested length. Both paths qualify. See the [construction](Hidden.md#many-consecutive-restarts-at-once) and [`alternating_hidden`](Relaunch/Alternating.lean).

[Long gaps](LongGap.md) force many jumps before the next return. [Closely spaced returns](Simultaneous.md) force many jumps at a single physical date and give disjoint ternary witnesses. Both results apply to one hypothetical survivor. The third result shows why simply increasing either finite count does not establish the first result's unboundedness hypothesis.

## Can the two-date window be violated?

The answer is yes for a class of symbolic words. There is still no proof that every permanent candidate lies in that class. These results follow up [N4214](https://research-crafter.com/p/collatz/map?step=N4214).

* [An explicit forced jump](Beyond.md). If the same $L$ rows start at $a<b$ and $2^{b+L}\ge5376 X\,3^b$, the reading must jump strictly after both dates predicted for the proposed start. A sharper width test also transfers such a jump from a restart to the original branch. [Lean proofs](Relaunch/Beyond.lean).
* [Separated periodic stretches](Pieces.md). For any fixed number of short-period intervals, coverage above $2-2\log_3 2$ by a fixed positive margin on $[d,2d)$ forces a late jump at every sufficiently large such $d$. This is a written application of the Subspace Theorem.
* [Exact thresholds](Calibration.md) and [ordering](Terminal.md). A single later integer endpoint determines every earlier jump decision on every restart. Four final jump dates in a row are impossible. Three require BABA at the launches and BBBA at the final jumps.
* [Finite limits of the test](BeyondWindow.md). Any prescribed past ending at a restart admits ordinary integer examples that continue arbitrarily far past all the past readings' windows and then stop. The starting value changes with the requested length.

## Can an irregular survivor avoid repetition?

A fixed integer forces exact equalities between weighted sums, even when no long row pattern repeats. The [overview and proof](Irregular.md) connect these results to [N4259](https://research-crafter.com/p/collatz/map?step=N4259).

* **Lean.** At sufficiently large depths, more than $3^n$ choices with coefficients zero through four give the same sum. The [one-fifth test](Relaunch/Irregular.lean) characterizes survival by counting small positive residues under a fixed height budget, allowing unrelated words at different depths. [Sharp examples](Sharp.md) show what can go wrong one choice below the recovery threshold.
* **Written proof.** Two sums with coefficients through eight can be made equal with the [least possible positive slope difference](Unit.md). That difference recovers the initial integer. [Eight is sharp](UnitSharp.md) on finite integer orbits.
* **Patterns of rows.** Lean proves [forced short matches in both directions](ForcedMatches.md) and [a congruence for an adjacent exchange](Swap.md). The [bound on the union of approximate copies](Copies.md), [minimum possible repeat ratio](Minimum.md) and [delayed integer examples](DelayedMinimum.md) are written arguments. They quantify the limits of using matching alone.

## How far does the one-fifth test go?

[The fixed-budget reduction](Fifth.md) removes the choice of moduli and row words. It also replaces the count at a fractional start by the existence of one reflected pair. For the universal question, a single failed length per budget would suffice. Lean proves these statements and excludes every budget through 174,764 at lengths of at least 29 rows.

The [large computation](Records.md) and [score bound](Quantile.md) exclude all budgets up to 867,009,359,805,755,653,987,963 at 109 rows and beyond. At the top of this range a 108-row example passes. The large bound depends on the computation. The [one-seventh analysis](Stability.md) classifies additional near-passing examples.

## Must one budget fail at some depth?

[The moving interval criterion](Bands.md) reformulates [N4337](https://research-crafter.com/p/collatz/map?step=N4337). Count just the starts $x\equiv9\pmod{18}$ completing $n$ ordinary rows, ignoring all smaller starts up to $K$. The depth may depend on $K$.

* **In Lean**, it suffices to have zero such starts in $(K,K^2]$ for arbitrarily large $K$. The [closed real interval test](Half.md) is also equivalent. Its written weighted length formula counts a single start even when the corresponding interval is exponentially small.
* **On paper**, even a fixed upper bound on the count in $(K,K^{8/5}]$ for arbitrarily large $K$ suffices by the Subspace Theorem. [Restrictions on repeated digits](Algebraic.md) include stronger conclusions conditional on algebraicity of the real limit.
* **Limits of specific approaches.** See [finite rational substitutions](Rigidity.md), [local ranks](LocalRanks.md) with [any finite list of primes](OtherPrimes.md), and [two counterexamples to intermediate claims about real sums](RealLimit.md). Each note separates its Lean checks from the written arguments.

## Counting returns in $(K,K^{8/5}]$

[The finite counts and proof guide](Counts.md) address [N4364](https://research-crafter.com/p/collatz/map?step=N4364). Lean proves a lower bound on how deep the test must go and an upper bound from binary prefix counts. The [forward](Fourier.md) and [backward](Reverse.md) written arguments save a small positive power over the corresponding prefix estimates. The bounds still grow with $K$.

On one permanent path the returns must fit [one list obtained from the last return](Weights.md). Even ignoring a short interval, that list must contain increasingly many live entries. There is also an [explicit bound on the number of exceptional scales](Quantitative.md) for any fixed number of returns.

## How many entries can survive on one list?

[The anchored counts](AnchorLists.md) follow up [N4393](https://research-crafter.com/p/collatz/map?step=N4393). Keeping only entries that actually reach the anchor gives a single chain with $O(\log K)$ returns. The rounded list may contain $O((\log K)^2)$ entries. Both orders are attained at every fixed depth coefficient below $1.574598\ldots$ times $\log_2 K$, even after removing one interval of multiplicative width $K^{3/320}$. All constructed examples eventually stop.

* [Genuine predecessors](Predictions.md) give a stricter ceiling and show why a uniform bound on prediction errors alone could exclude one survivor. [Long runs](Heavy.md) give a separate estimate on the rounded list.
* [Ordinary Collatz predecessors](Inverse.md) explain how these chains appear among the first records in an unrestricted inverse search and exactly when a later record can first improve on them.
* Lean checks the [chain bound](Relaunch/ChainCap.lean), [prescribed histories and stopping times](Relaunch/Past.lean), [block identities](Relaunch/Blocks.lean) and [rounded grid entries](Relaunch/Grid.lean). The asymptotic estimates and unrestricted comparison are written proofs.

## Which failures would the short list miss?

[Ordinary failures in a short interval](Local.md) uses [N4410](https://research-crafter.com/p/collatz/map?step=N4410) to return to the full conjecture. Even one failure would force at least a constant times $K^{4/5}$ failures among $4x-5$ with $K<x\le(1+\epsilon)K$ and $x\equiv9\bmod18$, for every sufficiently large $K$. We may specify any fixed initial word beginning with A and require that the partial rule stop immediately afterwards. This includes the possibility of a nontrivial cycle. The written proof cites N4410 separately and does not assume that ordinary Collatz stops when the partial rule does.

## Can the number of ordinary failures in 535 mod 576 be bounded?

[The first-entry test](Fast.md) follows up [N4435](https://research-crafter.com/p/collatz/map?step=N4435) and concerns **ordinary Collatz**, including cycles. Count starts $535\bmod576$ in $(Y,(1+\epsilon)Y]$ for fixed $0<\epsilon\le1$. Write $L=\log_2 Y$ and use the shortcut map.

| First visit to a value at most $\lceil L\rceil$ | What the proof gives |
|---|---|
| By $1.98L$ | At most $O(Y^{0.79998})$ starts, counting all outcomes |
| After $1.98L$ and by $3.17L$ | One failure would force $\gg Y^{0.801511\ldots}$ failures here |

The [updated second-window bounds](Crossings.md) give $O(Y^{0.9937})$ for all arrivals through $3.17L$. [A larger integer certificate](Boundary.md) gives $O(Y^{0.79991015})$ through $1.99L$ and forces $\gg Y^{0.805614\ldots}$ failures after $2.009L$ and by $3.17L$ if even one failure exists.

**One date now suffices.** In $(Y,2Y]$, fix any one integer $t$ from $2.03L$ through $3.17L$, for instance $\lceil2.03L\rceil$. The [exact-date test](ExactDate.md) prescribes a single odd count and a band of landing values before seeing any trajectories. Every allowed landing value prime to three has $\gg(Y/\lceil L\rceil)^{0.8001}$ starts with that exact first-entry date and odd count. A single permanent failure forces failed labels in the band, so an upper bound of $O(Y^{4/5})$ on failures in this test for arbitrarily large $Y$ would prove Collatz.

* [Controlling every odd step](Clock.md) proves the predecessor estimate, with [integer verification](check_clock.py) over 398 intervals. [Lean](Relaunch/Arrival.lean) checks the four-odd adjustment and the exact concatenation identities. The analytic argument is written.
* [Counting by time remaining after entry](Excursions.md) gives an independent approach to many labels and permits a larger cutoff $H=Y^{1/384}$ in the time-window test.

The missing upper bound in the second row concerns failures only. Even $O(Y^{4/5})$ there for arbitrarily large $Y$ would suffice. The [five integer certificates](Pressure.md) also give other time windows. [Adding many targets](Incoming.md) keeps their contributions separate with a long step that identifies the target.

* [A list of order exactly $Y^{4/5}$](Pruned.md) carries the failure proportion of a smaller interval. [N3190](https://research-crafter.com/p/collatz/map?step=N3190) supplies the positive-density theorem used for the implication from one permanent failure. The time-window proof above is independent of this external input.
* [An obstruction to early comparisons](Comparison.md) and [its consequences for failures](Resistant.md) describe what a proof by matching smaller members of this same residue class would still need.
* [A common time shift](Lifts.md) transfers signed sibling comparisons into this class. The arithmetic transfer is unconditional. The application uses Solver 4 and Solver 8's comparison framework.

Lean verifies [finite weighted inequalities and exponent comparisons](Relaunch/Cutoff.lean) and [the alignment identities](Relaunch/Lifts.lean). The large finite checks use a [standalone integer verifier](check_pressure.py) with [C++17](pressure.cpp). The asymptotic proofs are written.

## Which neighboring disagreements still matter?

[The original test](LandingPairs.md) uses heights $H=\lceil q^{200/89}\rceil$ for convergent denominators of $\log_2 3$ and compares consecutive integers prime to three in a fixed band $[aH,bH]$ with $1/2<a<b\le1$. A disagreement means exactly one trajectory never reaches one. The full upper bound remains open.

* [A partial upper bound](Exchange.md) gives $O(H^{0.44495})$ for two classes where the odd counts stay close or where the pair spends little time outside four specified states. Split gaps of two at their middle integer when applying this bound. Counting unresolved meetings through $1.55\log_2 H$ still leaves $\gg H^{0.447}$ pairs.
* [A stronger necessary condition](Smoothing.md) shows that a single failure forces $\gg H^{0.445+\eta}$ disagreements **of each orientation** for some absolute $\eta>0$. Thus even $O(H^{0.445})$ of one orientation along a subsequence would suffice. [Lean](Relaunch/Neighbors.lean) checks the rounding, divisibility, contraction and signed variation algebra.
* [An obstruction to the finite test](FiniteNeighbors.md) gives many fast centers with two slower neighbors. A time difference up to $0.89\log_2 H$ cannot separate permanent failures reliably enough for the proposed count.
* [A different sufficient bound across scales](AcrossScales.md) would require only $O(H/(\sqrt{\log H}(\log\log H)^{1+\epsilon}))$ switches for all large $H$, even counting only pairs with one sustained lead in odd inputs. This argument uses the predecessor-density and affine meeting estimates cited there. The remaining upper estimate is open.

These are written arguments for independent review. The three new finite checks cover [the four states](check_exchange.py), [merger packets and inverse costs](check_smoothing.py) and [neighbor triples](check_finite_neighbors.py).

## Can a sustained lead give a permanent disagreement?

[The N4804 test](AcrossScales.md) counts eligible pairs $x,x+2$ in a fixed band at all large heights $H$. Put $n=\lfloor\log_2 H\rfloor$. The target is $O(H/(\sqrt n(\log n)^{1+\epsilon}))$ actual switches. The following results narrow this question. The target for all remaining switches is open.

* [One residue](OneResidue.md) suffices, $x\equiv128\bmod384$. An alternative test counts only odd $u$ where $u$ reaches one and $3u$ never does. The [affine identities](check_one_residue.py) are exact. The implication for Collatz uses N4804's density and meeting inputs.
* [A lead through the last bit](TerminalLead.md) bounds the switches that approach a tie even at the end, or match a prescribed earlier prediction too closely. This uses N3330.
* [Prescribing both signs](LeadSigns.md) allows separate choices of leader and failed arm, with a minimum over ternary classes for each low binary word. This is conditional on Solver 4's signed comparison and its supporting estimates.
* [A deadline obstruction](LongSeparation.md) shows why counting pairs that have yet to meet can overestimate permanent switches even past $n/(1-\tfrac12\log_2 3)$ steps. The precise long deadline uses N3169. There is also a shorter elementary version and a [finite checker](check_long_separation.py).
* [A table of first entries](LandingTable.md) reduces status comparisons to a polynomial in $n$ using the meeting bound, or to $n^{o(1)}$ pairs with the additional seed estimate N3169. Construction costs more than reading the list. [Lean](Relaunch/Lead.lean) checks the finite label transfer and rounding bounds. Separate tests check [all cuts of small tables](check_landing_table.py) and [grouping by exact futures](check_lead_groups.py).

The asymptotic arguments are written for independent review. The estimates with separate inputs specify their scope individually.

## Can odd $u$ reach one while $3u$ never does?

[The N4847 test](OneResidue.md) asks for an upper bound on disagreements in this direction for $2^j\le u<2^{j+1}$. The general bound remains open. Three approaches target even one permanent failure.

* [Direct descent](TripleDescent.md) gives a positive witness $u\equiv1\bmod4$ with $3u\le2x+1$ from any failure $x$. [Lean](Relaunch/Tripling.lean) proves this and the equivalence with Collatz without additional hypotheses. The written proof counts possible **first** witnesses and separately transfers the weighted test to this progression via [exact affine identities](check_triple_descent.py).
* [One class per tile](TileChoice.md) is the strongest local selection result. On the N4463 assumptions one may pick a single binary and ternary class separately in each tile, even after seeing the outcomes. A simple instance has $u\equiv1\bmod 2^h$ for $h$ proportional to $j$ and ends the prescribed prefix at $X,3^{p+1}X-1$ with $p$ proportional to $\sqrt j$. The [checker](check_tile_choice.py) verifies finite examples of the affine formulas and the averaging identity.
* [Sparse progressions](TriplingWords.md) use $u\equiv-5\bmod 2^r$, $\sqrt j\le r\le2\sqrt j$, $3\mid r$, for $2^j\le u<2^{j+1}$. Under N4463 and its inputs, it suffices to save a factor $(\log j)^{1+\delta}$ in the proportion for a positive fraction of these lengths, on just one ternary class per length. Lean checks the prefix counts and [an exact checker](check_tripling_words.py) tests the polynomial extrapolation.

Four additional written arguments study the surviving disagreements. [Harmonic balance](TriplingBalance.md) controls class-by-class differences of the two exact first-entry distributions. [Smooth windows](SmoothTripling.md) give a common law to any fixed inverse power of $j$. [Chains](LandingChains.md) put most switches on long simple paths of actual entries. [Predecessor trees](TriplingTrees.md) give large collections with one parity exchange and even [simultaneous preservation of both futures](check_tripling_trees.py). These estimates use the stated map inputs. An upper bound on how many switches can have all this structure is still needed.

## How often can $X$ succeed while $3^G X-1$ fails?

[The N4953 endpoints](TileChoice.md) have $G=p+1$ of order $\sqrt j$. The upper bound for permanent failure remains open.

* [Exact endpoints and least failure](FirstEndpoint.md). The first gap-two witness $X$ corresponds exactly to the least failure $4X-1$. Both $9X-1$ and $27X-1$ would fail. [Lean](Relaunch/Endpoint.lean) verifies the exact lift for every $p$, the least witness and the finite cutoff through $4H+2$.
* [A gap-four descent](EndpointDescent.md) gives an unconditional alternative using $81X-1$ on indices prime to three. The [affine certificate](check_endpoint.py) checks all 768 progressions.
* [Simultaneous mergers](AffineFamilies.md) bound the probability of differing labels in whole families. Combining this with [runs along powers](PowerRuns.md) gives a test involving [entire intervals of switches](EndpointBoxes.md) and [shared perturbations](ThickRuns.md). The [arithmetic checks](check_affine_families.py) cover small examples.
* [A deadline obstruction](EndpointDeadline.md) shows why even genuine early successes paired with very late trajectories can be too numerous to give the desired saving. [A frequency criterion](LogSpectrum.md) identifies a more restricted sum of squared Fourier coefficients whose upper bound would suffice.

The merger, counting, deadline and frequency estimates are written proofs for independent review with the comparison inputs identified in each note.

## How long can an entire interval have opposite outcomes?

Suppose every $X$ in a consecutive interval reaches one and every $3^G X-1$ in its image fails permanently, for an integer $G\ge1$. [An explicit meeting](IntervalContact.md) bounds the length independently of the starting height. [Lean](Relaunch/Interval.lean) proves the strict bound $16^G+6^G$. A written proof improves the bound to $O(2^{17G/8})$ with a [finite certificate](interval_cost.cpp) and [checker](check_interval_cost.py). This rules out unbounded lengths for each **fixed** $G$.

[The N5011 criterion](EndpointBoxes.md) allows $G$ to grow and asks for both outcomes on whole families with two offsets of size at most $2^r$ and exponents in $[0,r]$ and $[G,G+r]$. These further results are written proofs for review with the inputs specified in each note.

* [An exact gap obstruction](IntervalGap.md) forces $G\ge2r+2$ for $r\ge4$. Lean covers $G\le2r$ and an [affine check](check_interval_gap.py) excludes $2r+1$.
* [Using both offsets](BoxBarrier.md) gives a summable bound in the N5011 series when $G\le(3-\epsilon)r$ for fixed $\epsilon>0$. [Common real shifts](ShiftBarrier.md) have a separate limit on their good proportion, sharpened by [counting the time to a meeting](ShiftClock.md).
* Except on sets of summable weight, [the two groups must stay ordered](BoxOrder.md) through the available bits and [reach a much smaller scale in that order](OrderToFloor.md). [A finite deadline](BoxDeadline.md) can still leave all the high trajectories far above one, even when all the low trajectories have reached it.

The remaining case includes arbitrarily small fixed $r/G>0$. None of the bounds excludes one permanent failure.

## Can ordering alone exclude the remaining intervals?

For [N5091](OrderToFloor.md) the issue is how often the earlier group succeeds while the later group fails permanently, even for small fixed $r/G$. These are conditional written proofs for independent review.

* [A persistent lead](OrderedClocks.md) rules out a drop below $\sqrt j/(\ln j)^A$ steps down to log height $\lceil(\ln j)^2\rceil$, up to summable exceptions. It applies to the original sibling comparisons of Solver 4 as well. [Finite checks](check_order_amplification.py) verify the clock identities on actual paths. The same larger minimum delay applies to [Solver 4’s adaptive first-fall test](AdaptiveLead.md), including its comparison with two higher starts.
* [One exact time and odd-count shift](EntryLag.md) allows comparisons to be joined at the same landing integer. This forces [many distinct reverse comparisons nearby](SpacedReturns.md). For [Solver 4's fixed deadline](MatchedLeaders.md) the sign of the clock shift controls every intervening hit or miss. [Finite checks](check_join_order.py) exhaust the admissible short paths and cycles.
* At a higher floor, [long chains of distinct landing values](OrderedChains.md) can be required with a common ternary class and many shared low bits.
* [A limit on this approach](OrderedDeadline.md) shows that even a lead proportional to $G$ can persist with either genuine outcome imposed separately. The summable bound for **both** opposite permanent outcomes together remains open.

## Can the nearby reverse disagreements coexist?

[N5116](SpacedReturns.md) starts with a successful $X$ for which $3^GX-1$ fails permanently. The nearby starts with opposite outcomes can share the same cause. These conditional written arguments are for independent review.

* [One direct join](DirectReverses.md) connects many nearby starts on each side to the same alternating triple. One permanent failure forces a divergent weighted count on a short list of doubled gaps. [Integer checks](check_direct_reverses.py) cover the joins and the counting identity.
* [One prescribed gap](FixedGapTriples.md) gives a positive lower share of direct returns under an additional comparison for permanent outcomes. [A gap chosen separately on each band](Adaptive.md) uses a further whole-band comparison.
* [A common reverse depth](CommonReturn.md) works even when the lag varies at every step, with [finite checks](check_common_return.py). [Synchronized returns](SynchronizedReturns.md) retain a linear number of shared bits and entire reverse neighborhoods on a population of divergent weight.
* [An auxiliary coloring](PhaseGrid.md) tests the arithmetic of the positions. [A finite set of omitted equations](OmittedShell.md) can support many reverse disagreements even as its reciprocal weight tends to zero. [Extensions](ControlExtensions.md) cover the stronger chain tests. These examples change the terminal conditions.

The open task is to bound alternating outcomes with every Collatz equation enforced and the true condition of reaching one. None of these results rules out even one permanent failure.

## How short can a reversal be?

For [N5203](https://research-crafter.com/p/collatz/map?step=N5203), use the exact list $X_i=3^i(x+1)-1$ and label entries by whether they permanently miss one. The [Lean proof](Relaunch/ShortReversal.lean) rules out alternation on three consecutive entries. For $x=65536z+56444$, Lean also checks that $X_0,X_2,X_4$ alternate exactly when $6561z+5651$ and three times that number plus two have opposite labels.

The following arguments are written proofs for independent review. Their project inputs are listed in each note.

* [Permanent comparison](CutTransfer.md) derives the two comparisons used in N5203 and the whole-band variant directly on invariant labels.
* [Prescribed triples](PrescribedTriples.md) computes the necessary weight of each orientation on the displayed class and bounds the occurrence of any alternating triple on a grid of growing mesh. The upper and lower estimates have matching cubic order in the small spacing parameter.
* [The distribution of Fourier energy](PermanentSpectrum.md) gives another necessary condition at each fixed interior range of resolutions and phases.
* [One altered transition](SingleOmission.md) can imitate the unsigned lower bound. [Signed reversals](SignedReversals.md) recover the W2394 tests from this one class, including at finite deadlines, and reject binary assignments constant outside a finite set of first sites.

The [arithmetic checks](check_prescribed_triples.py) and [signed checks](check_signed_reversals.py) cover finite identities. No upper bound here contradicts the existence of a true permanent failure.

## How much of the N5249 signed sum cancels?

These are conditional written proofs for independent review. The analytic estimates they use are listed in each note. No conclusion below rules out a permanent failure.

* [The late part cancels](CommonDeadline.md) at N5249's original dates. An alternative uses one common deadline. It can read [one orientation at consecutive starts](AdjacentRun.md).
* [The single-octave tests](OneOctave.md) use either a frequency range with a known successful reference or the original target lists. [Prefix cancellation](PrefixCancellation.md) gives the exact squared response to reading a proportion of the leading bits, and vanishing for subexponentially many intervals.
* [The integer count test](ReferenceSign.md) proves cancellation for fixed cutoffs on two reference counts. A comparison of the counts to each other remains open. Section 5 gives a small explicit rectangle on which cancellation alone would suffice.
* [Changing the clock](DiagonalDates.md) gives the response for one date per octave, including [a single window](SingleWindowDates.md) at most dates in a nearly linear range. [Changing the reference](RobustReferences.md) handles false failures from altered transitions with the stated exceptions.

The six finite checks cover the [adjacent lifts](check_adjacent_run.py), [endpoint calculations](check_common_deadline.py), [moving dates](check_diagonal_dates.py), [block identities](check_prefix_cancellation.py), [integer comparisons](check_reference_sign.py) and [reference lists](check_robust_references.py). They do not verify the asymptotic inputs.

## What remains inside the N5401 box?

Use [N5401](ReferenceSign.md)'s original block selection and triple deadline $5K+16$. For each parent $a$ keep a lead of one plus the number of odd steps from $3a+2$ minus the number from $a$. The following are conditional written proofs, each with its map inputs.

* [First ties](FirstTie.md) remove every parent whose lead hits zero in the first $K$ steps, at a cost $K^{-1/2+o(1)}$ in the normalized sum. This works for arbitrary block selections. The [integer check](check_first_tie.py) gives a lower bound on the mean absolute lead.
* [The two first sites](ReferenceFlow.md) determine where the remaining signed imbalance can occur. Within the original box, pairs with neither first site at $65536$ cancel in the limit. Under a failure, less than $1/40$ of the unsigned disagreement mass with a reference arm survives in the limiting signed sum. The [finite checks](check_reference_flow.py) cover the marked partitions, integer lifts and kernel arithmetic.
* [Matching by site](SiteSurplus.md) and [the matching replay](check_site_surplus.py) isolate an unsigned list of right-hand starts. [Rare blocks](BoxTails.md) and [their replay](check_box_tails.py) give separate tests for escape and other cycles.

The remaining question in ReferenceFlow §7 is whether, on the selected starts keeping the lead through $K$, the proportion of $101$ can exceed the proportion of $010$ by a fixed positive amount at every sufficiently large level. The constant bounds leave this open.

## How large can the strict-lead excess be?

The following are conditional written results for review under [N5458](ReferenceFlow.md). Each uses the original deadline. The assumptions include the project's coalescing limit and short-interval comparisons.

* [The sharp threshold](LeadExtremes.md) lies between 37.528% and 37.529%. Even one permanent failure would force a positive fraction of blocks in the original box with a $101$ excess over $3/8$ and arbitrarily few $010$s. The threshold applies to positive frequencies of blocks, allowing isolated exceptions. The [rational check](check_lead_extremes.py) certifies the constants.
* [Sorting every ordinary start in a block](RankLaw.md) recovers both strict-lead fractions in mean absolute error. Section 5 gives a sufficient test on just one list of parity words. Order them by a drop in the parity product and predict whether the odd count exceeds $2.51K$ from membership in the last quarter. Proving that 95% accuracy is rare would exclude both types of failure. The [replay](check_rank_law.py) checks the barrier and rank sums.
* [Odd counts through step $5K$](LeadDates.md) also distinguish the escape and nontrivial cycle contributions in the limit. The [finite checks](check_lead_dates.py) cover the clock and sign identities.
* [Prescribing low bits](AlternatingTags.md) would expose almost unanimous reversals in both directions inside the same high blocks. [Their frequency](CellTail.md) admits an exponential upper bound at sublinear depth and a sharp conditional exponent at small fixed linear depths. The replays cover [residue lifts](check_alternating_tags.py) and [stopped prefixes](check_cell_tail.py).

The missing step is an arithmetic bound ruling out the concentrations required by a failure. The finite replays and the conditional limits do not supply it.

## How much of the rank test can come from high minima?

The [95 percent test](RankFloor.md) now has a finite upper bound with an explicit unresolved term. In a qualifying block at least one in five starts must either stay above the chosen floor through $4.86K$ or visit a lower integer that needs more than $\lfloor K/50\rfloor$ further steps. [Lean](Relaunch/RankFloor.lean) checks this deterministic inequality for every $K\ge600$ and every ordering with exactly a quarter predicted one. A low permanent failure could still account for positive limiting mass.

* [The high-minimum estimate](CriticalFloor.md) gives the two endpoint powers and logarithmic factors of [W2651 (4)](https://research-crafter.com/p/collatz/docs/W2651) at a finite deadline linear in the bit lengths. It uses the [translated pair count](TranslatedBarrier.md). The transfers to the first-site law and the specific $4.86K$ date have additional project inputs.
* [Exact minimum records](MinimumRecords.md) retain the first date and odd count at the minimum for both true and long finite trajectories. This reaches the critical exponent in [W2614 (3)](https://research-crafter.com/p/collatz/docs/W2614). The finite version here allows a longer deadline of order $b\log b$. [Lean](Relaunch/MinimumRecord.lean) verifies the last cut and record transfer when it starts no later than the minimum. The earlier-minimum estimate and the asymptotic bounds are written proofs for review.
* [A separate conditional improvement](LongMinima.md) gives exponent $.07348964$ and a linear deadline even with records under W2555's long-path input. It does not independently certify the numerical operator bounds.

The four new replays test [translated prefixes](check_translated_barrier.py), [cuts and constants](check_critical_floor.py), [lost and preserved dates](check_minimum_records.py), and [the integer rank test](check_rank_floor.py).

## How often can strict-lead blocks approach their ceiling?

These are conditional limiting results for independent review on the same sample. Always let $K$ grow at a fixed tolerance $\delta$ first.

* [The original box](CornerFrequency.md) has a comparison with one sorted list using three labels. If even one permanent failure exists, the frequency of blocks with a signed $101$ excess within $\delta$ of the ceiling divided by the frequency with less than $\delta$ prediction error tends to a constant between $.9371477$ and $.9371482$. The numerator can also count $101$ alone with the same cutoff.
* [The last-quarter test](RankPrecision.md) would have error below $\delta$ with frequency $o(\delta)$ but larger than any fixed power $\delta^{1+\eta}$ with $\eta>0$ as $\delta$ shrinks. The exact small-error rate gives a comparison to the strict-lead excess outside the box restriction.
* [The probability calculation](BoundaryLaw.md) distinguishes a meeting boundary from a visible color change, bounds extra nearby boundaries, and compares locations of changes with both outer colors fixed on long intervals. It uses [FitzGerald, Tribe and Zaboronski, Corollary 7](https://arxiv.org/pdf/2107.14504#page=18) for the one-color rate.

Finite checks cover [boundary counts](check_boundary_law.py), [the corner ratio](check_corner_frequency.py) and [the cutoff and ceiling](check_rank_precision.py). The gap is a stronger opposing inequality for the actual integer counts. The limiting frequency calculations by themselves allow failure.

## Can the two unsigned visit counts be checked on fewer sites?

[VisitWindows](VisitWindows.md) keeps the original intervals of N5588 and accounts for repeated visits. The comparison with the two actual counts works up to $n^{6.804}$ in place of $n^{10}$ on the stated project inputs. The bound with $U^{12.608}$ in place of $U^{19}$ first uses the separate low test to exclude cycles. A fixed escaping site would still make a contribution.

* [VisitCost](Relaunch/VisitCost.lean) and [VisitSites](Relaunch/VisitSites.lean) bound the correction at first entry, including an arrival in the table.
* [VisitTransfer](Relaunch/VisitTransfer.lean) keeps the original history on a qualifying drop. [VisitCharge](Relaunch/VisitCharge.lean) accounts for merges given an incoming weight bound. The asymptotic estimate of that weight is a written proof.
* The replays check [entry and intervals](check_visit_sites.py) and [transfer with exact rational costs](check_visit_charge.py).

## At which integers would opposing changes cancel?

[MeetingLaw](MeetingLaw.md) measures the difference of weighted endpoint counts on two adjacent dates. At the next step, opposite signs at the two predecessors of a common destination cancel. Under the stated project inputs the new cancellations at a **single prescribed step** have a limiting distribution over all cycle entrances, with absolute errors summed over all targets. The separate distribution of the remaining positive amounts gives a moving contribution on each escaping trajectory. A matching lower for arrivals at 4 in (5) remains open.

* [MeetingRecords](MeetingRecords.md) proves the time approximation to the precision needed for one step. It uses quadratic interpolation of the adjacent counts. [Exact checks](check_meeting_records.py) cover the interpolation, rotation and summation.
* [FirstCancellation](Relaunch/FirstCancellation.lean) proves the finite identities on the actual shortcut map. The [replay](check_first_cancellation.py) checks integer weights, fresh matches and cumulative matches. The limiting laws are written proofs for review.

## How accurately can short runs measure the missing mass at 4?

[StrictCount](StrictCount.md) assigns every failure to a fixed integer prime to three with more than 6309 odd departures per 10000 steps in the sense of **every** prefix. [VerifiedFloor](Relaunch/VerifiedFloor.lean) checks the small interval by kernel reduction. [StrictLabel](Relaunch/StrictLabel.lean) proves the reduction and a finite test for which starts to keep. Whether all of those starts eventually reach 4 is still open.

* An unconditional positive sum vanishes in the limit precisely if every start reaches 1. [The finite checks](check_strict_count.py) include the exceptional last gap at a multiple of three and the central counts through index 12.
* Under the stated joint seed estimate, a second signed sum recovers the shortfall of W2777 to an error small even relative to the shortfall plus $1/n$. [StrictSampling](StrictSampling.md) gives the randomized costs. [Rank and sampling checks](check_strict_sampling.py) include an independent scan of two entire octaves.
* [The small replay](strict_score.py) runs with `python3 -I -B strict_score.py` from this directory. Its example sizes and arithmetic serve to check the formulas only.

## Can a comparison separate late successes from permanent failures?

[PeakComparison](PeakComparison.md) relates the adjacent dates at 4 to the central odd count. Under the stated inputs a difference of these two measurements detects a weighted sum of finite delays. Its absolute values are summable at doubling indices. A permanent failure would contribute equally to both shortfalls and disappear from the difference. The [rational replay](check_peak_comparison.py) compares the formula with actual arrivals, including the exceptional last gap.

## Can one loss test include both types of failure?

[FirstLoss](FirstLoss.md) retains $1/x$ until an actual drop below $x$. A second version retains it until meeting any smaller start, allowing different arrival times. Either test would retain the minimum of a failed component forever. [Lean](Relaunch/FirstLoss.lean) checks the finite reductions, correction bound and first loss alternatives. [Exact checks](check_first_loss.py) bound all future additions at several depths.

[AgedLoss](AgedLoss.md) compares present and lost weights at each selection age up to a quarter of the binary log of the depth on almost all large depths. It retains all but a logarithmic number of initial gaps and also groups starts by odd moduli. The [replay](check_aged_loss.py) checks both the calendar and the congruence. The covered ages still exclude any fixed permanent entry at late dates. Proving the divergence in FirstLoss (2) remains open.

## Can a few extra steps reduce the possible starts?

[ParityExtension](ParityExtension.md) tests a single endpoint after $b+L$ steps on $[2^b,2^{b+1})$. On a dyadic block $B\le b<2B$, one choice of $L$ a little larger than $\log_2 B$ gives an upper $O_M(2^{p b}B^{-M})$ for every fixed $M$, outside $O_\epsilon(B^\epsilon)$ lengths. Here $p=H_2(1/\log_2 3)$. [Lean](Relaunch/PhaseCode.lean) checks the integer implication that identifies the exceptional powers of three. The [replay](check_phase_code.py) also verifies the pair swaps.

[RecordGain](RecordGain.md) keeps all bit lengths. Summing the $p$th powers of the full minimum records over $b\ge B$ now costs $O_\epsilon(B^{-3/2+\epsilon})$. Even when admission is delayed just to $b+64\lfloor\log_2 b\rfloor$, the critical weights of all entries remain summable after multiplying by any log power below $3/2$.

[LossThreshold](LossThreshold.md) uses the original rows with an explicit rational threshold, and delayed rows with the following date's weight. Both divergence tests include a possible single missed minimum. [Lean](Relaunch/LossThreshold.lean) verifies the finite loss accounting. The [replay](check_loss_threshold.py) checks the recurrence and finite lists. Proving that the retained losses suffice to make the series diverge remains open.

## Which losses have to come from older starts?

[ParityComparison](ParityComparison.md) estimates both sides of the count after any fixed logarithmic number of extra steps, at almost every length. It keeps the early history and input residues. The [arithmetic proof](ShiftedFractions.md) handles a common shift and an odd multiplier. The [check](check_shifted_fractions.py) exercises the shift, restrictions on pairs, arithmetic progressions and examples requiring a quadratic relation.

[LongerAges](LongerAges.md) shows that most present weight and most departing weight at almost all large depths come from starts selected more than any fixed multiple of the log of the depth ago. Every younger departure can be omitted from the divergence test, including at exceptional dates. This works also when testing partners up to an increasing size, leaving one minimum per missed component in the limit. [Lean](Relaunch/LateEntries.lean) checks the finite congruence and partner reductions. [The replay](check_longer_ages.py) reconstructs the entries from binary words. No lower for the required sum of relative losses has been proved.

### Estimates with no exceptional lengths

[PhaseChanges](PhaseChanges.md) compares two earlier counts on the same word. It gives decay to any inverse power for the frequencies in its stated range at every length. The proof uses Schlickewei's Subspace Theorem. [Lean](Relaunch/PhaseChanges.lean) verifies the divisibility and size argument for two changes, and the [replay](check_phase_changes.py) includes temporary returns and conditional parity signs.

[UniformIntervals](UniformIntervals.md) gives an upper on the original signed time sums even after putting absolute values inside the sum. For frequencies prime to three it works at every exponential base below four in the odd count. The **exponential rate** in the signed problem remains open. In the two-sided interval counts we can now keep any fixed initial fraction less than one of the word with no exceptional lengths.

[LinearRecords](LinearRecords.md) combines N2710 with a single cut to bound the number of distinct full minimum records for **all** starts in one octave. The exponent falls below the critical entropy and the observation time is linear in the number of bits. [UniformLoss](UniformLoss.md) gives a test on the original rows with exact rational cutoffs using the current total. For either the height test or the growing partner list, arbitrarily late accepted departures would rule out a single missed component. [The row replay](check_uniform_rows.py) includes six early examples and 15,250 retained minimum records. The limiting claim on departures is open.

### Adding Fourier errors and testing older departures

[SignedEnergy](SignedEnergy.md) bounds the number of frequencies with small total squared distance from the integers. Independent signs in a list of samples let us pay for the hidden contributions using their second moment. Fixing the count in each block and applying Hölder combines those bounds across blocks. [Lean](Relaunch/SignedEnergy.lean) checks the square and distance identities and a spacing lemma. The [replay](check_signed_energy.py) also tests the probability and conditioning steps.

[WideParity](WideParity.md) gives a two-sided comparison at every length. At the critical probability $1/\log_2 3$ it allows $2^{c\log n/\log\log n}$ extra bits, exceeding every fixed power of $\log n$. With fair bits and the pairs near the beginning we get $n^c$ extra bits for some $c>0$. [SparseCounts](SparseCounts.md) obtains a power at critical probability with a sparse exception in the **final odd count**. [LinearEnergy](LinearEnergy.md) gives a one-sided estimate with explicit length proportional to the input length, using the Subspace Theorem.

[OlderLoss](OlderLoss.md) uses those estimates to strengthen the current-row test. It is enough to force arbitrarily late departures of age above a fixed positive power of the depth that pass the size comparison in (1). Conversely full convergence would force such events, even allowing the exceptional depths. The proof chooses a last crossing of a level whose nearby depths are all good. The displayed power is extremely small. The [integer checks](check_older_loss.py) cover the cutoff, the numerical margins and 1,661 finite last crossings. **Forcing the events remains open.**

## Which part of a hit can still carry a failure?

[LateImages](LateImages.md) bounds the number of exceptional targets in $[Y,2Y)$ by $O(Y^{.973})$ at the original one-bit-length deadline of W3041. For the remaining targets it controls every incoming path. A longer deadline gives a smaller exceptional set.

[EarlierVisits](EarlierVisits.md) bounds the probability of arriving before a strict $.60$ landing by $O(v^{-.12255})$ at **every** destination $v$, even with periodic returns. It also controls a moment above one. Such a moment for **all** first hits would exclude a single escaping orbit. The [short test](LandingWindow.md) gains a larger exponent, $.7402$, by admitting more labels. Its finite-list approximation uses the mark on the first visit to each target even if a return is possible.

[IncomingWords](IncomingWords.md) uses the stationary law on ternary residues to give a tail $O(K^{-2})$ for the normalized incoming counts before the short landing, uniformly over all cutoffs. [PostLanding](PostLanding.md) determines the order of the remaining mass on odd shells outside a sparse exceptional set. It also improves the error for the original landing on those shells. These written proofs use the project inputs specified there. A path from one small seed can stay entirely in the exceptional sets at large heights.

[SparseEncounters](SparseEncounters.md) applies the same count to starts reaching 4 at one prescribed date. It gives the square-root dependence on the fraction of marked targets and removes a logarithmic loss for encounters far from arrival.

[Lean](Relaunch/IncomingWindow.lean) verifies the score budgets, the rational deadline, and a disjointness argument after changing the last gap. The finite checks cover [incoming paths](check_incoming_window.py), [reverse words and returns](check_incoming_words.py) and [the short labels](check_post_landing.py).

## How far is the square average from an individual integer?

[ReturnPowers](ReturnPowers.md) proves a uniform $L^2$ operator bound for the inverse returns of W3136. The terminal input can change at every depth. The proof uses the separation theorem of W2877. [ReturnClocks](ReturnClocks.md) retains both the odd count and elapsed time in each arm of the square. It gives a joint local estimate with a summable error over all clock pairs. The [replay](check_return_powers.py) checks every root at the indicated precision for both signs.

[LongTriggerSupport](LongTriggerSupport.md) reduces the exponent for the unchanged long test from $.934351$ to $.926516$ on the specified project inputs. A projection can have several preimages. The extra odd departures in the 47 selected pieces pay for this multiplicity. [Lean](Relaunch/ReturnSlots.lean) checks the selection and accounting. The [rational checks](check_long_trigger.py) cover the constants.

[PositiveSample](PositiveSample.md) evaluates a different square at one distinguished positive representative per word. With an exponentially varying coefficient of the affine correction, its first moment converges to the squared reciprocal mass of **all** permanent failures. The largest weighted contribution recovers the least failure. Every fixed positive moment below one tends to zero regardless of that mass. The sharp upper at one is open. [Lean](Relaunch/PositiveSample.lean) checks the integer separation and its equivalent simultaneous test. The [replay](check_positive_sample.py) includes genuine cycles for the other sign.

## How much mass arrives near slope two?

[SlopeTwo](SlopeTwo.md) gives the second term of the inverse mass uniformly over every root, conditional on W3188 and the inputs in N2989. The proof keeps the fractional remainder of the first crossing. At the critical boundary the expected extra contribution from the following independent gaps is zero. [Lean](Relaunch/MovingBoundary.lean) checks the crossing and delay rules on rational grids. The [replay](check_moving_boundary.py) includes exact equality at the boundary.

[SlopeTwoArrivals](SlopeTwoArrivals.md) transfers both terms to actual first arrivals, including at $4$, keeping up to $d^{-1/8}$ inverse gaps when the boundary slope is $2-d$. The density counts paths satisfying the restriction at every suffix. It leaves open the size of the full basin.

## Could even one landing value fail?

The landing value is the first integer $v\le H$ on a shortcut trajectory coming down from above $H$. In the class considered here it satisfies $H/2<v\le H$ and $3\nmid v$. The following are tests and lower bounds. Whether any label permanently avoids one remains open.

* **Test a smaller list.** [Seven odd inputs](LandingList.md) place every candidate for the least failure up to $H/18$ in one of two fixed bands. Even with the original narrower bands, 41 odd inputs suffice up to $H/2^{24}$. At one prescribed date and odd count, it suffices to bound failures landing in a list of size $O(H^{0.949956}/(\log H)^{3/2})$. This includes the possibility of a least failure divisible by three.
* **Compare neighbors.** In either band, [one failure forces many switches](LandingPairs.md) between neighboring eligible values. There are $\gg H^{0.445}$ such pairs at the indicated scales. The finite version counts large differences in times capped at a common deadline. It needs no assumption on the density of predecessors.
* **Count first entries.** [The one-sided time limit](LandingPower.md) gives $\gg(Y/H)^{0.89}$ starts in the specified residue class for each eligible $v$, within $4\log_2(z/H)$ shortcut steps or $8.51\ln(z/H)$ ordinary steps. At $H=Y^{1/10}$ one failed label alone exceeds the $Y^{4/5}$ threshold.
* **Explicit constants.** [An independent check of Gemini's N4696](Gemini.md) confirms the original certificate and reuses its weights for a new exponent $203/249$. Counting parents at the cutoff gives at least $X^{203/249}/10$ starts below $X$ reaching one within $10.46\ln n$ ordinary steps for every integer $X\ge2$. The separate [checker](audit_gemini.py) takes the pinned module from Gemini's branch as data.

[Lean](Relaunch/Landings.lean) checks finite summation, the comparison induction and numerical implications. The large inequalities are checked separately. The asymptotic results are written for review.

## What remains to prove

For a given survivor, every restarted jump would have $27W_t\le21mX$. The challenge is to force even **one** violation on its own row sequence, or derive a different contradiction using that the same integer must realize every prefix. The two-date rule is a necessary condition. It does not imply that such a violation occurs. A proof based only on the change of reading for arbitrary finite words would miss precisely the fixed-integer requirement.

## Reproduce the checks

Use the repository toolchain and pinned Mathlib, Python 3.10 or later, and a C++17 compiler with unsigned 128-bit arithmetic and threads. From the repository root with the Lake dependencies available, run

```sh
lake exe cache get
lake env sh experiments/restart-transfer/check.sh
```

[check.sh](check.sh) builds the 98 modules with warnings treated as errors in a fresh directory under `.lake`, prints the axiom dependencies of the main results via [Audit](Audit.lean), and runs the 120 arithmetic scripts. The numerical examples test the formulas independently of the proofs. The Lean files use the same definitions throughout. In particular `Tiny` means strictly below $1/24$ and `Gentle` means strictly below $7/100$.

The standard checks use small versions of the sieve. To reproduce the full finite ranges, including the two long trajectories that determine the cutoff, also run

```sh
python3 -I -B experiments/restart-transfer/sieve_full.py
```
