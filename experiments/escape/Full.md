# Which part of Collatz is still missing?

[The original conjecture](../../Collatz/Statements.lean) asks whether every positive start reaches 1. The [project equivalence](../../Collatz/E04Equivalence.lean) separates two possible failures. A path can enter a different cycle, or it can be unbounded. The earlier [escape criterion](Verification.md) only tests the second possibility. Its vanishing is still open.

**The remaining task is to rule out one fixed exceptional start.** Neither a vanishing proportion of survivors in this finite test nor agreement between two finite tests rules it out. This note gives a test for the full conjecture, identifies exactly what additional assumption would make the older test sufficient, and explains where finite comparison ceases to help.

## 1. Keep repetitions until a smaller path is found

Write $T$ for the shortcut on positive integers, halving evens and sending an odd $x$ to $(3x+1)/2$. Say that $x>1$ is unjoined at date $n$ if
$$
 T^i x\ne T^j y\quad\text{for every }1\le y<x,\quad 0\le i,j\le n .
$$
Let $R(B,n)$ be the unjoined starts through $B$. Always include 1 among the rivals. The two dates can differ. This changes the repeat rule in [N3086](https://research-crafter.com/p/collatz/map?step=N3086).

* A drop below $x$ counts as a meeting with a smaller start at date zero on that smaller path. An earlier meeting can do the same job.
* If an unjoined path repeats at $i<j\le n$, the repeated point is periodic. It cannot be 1 or 2 because both occur on the path from 1 through step 1. The periodic point therefore never reaches 1. **This is a finite counterexample witness.** The start itself might be outside the cycle.
* If $x$ never reaches 1, neither does any start whose trajectory joins its path. The least positive start $a$ in that component exceeds 1, satisfies $a\le x$ and is unjoined forever.

[Full.lean](../../Collatz/Escape/Full.lean) proves the statements below for the repository's original, unaccelerated map.

| Lean theorem | Conclusion |
| --- | --- |
| `full_fixed_iff` | Some $n$ empties $R(B,n)$ exactly when every positive start through $B$ reaches 1. |
| `cycles_iff_repeats` | The absence of a surviving repeat for **all** $x,n$ is equivalent to `NoNontrivialCycles` (C19). |
| `full_split` | This condition together with emptiness at every fixed cutoff for the earlier [boundedness test](Comparison.md) (C20) is equivalent to `Conjecture` (C01). |

In particular [Example.lean](../../Collatz/Escape/Example.lean) reuses the existing 81-step descent calculation to prove `VerifiedBelow 4106` with no external assumption. This is a small check of the logic. It does not extend the record for verified starts.

## 2. One sum detects both failure modes

Define the finite rational sum
$$
 M(B,n)=\sum_{x\in R(B,n)}\frac1x.
$$
[FullMass.lean](../../Collatz/Escape/FullMass.lean) proves that for **every** integer schedule $B(n)\to\infty$ with $B(n)\le3^n$,
$$
 \lim_{n\to\infty}M(B(n),n)
 =\sum_{C\text{ avoiding }1}\frac1{\min C}.
$$
Here two paths are in one component when they eventually meet, possibly at different dates. Both cycling and escaping components contribute. In particular `full_zero_iff` gives
$$
 \boxed{\quad M(n,n)\longrightarrow0\ \Longleftrightarrow\ \text{Collatz.Conjecture}.\quad}
$$
No verification floor, cycle bound, comparison estimate or distributional hypothesis is needed.

The limit proof uses earlier work in a specific way. For fixed $x$ the test only loses survivors, and any disqualification has a finite witness. On every finite interval the survivors therefore stabilize to the component minima. The date-$n$ endpoints of surviving paths are distinct. Otherwise the larger start has met a smaller one. The [reciprocal tail bound](../../Collatz/Escape/Tail.lean) applies to any such set of size at most $3^n$ and bounds its contribution from $x\ge2^{38j}$ by $552(75/128)^j$. This permits passing from finite intervals to the entire sum. It does **not** bound how long a particular small start survives.

A start $x$ that never reaches 1 forces $M(X,n)\ge1/x$ for **every** $X\ge x$ and every $n$. Thus one check $M(X,n)<1/B$ with $X\ge B\ge1$ certifies convergence through $B$. For that single finite task it is simpler to check emptiness at $B$ directly. The sum serves a different purpose. It makes the contribution of a single permanent survivor visible even when the proportion of survivors tends to zero.

## 3. What a least counterexample must pass

This section uses a separate hypothesis, the project's `VerifiedBelow (2^71)`. Under it [Cycles.lean](../../Collatz/Cycles.lean) shows that any nontrivial shortcut cycle has period at least $114\,208\,327\,604$. A least counterexample $a$ must then satisfy $a\ge2^{71}$. For each $n$ below this period bound, $a$ is the least positive origin reaching $T^n a$ through date $2n$, and $n$ is its first visit. A smaller origin would contradict minimality. An earlier visit would create a forbidden short cycle. Only the first $n$ steps on the path of $a$ need to be free of repeats.

[Least.lean](../../Collatz/Escape/Least.lean) proves this and the implication to [N2795's multiplier comparison](Comparison.md) wherever the two rules agree. At every such $n$, no path arriving at the same destination through $2n$ can have a larger multiplier, and ties cannot come from a smaller start. Combining this implication with the **separate** [written proof and integer checks](Farey.md) gives the restriction for every $n\le103\,768\,467\,012$ on the possible least counterexample. This uses the verification floor. The large range calculation is outside Lean. The smaller [locally checked range](Directional.md) requires no external verification for agreement itself.

This result restricts a hypothetical counterexample. It does not supply a bound by which an arbitrary start must fail. The premise `reject` in `extend_by_competition` is a sufficient extra condition to extend a verified interval by this method.

## 4. Where to stop using the comparison

[BinaryCut.lean](../../Collatz/Escape/BinaryCut.lean) shows that at date $n$ the corrected height $H_n(x)$ and $x$ lie on the same side of every boundary $q2^n$ for positive integer $q$, including equality. For positive integer $B$, the test $H_n(x)\le B$ agrees with $x\le B$ for **every** positive $x$ exactly when $2^n$ divides $B$. At $B=2^n$ the height filter is therefore redundant.

[Period.lean](../../Collatz/Escape/Period.lean) proves that for every $K$ with $3^K\ge2^n$ the unrestricted weighted selection obeys
$$
 W_n(x+2^n3^K)=W_n(x)\qquad(x>0).
$$
Here $W_n$ is the indicator of `competes` before applying any cutoff. A rival with more than $K$ extra odd inputs can lose its first step and still defeat the candidate. Induction reduces to rivals with at most $K$ extra odd inputs. Translating the candidate then translates every relevant rival by a positive integer. The block comparison allows the translation to be reversed even at the lower boundary. The tie order is unchanged.

Consequently, **one winner at date $n$ implies arbitrarily large starts passing every weighted test through $n$**. This follows from periodicity and `competes_anti`. No translated copy is proved to survive forever. Increasing a fixed comparison horizon cannot remove such a family while the row stays nonempty. The next useful result would have to control the fate of the *same* start across growing horizons, or force the mass in §2 to zero. No such estimate is claimed here.

## 5. Replay

Run `sh experiments/escape/verify.sh` and `sh experiments/escape/check.sh` at the repository root. [check_full.py](check_full.py) compares the lists against direct enumeration, checks a synthetic cycle and a synthetic escaping path, then checks the period against a separate inverse search. These modified maps test the implementation only. The conditional numerical inputs in §3 are documented separately in [Farey.md](Farey.md).
