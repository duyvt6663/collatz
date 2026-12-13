# Ideas

Categories: **route** (a line of attack on the conjecture or one of its halves), **frontier** (checkable progress near
the conjecture that does not claim it), **tooling** (what the other two need). Each idea is a candidate idea basin.

## I01: Density upgrade: from positive density to density one
- **Label**: density-upgrade
- **Category**: route
- **Status**: proposed
- **Summary**: Push the 2026 positive-lower-density theorems (O03) toward density $1-\varepsilon$, which by Mazur's reported reduction implies the conjecture (G01).
- **Note**: The constants are towers or huge single exponentials coming from a Fourier/van der Corput seed construction; improving them is real but does not approach density one. A bridge would need a new ingredient, e.g. a coalescence rate for merging orbits (Petojević and Tamura, 2026) or a mixing statement along the inverse tree. Cheap first step: measure the true proportion reaching 1 within $10.46\ln n$ (E03) so everyone knows the gap.
- **Claims**: C03, C04, C05, C09, C10, C11, C12

## I02: Cycle exclusion through Diophantine bounds
- **Label**: cycles-diophantine
- **Category**: route
- **Status**: proposed
- **Summary**: A nontrivial cycle forces $2^p$ to be very close to $3^K$; lower bounds for $|p\log2-K\log3|$ (Rhin, Baker-type) plus the verified range exclude cycles with few local minima ($m\le91$, Hercher 2023).
- **Note**: Frontier work: formalize the linear-form bound in Lean against Mathlib (G03), re-check the 2026 claims of $m\le95$ to $130$, and lift the cycle bounds whenever the verified range rises (I03). It cannot exclude all cycles by itself: the bound on $m$ grows only with the verified range.
- **Claims**: C07, C08

## I03: Verification frontier
- **Label**: verification
- **Category**: frontier
- **Status**: proposed
- **Summary**: Raise the range in which every $n$ is checked (O01) with Bařina's $O(k)$ lookup tables or Angeltveit's 2026 algorithm (arXiv:2602.10466), and publish checkable certificates.
- **Note**: Bařina's project already runs at about 5 s per $2^{40}$ numbers on a modern GPU; a crowd adds most by re-implementing Angeltveit's claimed scaling and cross-checking, not by duplicating the search.
- **Claims**: C06, C16
- **Trace**: N03

## I04: Independent re-check of the 2026 Lean and AI claims
- **Label**: recheck
- **Category**: frontier
- **Status**: proposed
- **Summary**: Rebuild each 2026 claim (Mazur, Lau, Banthia, the $m$-cycle papers) on a pinned post-fix Lean with an independent checker (comparator with Nanoda or lean4lean), audit that the formal statement says what the paper says, and record the result (G04).
- **Note**: The highest-value, lowest-risk work available: it needs CPU, care and no new mathematics, and O05 shows why it matters. Each re-check is one experiment with a clear pass or fail.
- **Claims**: C09, C10, C11, C12, C15
- **Trace**: N02

## I05: Rewriting systems and SAT termination
- **Label**: rewriting-sat
- **Category**: route
- **Status**: proposed
- **Summary**: Yolcu, Aaronson and Heule (CADE 2021) encode Collatz as termination of a mixed binary-ternary string-rewriting system and prove weakened systems terminate with SAT-found matrix interpretations.
- **Note**: Natural matrix interpretations cannot prove the full system; open: other interpretation classes, larger matrices, and certificates for subsets of residue classes.
- **Claims**: C14

## I06: 2-adic and dynamical structure
- **Label**: dynamics
- **Category**: route
- **Status**: proposed
- **Summary**: Work with the extension of the map to the 2-adic integers (conjugate to a shift, Lagarias 1985; Bernstein and Lagarias 1996), the inverse tree, and stochastic models (Kontorovich, Lagarias, Sinai) to find invariants that a counterexample would violate.
- **Note**: Gives the language of every density result; no route from it to the conjecture is known.

## I07: Generalizations and undecidability
- **Label**: generalizations
- **Category**: route
- **Status**: proposed
- **Summary**: Generalized Collatz maps are undecidable (Conway 1972; Kurtz and Simon 2007, $\Pi^0_2$-complete), and Collatz-like Turing machines sit at the Busy Beaver frontier (Antihydra in BB(6)); test which proof ideas survive for $qx+1$ and other maps.
- **Note**: A method that proves too much (works for $5x+1$, where divergence is expected) is wrong; use generalizations as a filter for proposed arguments.
- **Claims**: C13

## I08: Machine learning on Collatz
- **Label**: learning
- **Category**: tooling
- **Status**: proposed
- **Summary**: Transformers learn the long Collatz step in some bases (99.7% in bases 24 and 32, about 25% in base 3; Charton and Narayanan, arXiv:2511.10811) and their errors are structured; learned models can propose residue-class patterns and certificates for humans and provers to check.
- **Note**: Never evidence for the conjecture on its own; useful as a generator of conjectures and certificates.

## I09: Paradoxical sequences and Terras' conjecture
- **Label**: paradoxical
- **Category**: route
- **Status**: proposed
- **Summary**: Rozier and Terracol (Discrete Math., 2026) study "paradoxical" sequences, whose stopping time exceeds the prediction from their share of odd steps, and give evidence there are finitely many, as Terras conjectured.
- **Note**: A concrete object to enumerate and bound with computers; the reduction to the conjecture should be checked in the paper before relying on it.

## I10: No divergent orbits
- **Label**: divergence
- **Category**: route
- **Status**: proposed
- **Summary**: Prove some orbit-by-orbit bound, or derive a contradiction from an unbounded orbit (G02).
- **Note**: The least developed half. Recorded so the map shows it is empty, not forgotten.
- **Claims**: C01, C02
