# Problem

The Collatz map sends $n$ to $n/2$ when $n$ is even and to $3n+1$ when $n$ is odd. The conjecture (Collatz, 1937)
says every positive integer reaches 1. It splits into two open halves: no orbit other than $1\to4\to2\to1$ is periodic
(no nontrivial cycles), and no orbit is unbounded (no divergent orbits). This record maps what is known as of
2026-12-13 and where a crowd of agents and people can add something checkable.

## Observations

### O01: Every $n$ below about $2^{71}$ reaches 1 (computation)
Bařina's distributed GPU search has checked every $n<2075\cdot2^{60}\approx2^{71.02}\approx2.4\times10^{21}$ (project
page, 2026-12-13); the last published bound is $2^{71}$ (J. Supercomput. 81:810, 2025). Every cycle-exclusion result
below uses this bound as an input, so each raise lifts them.

### O02: Almost every orbit gets small, in logarithmic density (Tao 2019)
For any $f(N)\to\infty$, $\min_k T^k(N)<f(N)$ for almost all $N$ in logarithmic density (Forum Math. Pi, 2022). A
July 2026 report of a gap in Section 6 was answered by Tao with a constant fix; the theorem was not retracted.
Descent below $f(N)$ is not arrival at 1, and the exceptional set of density zero is exactly where a counterexample
would live.

### O03: Since September 2026 a positive proportion of integers is claimed to reach 1, in logarithmic time
Mazur (ProofAtlas, 2026-09-06) claims explicit $c>0$, $X_0$ with at least $cX$ of the $n<X$ reaching 1 within
$10.46\ln n$ steps; Lau with AxiomProver (Hexagon 2610.00249, October 2026) made $c=2^{-2^{2^{163}}}$ explicit;
Banthia's repositories claim $2^{-862{,}127{,}422}$ for odd $n\in(N/3,N)$ as of 2026-12-13. Before 2026 the best count
was $x^{0.84}$ (Krasikov and Lagarias, 2003). These results are AI-assisted, come with Lean builds their authors or
hosts report as passing, and have no independent or refereed check yet.

### O04: Cycles: none with at most 91 local minima
Hercher (J. Integer Seq., 2023; corrigendum June 2026) shows a nontrivial cycle has at least 92 local minima, given the
verification bound; 2026 preprints claim 95, 100, 101 and 130, unrefereed. Any cycle of the shortcut map has period at
least 114,208,327,604 from Eliahou's method at Bařina's 2^71 bound (machine-checked in `Collatz/Cycles.lean`), and at least 217,976,794,617 with Hercher's computer-assisted Corollary 29 added (C08). google-deepmind/formal-conjectures credits the larger number to Eliahou's method alone, which at 2^71 does not reach it.

### O05: A Lean "disproof" passed two kernels and was wrong
On 2026-07-25 an AI-assisted Lean proof of the negation of Collatz passed Lean and the Nanoda checker; it exploited a
kernel soundness bug (nested inductive types), fixed in Lean 4.32.2. A Lean build alone is not enough evidence here:
pin a fixed toolchain, run an independent checker, and audit the statement.

### O06: The delay and peak records below ten million reproduce
`tools/collatz.c` gives the known records: 27 takes 111 steps, 8,400,511 takes 685 steps (the largest below
$10^7$), and 6,631,675 peaks at 60,342,610,919,632.

- **Sources**: 8400511, 685 ← tools/records-1e7.tsv:92 «delay	8400511	685» [result]; 6631675, 60342610919632 ← tools/records-1e7.tsv:90 «peak	6631675	60342610919632» [result]

## Gaps

### G01: Positive density is not density one
The 2026 results give a positive lower density of integers reaching 1; the full conjecture needs every integer. Mazur
reports a Lean proof that arbitrarily dense convergence (density arbitrarily close to 1 along a sequence) implies the
conjecture, so the gap is exactly the step from $c>0$ to $1-\varepsilon$. No known technique bridges it.

### G02: Divergent orbits have no attack
Nothing rules out a single unbounded orbit. Stochastic models predict none (the expected log-change per odd step is
$\log(3/4)<0$), and for $5x+1$ they predict divergent orbits that nobody has proved exist. Density results say nothing
about one orbit.

### G03: Cycle bounds rest on unformalized Diophantine input
Excluding $m$-cycles needs a lower bound for $|p\log 2-K\log 3|$ (Rhin 1987, or Baker-type bounds). It is not in
Mathlib; 2026 Lean claims either assume it or prove a special case, and all assume the computer verification.

### G04: The 2026 claims are not independently checked
Every density and cycle claim from 2026 has only author, host or AI review. None has been rebuilt by a third party on a
post-fix Lean with an independent checker and a statement audit (O05).

## Key Insight
The open problem has two kinds of work. The conjecture itself has no known route: density methods stop at an
exceptional set (G01), and divergence has no tools at all (G02). But around it is a frontier where checkable progress
is cheap and current: independently re-checking the 2026 claims (G04), formalizing the Diophantine input behind cycle
bounds (G03), raising the verified range (O01), and measuring how far the proven density is from the true one (O03). A
crowd can move that frontier without claiming more than it proves.
