# Claims

Known results are recorded as claims so the map shows their status. "supported" means refereed or reproduced; "untested" means claimed with a reported Lean build but no independent check; "hypothesis" means open.

## C01: The Collatz conjecture
- **Statement**: Every positive integer reaches 1 under the Collatz map. Lean: `Collatz.Conjecture` (Collatz/Statements.lean).
- **Status**: hypothesis
- **Conditions**: Open problem.
- **Falsification**: A positive integer whose orbit cycles without reaching 1 or grows without bound.
- **Dependencies**: C02
- **Provenance**: Collatz (1937); Lagarias (1985) survey.

## C02: The conjecture is equivalent to no nontrivial cycles and no divergent orbits
- **Statement**: `Conjecture ↔ NoNontrivialCycles ∧ NoDivergentOrbits` (Collatz/Statements.lean).
- **Status**: supported
- **Conditions**: Elementary: a bounded orbit of a positive integer is eventually periodic. Not yet proved in this repo's Lean.
- **Falsification**: Impossible once proved; a gap would be in the definitions.
- **Dependencies**: none
- **Provenance**: Folklore; Lagarias (1985).

## C03: Almost every n has a finite stopping time (Terras 1976, Everett 1977)
- **Statement**: The set of $n$ with some $k\ge1$ and $T^k(n)<n$ has natural density 1. Lean: `Collatz.TerrasEverett`.
- **Status**: supported
- **Conditions**: Refereed (Acta Arith. 30, 1976; Adv. Math. 25, 1977).
- **Falsification**: n/a (proved).
- **Dependencies**: none
- **Provenance**: Terras (1976), Everett (1977).
- **Proof**: literature: RW06

## C04: At least $x^{0.84}$ integers below $x$ reach 1 (Krasikov and Lagarias 2003)
- **Statement**: For large $x$, the number of $n\le x$ whose orbit reaches 1 is at least $x^{0.84}$.
- **Status**: supported
- **Conditions**: Refereed (Acta Arith. 109, 2003). Superseded in strength by C10 if C10 holds.
- **Falsification**: n/a (proved).
- **Dependencies**: none
- **Provenance**: Krasikov and Lagarias (2003), difference inequalities; Korec (1994) and Applegate and Lagarias (1995) earlier exponents.
- **Proof**: literature: RW13
- **Sources**: 0.84 ← research/logic/related_work.md:104 «ities mod $3^k$; for $k=11$ it gives $\pi_a(x)>x^{0.841}$ for all large $x$ whenever $a\no» [input]

## C05: Almost all orbits attain almost bounded values (Tao 2019)
- **Statement**: For any $f(N)\to\infty$, $\min_k T^k(N)<f(N)$ for almost all $N$ in logarithmic density. Lean: `Collatz.Tao`.
- **Status**: supported
- **Conditions**: Refereed (Forum Math. Pi 10, e12, 2022; arXiv:1909.03562). A Section 6 gap reported in July 2026 was answered with a constant fix; not retracted.
- **Falsification**: n/a (proved).
- **Dependencies**: none
- **Provenance**: Tao (2019): approximate transport for the Syracuse random variable, Fourier decay on 3-adic cyclic groups.
- **Proof**: literature: RW17

## C06: Every $n$ below $2075\cdot2^{60}$ reaches 1 (Bařina)
- **Statement**: All $n<2075\cdot2^{60}\approx2^{71.02}$ reach 1. Lean: `Collatz.VerifiedBelow (2075 * 2^60)` (not proved in Lean).
- **Status**: supported
- **Conditions**: Computation, not a proof in Lean. Published to $2^{71}$ (J. Supercomput. 81:810, 2025); the rest from the live project page of 2026-12-13.
- **Falsification**: A starting value below the bound whose orbit does not reach 1.
- **Dependencies**: none
- **Provenance**: Bařina (2021, 2025); earlier Oliveira e Silva ($20\cdot2^{58}$, 2009).
- **Proof**: literature: RW40
- **Sources**: 2075 ← research/logic/related_work.md:320 «project page (13 Dec 2026) headlines $n<2075\cdot2^{60}\approx2^{71.02}$, not a » [input]

## C07: No nontrivial cycle has at most 111 local minima (computed: at most 136)
- **Statement**: `NoMCyclesUpTo 111`, given Bařina's verification below $2^{71}$ (within C06); a computed extension gives `NoMCyclesUpTo 136`.
- **Status**: supported
- **Conditions**: Two evidence levels. (1) $m\le111$: a short computer-assisted certificate using only refereed inputs (Bařina 2025's $2^{71}$ verification; Rhin 1987 via Simons and de Weger 2005, Lemma 12), independently refereed in this project (experiments/reviews/review-m-cycle-137.md; certificate experiments/friends/m-cycle-112/). Not peer reviewed outside the project. (2) $m\le136$: same refereed logic, with every finite search input computed by two independent implementations (experiments/friends/m-cycle-112/ and experiments/friends/m-cycle-137-replicate/); computation, not peer reviewed. Hercher (2023, J. Integer Seq. 26, Article 23.3.5, corrigendum 2026-06-14) gives $m\le91$ and is reproduced as a calibration. Ideas from Alick's two-rise and Marshall's three-rise bounds (2026, Lean, unrefereed; 112 duplicates Marshall's claim). Conditional on the verified range.
- **Falsification**: A cycle with $m\le111$ local minima (or $m\le136$ for the computed level), or a rise maximum above the certificate's tables.
- **Dependencies**: C06
- **Provenance**: Simons and de Weger (2005) for $m\le68$; Hercher (2023) for $m\le91$; this project (2026-12-15) for 111 and 136.
- **Proof**: literature: RW37
- **Sources**: 91 ← research/logic/related_work.md:296 « the proof of Theorem 21 (page 14) and keeps $m\le91$; the PDF text could not be read, so » [input]

## C08: A nontrivial cycle of the shortcut map has period at least 217,976,794,617
- **Statement**: Any nontrivial cycle of $T_1$ has at least 217,976,794,617 elements.
- **Status**: supported
- **Conditions**: Bařina's $2^{71}$ together with Hercher (2023) Corollary 29 (a computer search, not re-run). Eliahou's method at $2^{71}$ alone gives only 114,208,327,604 (`Collatz/Cycles.lean`, `period_ge_of_verified_2pow71`); google-deepmind/formal-conjectures (`le_period_collatzShortcut`) credits 217,976,794,617 to Eliahou's method alone, which is inaccurate. Machine-checked with Hercher as a hypothesis: `period_ge_of_hercher`.
- **Falsification**: A shorter cycle.
- **Dependencies**: C06
- **Provenance**: Eliahou (1993), Bařina (2025).
- **Proof**: literature: RW72
- **Sources**: 217976794617 ← research/logic/related_work.md:576 «bound $\ge217976794617$ (citing» [input]

## C09: Natural-density descent in logarithmic time (Mazur 2026)
- **Statement**: For thresholds $f\to\infty$, natural-density-one many $N$ descend below $f(N)$ within $436\log N$ steps.
- **Status**: untested
- **Conditions**: AI-assisted preprint on ProofAtlas (v2, 2026-07-21); Lean build reported passing by the host; reviews automated; no independent check.
- **Falsification**: A failed independent rebuild, or a statement audit showing the Lean theorem differs from the paper.
- **Dependencies**: C05
- **Provenance**: Mazur (2026), upgrading Tao from logarithmic to natural density.
- **Proof**: literature: RW21
- **Sources**: 436 ← research/logic/related_work.md:168 «use steps, and natural-density-one starts within $436\log N$ raw steps. The host reports a» [input]

## C10: A positive proportion of integers reach 1 within 10.46 ln n steps (Mazur; Lau)
- **Statement**: There are $c>0$, $X_0$ with at least $cX$ of the $n<X$ reaching 1 within $10.46\ln n$ steps; Lau: $c=2^{-2^{2^{163}}}$ for odd $n$. Lean: `Collatz.PositiveDensityLogTime 10.46`.
- **Status**: untested
- **Conditions**: AI-assisted preprints (Mazur, ProofAtlas, 2026-09-06; Lau with AxiomProver, Hexagon 2610.00249, October 2026); Lean builds reported by host and authors (AxiomMath/CollatzPositiveDensity, comparator run locally per README); no independent check.
- **Falsification**: A failed independent rebuild or statement audit.
- **Dependencies**: none
- **Provenance**: Mazur (2026), Lau (2026).
- **Proof**: literature: RW24
- **Sources**: 10.46 ← research/logic/related_work.md:192 «within $10.46\log n$ ordinary» [input]

## C11: Explicit density 2^-862,127,422 for odd n in (N/3, N) (Banthia, December 2026)
- **Statement**: At least $\lfloor N/2^{862{,}127{,}422}\rfloor$ odd $n\in(N/3,N)$ reach 1 within $\lfloor10.42818\ln n\rfloor$ steps.
- **Status**: untested
- **Conditions**: Self-reported in anotb/collatz-density and anotb/collatz-density-local (2026-12-13); Lean packages reported building; no comparator result for this case; no independent check. Earlier tower bounds by Davis ($2^{2^{2^{32}}}$, written proofs, no Lean) and Banthia ($2^{2^{2^{156}}}$, Lean with comparator).
- **Falsification**: A failed independent rebuild or statement audit.
- **Dependencies**: C10
- **Provenance**: Banthia (2026), building on Lau and Davis.
- **Proof**: literature: RW28
- **Sources**: 862 ← research/logic/related_work.md:224 «and $D=2^{862{,}127{,}422}$ for» [input]

## C12: Arbitrarily dense convergence implies the conjecture (Mazur 2026)
- **Statement**: `ArbitrarilyDenseConvergence → Conjecture` (Collatz/Statements.lean); also: if any $n$ fails to reach 1, the failures have positive lower density.
- **Status**: untested
- **Conditions**: Lean theorem in Mazur's ProofAtlas package (positive lower density of predecessors, 2026-09-06), build reported passing; no independent check.
- **Falsification**: A failed independent rebuild or statement audit.
- **Dependencies**: none
- **Provenance**: Mazur (2026).
- **Proof**: literature: RW23

## C13: Generalized Collatz problems are undecidable
- **Statement**: Whether a given generalized Collatz map (affine on residue classes) sends every input to 1 is undecidable (Conway 1972); the general problem is $\Pi^0_2$-complete (Kurtz and Simon 2007).
- **Status**: supported
- **Conditions**: Refereed. Says nothing about the specific $3x+1$ map.
- **Falsification**: n/a (proved).
- **Dependencies**: none
- **Provenance**: Conway (1972), Kurtz and Simon (2007).
- **Proof**: literature: RW62

## C14: Collatz is equivalent to termination of a rewriting system with no natural matrix-interpretation proof
- **Statement**: A mixed binary-ternary string-rewriting system terminates iff the conjecture holds; its unary form admits no termination proof by natural matrix interpretations, while SAT-found interpretations prove weakened systems terminate.
- **Status**: supported
- **Conditions**: Yolcu, Aaronson and Heule (CADE 2021; arXiv:2105.14697).
- **Falsification**: n/a (proved).
- **Dependencies**: none
- **Provenance**: Yolcu, Aaronson and Heule (2021).
- **Proof**: literature: RW68

## C15: The July 2026 Lean "disproof" of Collatz is invalid
- **Statement**: Ramana Kumar's AI-assisted Lean proof of the negation of the conjecture (2026-07-25) is unsound: it exploited a Lean kernel soundness bug, fixed in Lean 4.32.2.
- **Status**: supported
- **Conditions**: Paulson, "Why is it all in the kernel?" (2026-07-30); GIGAZINE (2026-08-03).
- **Falsification**: n/a.
- **Dependencies**: none
- **Provenance**: Paulson (2026).
- **Proof**: literature: RW73
- **Sources**: 4.32.2 ← research/logic/related_work.md:584 « it pass the second checker. Fix reported in Lean 4.32.2 on 28 Jul; de Moura's postmortem » [input]

## C16: Delay and peak records below ten million reproduce
- **Statement**: Below $10^7$ the longest orbit starts at 8,400,511 (685 steps) and the highest peak is 60,342,610,919,632, reached from 6,631,675; 27 takes 111 steps.
- **Status**: supported
- **Conditions**: Exhaustive run of tools/collatz.c to $10^7$ (E01); matches OEIS A006877 and Roosendaal's tables.
- **Falsification**: A different record from another implementation.
- **Dependencies**: none
- **Provenance**: E01.
- **Sources**: 8400511, 685 ← tools/records-1e7.tsv:92 «delay	8400511	685» [result]; 60342610919632 ← tools/records-1e7.tsv:90 «peak	6631675	60342610919632» [result]; 111 ← tools/records-1e7.tsv:14 «delay	27	111» [result]
