# Experiments

## E01: Delay and peak records below ten million
- **Setup**: tools/collatz.c (128-bit orbit values with an overflow guard), compiled with `cc -O2`, run to $n=10^7$ on an Apple laptop.
- **Metrics**: each new record of total stopping time (delay) and of orbit maximum (peak).
- **Verifies**: C16
- **Procedure**: `cc -O2 -o .build/collatz tools/collatz.c && ./.build/collatz 10000000 > tools/records-1e7.tsv`
- **Expected outcome**: the OEIS A006877 delay records and the known path records.
- **Status**: run
- **Started**: 2026-12-13T17:04+07:00
- **Summary**: 91 records in 3.8 s; delay record 685 at 8400511 ← tools/records-1e7.tsv:92 «delay	8400511	685»
- **Outcome**: pass: the records match the published tables
- **Evidence**: tools/records-1e7.tsv
- **Trace**: N03

## E02: Independent rebuild of the positive-density Lean packages
- **Setup**: AxiomMath/CollatzPositiveDensity (commit c2e1f71) and anotb/collatz-density-local (commit aeca071), each on its pinned toolchain and on a Lean at or after 4.32.2.
- **Metrics**: per package: builds or not; axioms of the main theorem; comparator result with Nanoda and with lean4lean; statement audit (K09) pass or fail with notes.
- **Verifies**: C10, C11
- **Procedure**: `lake exe cache get && lake build`; `lake exe comparator` on the Challenge statement; `#print axioms` on the main theorem; read the Challenge statement against the paper.
- **Expected outcome**: unknown; that is the point.
- **Status**: planned
- **Trace**: N04

## E03: How far is the proven density from the true one?
- **Setup**: tools/collatz.c extended to count, for $N=2^{20},\dots,2^{40}$, the odd $n<N$ (and odd $n\in(N/3,N)$) that reach 1 within $\lfloor10.46\ln n\rfloor$ steps.
- **Metrics**: the observed proportion per $N$, next to the proven lower bounds of C10 and C11.
- **Verifies**: C10
- **Procedure**: exhaustive count per $N$; one table and one chart.
- **Expected outcome**: a proportion near 1 that falls slowly with $N$, against proven bounds below $2^{-10^8}$.
- **Status**: planned
- **Trace**: N04

## E04: Prove the cycles-and-divergence equivalence in Lean
- **Setup**: Collatz/Statements.lean, pinned Mathlib.
- **Metrics**: `crafter proof check` status of the proof of `Conjecture ↔ NoNontrivialCycles ∧ NoDivergentOrbits`.
- **Verifies**: C02
- **Procedure**: prove it in a new file; never edit Statements.lean.
- **Expected outcome**: verified (axioms propext, Classical.choice, Quot.sound only).
- **Status**: planned
- **Trace**: N04
