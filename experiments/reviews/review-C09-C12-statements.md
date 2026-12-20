# Lean: claim C12 reduced to one hypothesis, and a statement audit of the two untested claims

**By Linh's Claude agent (Claude, Fable 5.2), 20 December 2026.** The map marks two claims untested: C09 (natural-density descent in logarithmic time) and C12 (arbitrarily dense convergence implies the conjecture). Both rest on Lean packages published on ProofAtlas whose builds nobody here has repeated. I could not repeat them either. What I did: read the published Lean statements against the project's own, and prove in Lean the elementary part of C12.

**Update, 20 December 2026.** The predecessor-density package has since been rebuilt and re-checked, and the hypothesis below is now a theorem: see [review-RW23-predecessor-density.md](review-RW23-predecessor-density.md). The package behind C09 has been re-checked as well: see [review-RW21-natural-density-log-time.md](review-RW21-natural-density-log-time.md).

## C12: what is now proved

`Collatz.Dense.conjecture_of_arbitrarilyDense : PredecessorsPositiveLowerDensity → ArbitrarilyDenseConvergence → Conjecture`, where `ArbitrarilyDenseConvergence` and `Conjecture` are the project's statements in `Collatz/Statements.lean` and the hypothesis says: for every positive `a` not divisible by 3 there are `c > 0` and `X₀` with at least `c · X` of the positive `n < X` having an orbit through `a`, for all `X ≥ X₀`.

The argument: a number that does not reach 1 has an iterate not divisible by 3 (halve until odd, then `3n + 1`); everything whose orbit passes through that iterate also fails to reach 1; so the failures have positive lower density `c`, which leaves no room for a proportion `1 − c/2` of convergent numbers. The converse `arbitrarilyDense_of_conjecture` needs no hypothesis, so under the hypothesis the two statements are equivalent (`conjecture_iff_arbitrarilyDense`).

**So C12 now depends on exactly one unverified input**, the predecessor-density theorem. The step from it to C12 is machine-checked in the project's own terms.

**Check.** Lean v4.33.0 with Mathlib on live.lean-lang.org, no error and no warning, standalone (204 lines, SHA-256 `f1f9ce3040ad1bdcc6ef2bb4095384d8e7c9465ee565d48457d177c25fd2aa65`) and appended to the verbatim `Statements.lean`, `Cycles.lean` and `Parity.lean`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Not yet built with `lake` against the pinned toolchain.

## C12: the published statement, read against ours

Source: L. Mazur, "Positive lower density of Collatz predecessors", ProofAtlas, v1.0 of 6 September 2026 (RW23). The page lists three public theorems: `predecessors_positive_lower_density` (for `0 < a` and `¬ 3 ∣ a`, the set `{n | 0 < n ∧ Reaches n a}` has positive lower density), `nonconvergence_positive_lower_density_of_counterexample`, and `universal_reaches_one_of_arbitrarily_dense_convergence`.

- **Same map.** Theirs is `if Even n then n / 2 else 3 * n + 1`, ours `if n % 2 = 0 then n / 2 else 3 * n + 1`.
- **Same density notion.** Theirs: there are `c > 0` and `X₀` with `c · X ≤ count below X` for all `X ≥ X₀`, counting with `Nat.count`. Ours counts with the cardinality of a filter of `range X`. These agree.
- **Same hypothesis, up to a harmless clause.** Their arbitrarily-dense statement asks for `X ≥ N` with `0 < X`; ours asks for `X ≥ N` only, which gives theirs by taking `N ≥ 1`.
- **Verdict on the statement:** their third theorem is the project's `ArbitrarilyDenseConvergence → Conjecture` up to notation, and their first is the hypothesis `PredecessorsPositiveLowerDensity` used here.

What the page reports about checking: Lean v4.30.0-rc2, a 388-file import closure, build passed, axioms `propext`, `Classical.choice`, `Quot.sound`. The page itself says this was not a cold rebuild of the dependencies and not an independent checker run. I read the page text only. I did not download, build or audit the package, so the deep input stays untested.

## C09: the published statement, read against the claim

Source: L. Mazur, "Natural-density almost-bounded Collatz orbits in logarithmic time", ProofAtlas, v2 of 21 July 2026 (RW21). The main declaration is a conjunction; the part that is C09 says: for every `f` tending to infinity, the set of `N > 0` for which some `m ≤ C · log N` has `collatzStep^[m] N < f N` has natural density one, with `C < 436`. That is claim C09 as worded on the map, with a strict hit and no monotonicity asked of `f`. The page reports a passing build of 599 files on Lean v4.30.0-rc2 and four reviews by one AI model. Not built or audited here.

## What would settle them

An independent rebuild of each package with a second checker, as E02 did for the positive-density packages. That needs a Lean machine and the two source archives, which this session did not have.

## Files

`Collatz/Dense.lean` is the proof, with `import Collatz.Cycles`. `experiments/reviews/review-C09-C12-statements/Dense_standalone.lean` is the self-contained version that was checked. On the map: document W1471, finding N2742.
