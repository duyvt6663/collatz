import Collatz.Statements
import Collatz.PolylogDescent

/-!
# Headline Audit: Almost-All Polylogarithmic Descent in Logarithmic Time

Standalone restatement of the headline theorems of this pull request using only the
definitions from `Collatz/Statements.lean` (`T`, `orbitMin`, `NaturalDensityOne`,
`LogDensityOne`, `Tao`) and standard Mathlib types (`ℕ`, `ℝ`, `Filter.Tendsto`,
`Filter.atTop`, `nhds`, `Finset.range`, `Real.log`), with `NaturalDensityOne` unfolded.
-/

namespace PolylogDescentAudit

/-- 1. Natural density `1` of `n < N` drop below `(log n)^840` within `55 · log n` steps of `T`
(`NaturalDensityOne` unfolded). -/
theorem headline_naturalDensityOne_polylog_logTime :
    open Classical in
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter fun n : ℕ =>
          ∃ j : ℕ, (j : ℝ) ≤ 55 * Real.log (n : ℝ) ∧
            (Collatz.T^[j] n : ℝ) < (Real.log (n : ℝ)) ^ (840 : ℕ)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) :=
  Collatz.PolylogDescent.naturalDensityOne_polylog_logTime

/-- 2. Natural density `1` of `n` satisfy `orbitMin n < (log n)^840` (`NaturalDensityOne` unfolded). -/
theorem headline_naturalDensityOne_orbitMin_polylog :
    open Classical in
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter fun n : ℕ =>
          (Collatz.orbitMin n : ℝ) < (Real.log (n : ℝ)) ^ (840 : ℕ)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) :=
  Collatz.PolylogDescent.naturalDensityOne_orbitMin_polylog

/-- 3. Korenblum / Allouche power descent: for every `c > 0`, natural density `1` of `n` satisfy
`orbitMin n < n^c`. -/
theorem headline_korenblum_power_descent (c : ℝ) (hc : 0 < c) :
    open Classical in
    Collatz.NaturalDensityOne (fun n : ℕ => (Collatz.orbitMin n : ℝ) < (n : ℝ) ^ c) :=
  Collatz.PolylogDescent.korenblum_power_descent c hc

/-- 4. Abelian bridge (`C09 → C05`): natural-density almost-all descent below every `f → ∞`
implies `Collatz.Tao`. -/
theorem headline_tao_of_naturalDensity_descent :
    (∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
      open Classical in Collatz.NaturalDensityOne fun n => (Collatz.orbitMin n : ℝ) < f n) →
    Collatz.Tao :=
  Collatz.PolylogDescent.tao_of_naturalDensity_descent

#print axioms headline_naturalDensityOne_polylog_logTime
#print axioms headline_naturalDensityOne_orbitMin_polylog
#print axioms headline_korenblum_power_descent
#print axioms headline_tao_of_naturalDensity_descent

end PolylogDescentAudit
