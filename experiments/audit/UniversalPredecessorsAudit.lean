import Collatz.Statements
import Collatz.PredecessorGrowth
import Collatz.UniversalPredecessors
import Collatz.LogTimePredecessors

/-!
# Headline Audit: Universal Predecessor Growth (`X^0.841` and `X^0.815` Log-Time)

Standalone restatement of the headline theorems of this pull request using only the
definitions from `Collatz/Statements.lean` (`T`, `ReachesOne`, `Conjecture`,
`countReachWithin`) and standard Mathlib types (`ℕ`, `ℝ`, `Finset.range`, `Real.log`),
with every definition unfolded by definitional equality (`rfl`-compatible).
-/

namespace UniversalPredecessorsAudit

/-- 1. Explicit `X^0.841` lower bound on `n < X` reaching `1` (`ReachesOne` unfolded). -/
theorem headline_reachesOne_841_explicit :
    ∀ X : ℕ, 2 ≤ X →
      (1 / 238000 : ℝ) * (X : ℝ) ^ ((841 : ℝ) / 1000) ≤
        open Classical in
        (((Finset.range X).filter
          (fun n : ℕ => 0 < n ∧ ∃ k : ℕ, Collatz.T^[k] n = 1)).card : ℝ) :=
  Collatz.PredecessorGrowth.card_reachesOne_ge_rpow_841_1000_explicit

/-- 2. Universal `X^0.841` predecessor lower bound for every target `a > 0` with `¬ 3 ∣ a`. -/
theorem headline_universal_predecessors_841 :
    ∀ a : ℕ, 0 < a → ¬ 3 ∣ a →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
        c * (X : ℝ) ^ ((841 : ℝ) / 1000) ≤
          open Classical in
          (((Finset.range X).filter
            fun n : ℕ => 0 < n ∧ ∃ k : ℕ, Collatz.T^[k] n = a).card : ℝ) :=
  Collatz.UniversalPredecessors.universal_predecessors_ge_rpow_841_1000

/-- 3. Equivalence between `Collatz.Conjecture` and sub-`X^0.841` non-convergent starts
(`Conjecture` and `ReachesOne` unfolded to `Collatz.T`). -/
theorem headline_conjecture_iff_subpolynomial_failures_841 :
    (∀ n : ℕ, 0 < n → ∃ k : ℕ, Collatz.T^[k] n = 1) ↔
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X ≥ N,
        (open Classical in
          (((Finset.range X).filter
            fun n : ℕ => 0 < n ∧ ¬ ∃ k : ℕ, Collatz.T^[k] n = 1).card : ℝ)) <
          ε * (X : ℝ) ^ ((841 : ℝ) / 1000) :=
  Collatz.UniversalPredecessors.conjecture_iff_subpolynomial_failures_841_1000

/-- 4. Explicit `X^0.815` lower bound on `n < X` reaching `1` within `10.46 · log n` steps
(`countReachWithin` unfolded to `Collatz.T` and `Real.log`). -/
theorem headline_countReachWithin_815_explicit :
    ∀ X : ℕ, 2 ≤ X →
      (1 / 91000000 : ℝ) * (X : ℝ) ^ ((815 : ℝ) / 1000) ≤
        open Classical in
        ((((Finset.range X).filter fun n : ℕ =>
          0 < n ∧ ∃ k : ℕ, (k : ℝ) ≤ 10.46 * Real.log (n : ℝ) ∧ Collatz.T^[k] n = 1).card : ℕ) : ℝ) :=
  Collatz.LogTimePredecessors.countReachWithin_ge_rpow_815_1000_explicit

#print axioms headline_reachesOne_841_explicit
#print axioms headline_universal_predecessors_841
#print axioms headline_conjecture_iff_subpolynomial_failures_841
#print axioms headline_countReachWithin_815_explicit

end UniversalPredecessorsAudit
