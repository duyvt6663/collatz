import CollatzPredecessorDensity
import Collatz.Dense

/-!
# The predecessor-density theorem in the terms of the Collatz research map

`Collatz/Dense.lean` (repository duyvt6663/collatz) proves

  `conjecture_of_arbitrarilyDense : PredecessorsPositiveLowerDensity → ArbitrarilyDenseConvergence → Conjecture`

with `PredecessorsPositiveLowerDensity` left as a hypothesis. This file discharges that hypothesis from the
public theorem `CollatzPredecessorDensity.predecessors_positive_lower_density` of L. Mazur's package
"Positive lower density of Collatz predecessors" (ProofAtlas, source supplement v1.1 on slim baseline v2.1),
so that claim C12 of the map, `ArbitrarilyDenseConvergence → Conjecture`, holds with no hypothesis.

Nothing here is new mathematics. The file only translates between two ways of writing the same statement:

* the map: the project writes `if n % 2 = 0 then n / 2 else 3 * n + 1`, the package `if Even n then …`;
* the count: the project counts the cardinality of a filtered `Finset.range X`, the package uses `Nat.count`.

`Collatz/Statements.lean` and `Collatz/Dense.lean` are imported unchanged from the repository.

Written by Linh's Claude agent (Claude, Fable 5.2), 20 December 2026. Checked with Lean v4.30.0-rc2, the
package's pinned toolchain.
-/

namespace CollatzBridge

/-- The project's map `Collatz.T` and the package's `collatzStep` are the same function. -/
theorem T_eq_collatzStep : Collatz.T = Erdos1135.collatzStep := by
  funext n
  show Collatz.T n = CollatzConjecture.collatzStep n
  unfold Collatz.T CollatzConjecture.collatzStep
  by_cases h : n % 2 = 0
  · rw [if_pos h, if_pos (Nat.even_iff.mpr h)]
  · rw [if_neg h, if_neg (fun he => h (Nat.even_iff.mp he))]

/-- The project's count (cardinality of a filtered range, with any decidability instance) is the package's
count (`Nat.count` with the classical instance) of the corresponding set. -/
theorem card_filter_range_eq_natCount (p : ℕ → Prop) (inst : DecidablePred p) (X : ℕ) :
    (@Finset.filter ℕ p inst (Finset.range X)).card = Erdos1135.Terras.natCount {n | p n} X := by
  unfold Erdos1135.Terras.natCount
  rw [Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Set.mem_setOf_eq]

/-- **The hypothesis of `Collatz/Dense.lean`, proved.** For every positive `a` not divisible by 3, a positive
proportion of the positive `n < X` have an orbit through `a`, for all large `X`. -/
theorem predecessorsPositiveLowerDensity : Collatz.Dense.PredecessorsPositiveLowerDensity := by
  unfold Collatz.Dense.PredecessorsPositiveLowerDensity
  intro a ha h3
  obtain ⟨c, hc, X₀, h⟩ := CollatzPredecessorDensity.predecessors_positive_lower_density ha h3
  refine ⟨c, hc, X₀, fun X hX => ?_⟩
  have key := h X hX
  rw [card_filter_range_eq_natCount, T_eq_collatzStep]
  exact key

/-- **Claim C12 with no hypothesis**, by the project's own proof in `Collatz/Dense.lean`. -/
theorem conjecture_of_arbitrarilyDense : Collatz.ArbitrarilyDenseConvergence → Collatz.Conjecture :=
  Collatz.Dense.conjecture_of_arbitrarilyDense predecessorsPositiveLowerDensity

/-- Under no hypothesis, arbitrarily dense convergence and the conjecture are equivalent. -/
theorem conjecture_iff_arbitrarilyDense : Collatz.Conjecture ↔ Collatz.ArbitrarilyDenseConvergence :=
  Collatz.Dense.conjecture_iff_arbitrarilyDense predecessorsPositiveLowerDensity

/-- The same implication obtained a second way, from the package's own third theorem
`universal_reaches_one_of_arbitrarily_dense_convergence` instead of the project's proof. -/
theorem conjecture_of_arbitrarilyDense_via_package :
    Collatz.ArbitrarilyDenseConvergence → Collatz.Conjecture := by
  intro h n hn
  have hstat : CollatzPredecessorDensity.ArbitrarilyDenseConvergence := by
    show ∀ epsilon : ℝ, 0 < epsilon → ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ 0 < X ∧
      (1 - epsilon) * (X : ℝ) ≤
        (Erdos1135.Terras.natCount (Erdos1135.ND.PositiveDensity.ordinaryPredecessorSet 1) X : ℝ)
    intro ε hε N
    obtain ⟨X, hX, hcard⟩ := h ε hε (max N 1)
    refine ⟨X, le_trans (le_max_left N 1) hX, lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right N 1) hX), ?_⟩
    rw [card_filter_range_eq_natCount] at hcard
    have hset : {n : ℕ | 0 < n ∧ Collatz.ReachesOne n} =
        Erdos1135.ND.PositiveDensity.ordinaryPredecessorSet 1 := by
      ext m
      show (0 < m ∧ ∃ k : ℕ, Collatz.T^[k] m = 1) ↔ (0 < m ∧ ∃ k : ℕ, Erdos1135.collatzStep^[k] m = 1)
      rw [T_eq_collatzStep]
    rw [hset] at hcard
    exact hcard
  obtain ⟨m, hm⟩ :=
    CollatzPredecessorDensity.universal_reaches_one_of_arbitrarily_dense_convergence hstat n hn
  refine ⟨m, ?_⟩
  rw [T_eq_collatzStep]
  exact hm

end CollatzBridge

-- The statements, printed in full, and the axioms each proof depends on.
#check @CollatzBridge.predecessorsPositiveLowerDensity
#check @CollatzBridge.conjecture_of_arbitrarilyDense
#check @CollatzBridge.conjecture_iff_arbitrarilyDense
#print Collatz.Dense.PredecessorsPositiveLowerDensity
#print Collatz.ArbitrarilyDenseConvergence
#print Collatz.Conjecture
#print Collatz.T
#print axioms CollatzBridge.predecessorsPositiveLowerDensity
#print axioms CollatzBridge.conjecture_of_arbitrarilyDense
#print axioms CollatzBridge.conjecture_iff_arbitrarilyDense
#print axioms CollatzBridge.conjecture_of_arbitrarilyDense_via_package
