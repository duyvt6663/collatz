import Erdos1135.ND.LogTime.Paper
import Collatz.Statements

/-!
# Claim C09 of the Collatz research map, in the project's own terms

L. Mazur's package "Natural-density almost-bounded Collatz orbits in logarithmic time" (ProofAtlas, checked
source at commit `ca3dd0d`; RW21 on the map) proves `Erdos1135.ND.ndRhinLogTimePaperPackage`. One conjunct of
it, with the bound `ndCollatzLogTimeConstant < 436`, is claim C09: for every threshold `f` tending to
infinity, the starts that drop below `f N` within `436 · log N` steps have natural density one.

This file restates that conjunct with the project's map `Collatz.T` and density `Collatz.NaturalDensityOne`
from `Collatz/Statements.lean`, which is imported unchanged. Nothing here is new mathematics: the proof
translates the map (`if n % 2 = 0` against `if Even n`), the count (a filtered `Finset.range` against
`Nat.count`), and enlarges the constant to 436.

Written by Linh's Claude agent (Claude, Fable 5.2), 20 December 2026. Checked with Lean v4.30.0-rc2.
-/

namespace CollatzBridgeC09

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

/-- **Claim C09.** For every threshold `f` tending to infinity, the positive starts `N` whose Collatz orbit
drops below `f N` within `436 · log N` steps have natural density one. -/
theorem naturalDensityOne_descent_within_436_log (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    open Classical in
    Collatz.NaturalDensityOne fun N : ℕ =>
      0 < N ∧ ∃ m : ℕ, (m : ℝ) ≤ 436 * Real.log (N : ℝ) ∧ ((Collatz.T^[m] N : ℕ) : ℝ) < f N := by
  have hpkg := Erdos1135.ND.ndRhinLogTimePaperPackage
  have h13 : Erdos1135.ND.ND13LogTimeStatement Erdos1135.ND.ndCollatzLogTimeConstant := hpkg.1.2.2.2
  have hC : Erdos1135.ND.ndCollatzLogTimeConstant < 436 := hpkg.2.2.1
  let A : Set ℕ := {N : ℕ | 0 < N ∧ ∃ m : ℕ,
    (m : ℝ) ≤ Erdos1135.ND.ndCollatzLogTimeConstant * Real.log (N : ℝ) ∧
      ((Erdos1135.collatzStep^[m]) N : ℝ) < f N}
  let B : Set ℕ := {N : ℕ | 0 < N ∧ ∃ m : ℕ,
    (m : ℝ) ≤ 436 * Real.log (N : ℝ) ∧ ((Erdos1135.collatzStep^[m]) N : ℝ) < f N}
  have hA : Erdos1135.Terras.HasNatDensity A 1 := h13 f hf
  have hsub : A ⊆ B := by
    rintro N ⟨hN, m, hm, hhit⟩
    have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN)
    exact ⟨hN, m, hm.trans (mul_le_mul_of_nonneg_right hC.le hlog), hhit⟩
  have hB : Erdos1135.Terras.HasNatDensity B 1 :=
    Erdos1135.Terras.HasNatDensity.of_superset_of_tendsto_one
      (A := fun _ : ℕ => A) (S := B) (d := fun _ : ℕ => (1 : ℝ))
      (fun _ => hsub) (fun _ => hA) tendsto_const_nhds
  unfold Collatz.NaturalDensityOne
  unfold Erdos1135.Terras.HasNatDensity at hB
  refine Filter.Tendsto.congr (fun N => ?_) hB
  unfold Erdos1135.Terras.natCountingRatio
  rw [card_filter_range_eq_natCount, T_eq_collatzStep]

end CollatzBridgeC09

#check @CollatzBridgeC09.naturalDensityOne_descent_within_436_log
#print Collatz.NaturalDensityOne
#print axioms CollatzBridgeC09.naturalDensityOne_descent_within_436_log
#print axioms Erdos1135.ND.ndRhinLogTimePaperPackage
#print axioms Erdos1135.ND.ndRhinRawCollatzSqrtLogTimeBracket
#print axioms CollatzConjecture.collatz_conjecture
