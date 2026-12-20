import Mathlib

/-! Prelude for standalone checking: verbatim copies of the declarations used from the project's
`Collatz/Statements.lean` and `Collatz/Cycles.lean`. In the repository these are imports. -/

namespace Collatz

/-- The Collatz map: `n / 2` for even `n`, `3n + 1` for odd `n`. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- `n` reaches 1 under the Collatz map. -/
def ReachesOne (n : ℕ) : Prop := ∃ k : ℕ, T^[k] n = 1

/-- **The Collatz conjecture (open).** Every positive integer reaches 1. -/
def Conjecture : Prop := ∀ n : ℕ, 0 < n → ReachesOne n

/-- **Arbitrarily dense convergence (open).** For every `ε > 0` there are arbitrarily large `X` with at least
`(1 - ε) X` of the `n < X` reaching 1. Mazur (2026) reports a Lean proof that this implies `Conjecture`. -/
def ArbitrarilyDenseConvergence : Prop :=
  open Classical in
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X ≥ N,
    (1 - ε) * X ≤ (((Finset.range X).filter fun n => 0 < n ∧ ReachesOne n).card : ℝ)

namespace Cycles

/-- [A7] -/
lemma iterate_T_one (k : ℕ) : T^[k] 1 = 1 ∨ T^[k] 1 = 4 ∨ T^[k] 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

end Cycles

end Collatz

/-!
# Arbitrarily dense convergence and the conjecture (claim C12)

`Collatz/Statements.lean` states `ArbitrarilyDenseConvergence`: for every `ε > 0` there are arbitrarily large
`X` with at least `(1 - ε) X` of the `n < X` reaching 1. Claim C12 says that this implies `Conjecture`.

This file proves the implication from one named hypothesis, `PredecessorsPositiveLowerDensity`: for every
positive target `a` not divisible by 3, the numbers whose orbit passes through `a` have positive lower density.
That statement is the main theorem of Mazur's "Positive lower density of Collatz predecessors" (ProofAtlas,
6 September 2026, `predecessors_positive_lower_density`), restated here for the project's map `T`. It is a
hypothesis in this file: its Lean package was not rebuilt or audited here.

* `exists_iterate_not_three_dvd`: every positive orbit contains a number not divisible by 3.
* `not_reachesOne_of_reaches`: a number whose orbit passes through a non-convergent number is non-convergent.
* `conjecture_of_arbitrarilyDense`: `PredecessorsPositiveLowerDensity → ArbitrarilyDenseConvergence →
  Conjecture`.
* `arbitrarilyDense_of_conjecture`: the converse, with no hypothesis.
* `conjecture_iff_arbitrarilyDense`: under the hypothesis the two statements are equivalent.
-/

namespace Collatz
namespace Dense

open Finset Collatz.Cycles

/-- **Positive lower density of predecessors, as a statement (not proved here).** For every positive target
`a` not divisible by 3 there are `c > 0` and `X₀` such that, for all `X ≥ X₀`, at least `c * X` of the positive
`n < X` have an orbit through `a`. -/
def PredecessorsPositiveLowerDensity : Prop :=
  open Classical in
  ∀ a : ℕ, 0 < a → ¬ 3 ∣ a → ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * X ≤ (((Finset.range X).filter fun n => 0 < n ∧ ∃ k : ℕ, T^[k] n = a).card : ℝ)

lemma T_pos' {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split_ifs <;> omega

lemma iterate_T_pos {n : ℕ} (hn : 0 < n) (j : ℕ) : 0 < T^[j] n := by
  induction j with
  | zero => exact hn
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact T_pos' ih

/-- Every positive orbit contains a number not divisible by 3: halve until odd, then one odd step gives
`3 n + 1`. -/
lemma exists_iterate_not_three_dvd (n : ℕ) (hn : 0 < n) : ∃ j : ℕ, ¬ 3 ∣ T^[j] n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h3 : 3 ∣ n
    · rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have hT : T n = n / 2 := by simp [T, h]
        obtain ⟨j, hj⟩ := ih (n / 2) (by omega) (by omega)
        refine ⟨j + 1, ?_⟩
        rw [Function.iterate_succ_apply, hT]
        exact hj
      · have hT : T n = 3 * n + 1 := by simp [T, h]
        refine ⟨1, ?_⟩
        rw [Function.iterate_one, hT]
        omega
    · exact ⟨0, h3⟩

/-- A number whose orbit passes through a number that does not reach 1 does not reach 1 either. -/
lemma not_reachesOne_of_reaches {x a : ℕ} (ha : ¬ ReachesOne a) (hx : ∃ k : ℕ, T^[k] x = a) :
    ¬ ReachesOne x := by
  rintro ⟨m, hm⟩
  obtain ⟨k, hk⟩ := hx
  rcases Nat.lt_or_ge m k with hlt | hle
  · have h2 : T^[k - m] 1 = a := by
      rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
      exact hk
    apply ha
    rcases iterate_T_one (k - m) with h | h | h
    · exact ⟨0, by rw [← h2, h]; rfl⟩
    · exact ⟨2, by rw [← h2, h]; decide⟩
    · exact ⟨1, by rw [← h2, h]; decide⟩
  · apply ha
    refine ⟨m - k, ?_⟩
    rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
    exact hm

/-- Two mutually exclusive properties cannot both be dense: their counts below `X` add up to at most `X`.
The decidability instances are taken from the hypotheses, whatever they are. -/
lemma add_le_of_exclusive {X : ℕ} {p q : ℕ → Prop} {ip : DecidablePred p} {iq : DecidablePred q} {u v : ℝ}
    (h1 : u ≤ ((@Finset.filter ℕ p ip (range X)).card : ℝ))
    (h2 : v ≤ ((@Finset.filter ℕ q iq (range X)).card : ℝ))
    (hexcl : ∀ n, p n → q n → False) : u + v ≤ X := by
  have hsum : (@Finset.filter ℕ p ip (range X)).card + (@Finset.filter ℕ q iq (range X)).card ≤ X := by
    rw [card_filter, card_filter, ← sum_add_distrib]
    refine le_trans (sum_le_sum (g := fun _ => 1) fun n _ => ?_) (le_of_eq (by simp))
    by_cases hp : p n <;> by_cases hq : q n <;> simp [hp, hq]
    exact hexcl n hp hq
  have hsum' : ((@Finset.filter ℕ p ip (range X)).card : ℝ)
      + ((@Finset.filter ℕ q iq (range X)).card : ℝ) ≤ X := by
    exact_mod_cast hsum
  linarith

/-- **Claim C12, from positive lower density of predecessors.** If the predecessors of every positive target
not divisible by 3 have positive lower density, then arbitrarily dense convergence implies the Collatz
conjecture. -/
theorem conjecture_of_arbitrarilyDense (hpred : PredecessorsPositiveLowerDensity)
    (hdense : ArbitrarilyDenseConvergence) : Conjecture := by
  intro n hn
  by_contra hnot
  obtain ⟨j, hj⟩ := exists_iterate_not_three_dvd n hn
  have hapos : 0 < T^[j] n := iterate_T_pos hn j
  have hanot : ¬ ReachesOne (T^[j] n) := by
    rintro ⟨k, hk⟩
    exact hnot ⟨k + j, by rw [Function.iterate_add_apply]; exact hk⟩
  obtain ⟨c, hc, X₀, hX⟩ := hpred (T^[j] n) hapos hj
  obtain ⟨X, hXN, hXd⟩ := hdense (c / 2) (by positivity) (max X₀ 1)
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hXN
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hXN
  have hsum := add_le_of_exclusive (hX X hX0) hXd
    (fun m hp hq => not_reachesOne_of_reaches hanot hp.2 hq.2)
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  nlinarith [hsum, mul_pos hc (lt_of_lt_of_le one_pos hXr)]

/-- If every positive integer reaches 1, then all `n < X` except `0` are counted. -/
lemma card_filter_pos_reaches (hconj : Conjecture) {X : ℕ} (hX : 1 ≤ X)
    {inst : DecidablePred fun n : ℕ => 0 < n ∧ ReachesOne n} :
    (@Finset.filter ℕ (fun n => 0 < n ∧ ReachesOne n) inst (range X)).card = X - 1 := by
  have hfilter : @Finset.filter ℕ (fun n => 0 < n ∧ ReachesOne n) inst (range X) = (range X).erase 0 := by
    ext n
    simp only [mem_filter, mem_range, mem_erase]
    constructor
    · rintro ⟨hnX, hn0, _⟩
      exact ⟨by omega, hnX⟩
    · rintro ⟨hn0, hnX⟩
      exact ⟨hnX, by omega, hconj n (by omega)⟩
  rw [hfilter, card_erase_of_mem (mem_range.mpr (by omega)), card_range]

/-- The converse needs no hypothesis: if every positive integer reaches 1, convergence is arbitrarily dense. -/
theorem arbitrarilyDense_of_conjecture (hconj : Conjecture) : ArbitrarilyDenseConvergence := by
  unfold ArbitrarilyDenseConvergence
  intro ε hε N
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨max N (M + 1), le_max_left _ _, ?_⟩
  have hXpos : 1 ≤ max N (M + 1) := le_trans (by omega) (le_max_right N (M + 1))
  have hMX : (M : ℝ) < ((max N (M + 1) : ℕ) : ℝ) := by
    have : M < max N (M + 1) := lt_of_lt_of_le (by omega) (le_max_right N (M + 1))
    exact_mod_cast this
  generalize max N (M + 1) = X at hXpos hMX ⊢
  rw [card_filter_pos_reaches hconj hXpos]
  have hcast : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
    rw [Nat.cast_sub hXpos]
    simp
  rw [hcast]
  have h1 : 1 < ε * (X : ℝ) := by
    have h2 := mul_lt_mul_of_pos_left (lt_trans hM hMX) hε
    rwa [mul_one_div_cancel hε.ne'] at h2
  linarith

/-- Under positive lower density of predecessors, the Collatz conjecture is equivalent to arbitrarily dense
convergence. -/
theorem conjecture_iff_arbitrarilyDense (hpred : PredecessorsPositiveLowerDensity) :
    Conjecture ↔ ArbitrarilyDenseConvergence :=
  ⟨arbitrarilyDense_of_conjecture, conjecture_of_arbitrarilyDense hpred⟩

end Dense
end Collatz

#print axioms Collatz.Dense.conjecture_of_arbitrarilyDense
#print axioms Collatz.Dense.arbitrarilyDense_of_conjecture
#print axioms Collatz.Dense.conjecture_iff_arbitrarilyDense
#eval Lean.versionString
#eval "SENTINEL-DENSE-STANDALONE"
