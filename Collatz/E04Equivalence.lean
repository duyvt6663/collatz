import Mathlib
import Collatz.Statements

/-!
# E04: Equivalence of Collatz Conjecture with No Nontrivial Cycles and No Divergent Orbits

This file proves the equivalence:
`Collatz.Conjecture ↔ Collatz.NoNontrivialCycles ∧ Collatz.NoDivergentOrbits`
-/

namespace Collatz

-- Helper lemma: 1, 2, 4 form a cycle and all reach 1
lemma cycle_124_reachesOne (n : ℕ) (h : n = 1 ∨ n = 2 ∨ n = 4) :
    ReachesOne n := by
  cases h with
  | inl h => rw [h]; use 0; simp
  | inr h => cases h with
    | inl h => rw [h]; use 1; simp [T]
    | inr h => rw [h]; use 2; simp [T]; norm_num

-- Helper lemma: T^[k] 1 ∈ {1, 2, 4} for all k
lemma T_iterate_1_mem_cycle (k : ℕ) : T^[k] 1 = 1 ∨ T^[k] 1 = 2 ∨ T^[k] 1 = 4 := by
  induction k with
  | zero => simp; left; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases ih with
    | inl h => rw [h]; simp [T]; right; left; rfl
    | inr h => cases h with
      | inl h => rw [h]; simp [T]; right; right; rfl
      | inr h => rw [h]; simp [T]; left; rfl

-- Helper lemma: If n reaches 1, then its orbit is bounded
lemma reachesOne_implies_bounded (n : ℕ) (h : ReachesOne n) :
    ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B := by
  obtain ⟨m, hm⟩ := h
  -- The maximum in the orbit is the max of the first m+1 iterates and 4
  use max ((Finset.range (m + 1)).sup (fun i => T^[i] n)) 4
  intro k
  by_cases hk : k ≤ m
  · -- k ≤ m: T^[k] n is in the first m+1 iterates
    have : T^[k] n ≤ (Finset.range (m + 1)).sup (fun i => T^[i] n) :=
      Finset.le_sup (Finset.mem_range.mpr hk)
    apply le_trans this
    apply le_max_left
  · -- k > m: write k = m + r
    push_neg at hk
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hk
    rw [hr, Function.iterate_add_apply, hm]
    -- Now T^[r] 1 ≤ 4
    have : T^[r] 1 ≤ 4 := by
      have h_mem := T_iterate_1_mem_cycle r
      cases h_mem with
      | inl h => rw [h]; norm_num
      | inr h => cases h with
        | inl h => rw [h]; norm_num
        | inr h => rw [h]; norm_num
    apply le_trans this
    apply le_max_right

-- Helper lemma: If orbit is bounded, there exists a periodic point
lemma bounded_implies_periodic_point (n : ℕ) (hbound : ∃ B, ∀ k, T^[k] n ≤ B) :
    ∃ i j, i < j ∧ T^[i] n = T^[j] n := by
  obtain ⟨B, hB⟩ := hbound
  -- Consider the first B+2 iterates: T^[0] n, T^[1] n, ..., T^[B+1] n
  -- These are B+2 values, each ≤ B, so by pigeonhole, two must be equal
  by_contra h
  push_neg at h
  -- h says: for all i < j ≤ B+1, T^[i] n ≠ T^[j] n
  -- This means the function i ↦ T^[i] n is injective on {0, 1, ..., B+1}
  -- But the codomain has at most B+1 elements (0 to B), contradiction
  have h_inj : ∀ i j, i < B + 2 → j < B + 2 → T^[i] n = T^[j] n → i = j := by
    intro i j hi hj hij
    by_contra hne
    have : i < j ∨ j < i := Nat.lt_or_gt_of_ne hne
    cases this with
    | inl hlt => exact h i j hlt hij
    | inr hlt => exact h j i hlt hij.symm
  -- Now we show that the image has B+2 distinct elements
  have h_distinct : (Finset.image (fun i => T^[i] n) (Finset.range (B + 2))).card = B + 2 := by
    apply Finset.card_image_of_injective
    intro i hi j hj hij
    exact h_inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  -- But the image is contained in {0, 1, ..., B}
  have h_subset : Finset.image (fun i => T^[i] n) (Finset.range (B + 2)) ⊆ Finset.range (B + 1) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have : T^[i] n ≤ B := hB i
    apply Finset.mem_range.mpr
    omega
  have : (Finset.image (fun i => T^[i] n) (Finset.range (B + 2))).card ≤ (Finset.range (B + 1)).card :=
    Finset.card_le_card h_subset
  rw [h_distinct, Finset.card_range (B + 1)] at this
  omega

-- Helper lemma: If n is periodic with period k > 0, then T^[m] n = T^[m % k] n
lemma periodic_mod (n k : ℕ) (hk : 0 < k) (hperiod : T^[k] n = n) (m : ℕ) :
    T^[m] n = T^[m % k] n := by
  have hmod : m % k < k := Nat.mod_lt m hk
  have : m = k * (m / k) + m % k := Nat.mod_add_div m k
  rw [this, Function.iterate_add_apply]
  have : T^[k * (m / k)] n = n := by
    induction m / k with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply]
      have : T^[k] (T^[k * q] n) = T^[k * q] n := by
        rw [ih, hperiod]
      rw [this]
  rw [this]

-- Main theorem
theorem equivalence : Conjecture ↔ NoNontrivialCycles ∧ NoDivergentOrbits := by
  constructor
  · -- Forward direction: Conjecture → NoNontrivialCycles ∧ NoDivergentOrbits
    intro h_conj
    constructor
    · -- Prove NoNontrivialCycles
      intro n k hn hk hperiod
      -- n is periodic with period k > 0, so T^[k] n = n
      -- By Conjecture, n reaches 1
      have h_reaches : ReachesOne n := h_conj n hn
      -- Since n reaches 1 and is periodic, n must be in {1, 2, 4}
      obtain ⟨m, hm⟩ := h_reaches
      -- By periodicity, T^[m % k] n = T^[m] n = 1
      have h1 : T^[m % k] n = 1 := by
        rw [← periodic_mod n k hk hperiod m, hm]
      -- Let r = m % k, so T^[r] n = 1 and r < k
      have hr_lt : m % k < k := Nat.mod_lt m hk
      -- Then n = T^[k] n = T^[k - r] (T^[r] n) = T^[k - r] 1
      have : n = T^[k - (m % k)] 1 := by
        have : n = T^[k] n := hperiod
        have : T^[k] n = T^[k - (m % k)] (T^[m % k] n) := by
          rw [← Function.iterate_add_apply]
          congr
          omega
        rw [h1, this] at this
        exact this.symm
      -- Now n = T^[k - (m % k)] 1, and T^[anything] 1 ∈ {1, 2, 4}
      have h_mem := T_iterate_1_mem_cycle (k - (m % k))
      rw [this]
      exact h_mem
    · -- Prove NoDivergentOrbits
      intro n hn
      exact reachesOne_implies_bounded n (h_conj n hn)
  · -- Backward direction: NoNontrivialCycles ∧ NoDivergentOrbits → Conjecture
    intro h
    obtain ⟨h_nontrivial, h_bounded⟩ := h
    intro n hn
    -- By NoDivergentOrbits, the orbit of n is bounded
    have hbound := h_bounded n hn
    -- By bounded_implies_periodic_point, there exist i < j with T^[i] n = T^[j] n
    obtain ⟨i, j, hlt, heq⟩ := bounded_implies_periodic_point n hbound
    -- Let k = j - i > 0, then T^[k] (T^[i] n) = T^[i] n
    have hk_pos : 0 < j - i := Nat.sub_pos_of_lt hlt
    have hperiod : T^[j - i] (T^[i] n) = T^[i] n := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (Nat.le_of_lt hlt), heq]
    -- We need to show T^[i] n > 0
    have h_pos : 0 < T^[i] n := by
      induction i with
      | zero => exact hn
      | succ d ih =>
        rw [Function.iterate_succ_apply]
        have : T (T^[d] n) > 0 := by
          have : T^[d] n > 0 := ih
          unfold T
          split
          · omega
          · omega
        exact this
    -- By NoNontrivialCycles, T^[i] n ∈ {1, 2, 4}
    have h_mem : T^[i] n = 1 ∨ T^[i] n = 2 ∨ T^[i] n = 4 :=
      h_nontrivial (T^[i] n) (j - i) h_pos hk_pos hperiod
    -- Since T^[i] n ∈ {1, 2, 4}, it reaches 1
    have : ReachesOne (T^[i] n) := cycle_124_reachesOne (T^[i] n) h_mem
    -- Therefore n reaches 1
    obtain ⟨k, hk⟩ := this
    use i + k
    rw [Function.iterate_add_apply, hk]

#check equivalence
#print axioms equivalence

end Collatz
