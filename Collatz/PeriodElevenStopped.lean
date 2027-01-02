import Collatz.PeriodEleven

/-!
# Two clipped squares control the stopped count

The estimates here are finite and apply to arbitrary probabilities.
The arithmetic comparison of the companion note is a separate argument.
-/

namespace Collatz.PeriodEleven.Stopped
open Finset

/-- Contribution to half the unnormalized stopped score. -/
noncomputable def gain (s p a x : ℝ) : ℝ :=
  if s+p < x*(p-a) then s+p else 0

/-- Errors on intermediate probabilities are charged at the actual fill level. -/
noncomputable def loss (s p x e : ℝ) : ℝ :=
  if s < x then
    if p ≤ e ∨ 1-e ≤ p then x*e else min (s+p) x
  else 0

/-- The lower square only grows at trials we either count or charge. -/
theorem lower_step {s p a x e d : ℝ}
    (hs : 0 ≤ s) (hp : 0 ≤ p) (hu : p ≤ 1) (ha : 0 ≤ a)
    (hx : 0 < x) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hc : d ≤ x*(1-a-e)-1 ∨ d = 0) :
    (min (s+p) d)^2 - (min s d)^2 ≤ 2*gain s p a x + 2*loss s p x e := by
  have hL : 0 ≤ loss s p x e := by
    unfold loss
    split
    · split
      · positivity
      · exact le_min (by linarith) hx.le
    · exact le_rfl
  have hG : 0 ≤ gain s p a x := by unfold gain; split <;> linarith
  by_cases h : d ≤ s
  · rw [min_eq_right (by linarith : d ≤ s+p), min_eq_right h]
    linarith
  have hc' := hc.resolve_right (by intro heq; linarith)
  have h1 : s+p < x*(1-a-e) := by linarith
  have h2 : s+p < x := by nlinarith [mul_nonneg hx.le ha, mul_nonneg hx.le he]
  have h3 : 0 ≤ min (s+p) d := le_min (by linarith) hd
  rw [min_eq_left (le_of_not_ge h)]
  have base : (min (s+p) d)^2 - s^2 ≤ 2*((s+p)*p) := by
    have h4 := min_le_left (s+p) d
    nlinarith [sq_nonneg p]
  have simple := mul_le_mul_of_nonneg_left hu (show 0 ≤ s+p by linarith)
  by_cases hit : s+p < x*(p-a)
  · rw [gain, if_pos hit]
    linarith
  have small : p < 1-e := by
    apply lt_of_mul_lt_mul_left _ hx.le
    linarith
  unfold loss
  rw [if_pos (by linarith : s < x)]
  split
  · rename_i test
    have low := test.resolve_right (not_le.mpr small)
    linarith [mul_le_mul h2.le low hp hx.le]
  · rw [min_eq_left h2.le]
    linarith

/-- On a counted step the rounding cost is at most the increment in fill. -/
theorem upper_step {s p a x e : ℝ}
    (hs : 0 ≤ s) (hp : 0 ≤ p) (hu : p ≤ 1) (ha : 0 ≤ a)
    (hx : 0 < x) (he : 0 ≤ e) :
    2*gain s p a x ≤ (min (s+p) x)^2 - (min s x)^2 +
      (min (s+p) x - min s x) + 2*loss s p x e := by
  unfold gain
  split
  · rename_i hit
    have below : s+p < x := by nlinarith [mul_nonneg hx.le ha]
    rw [min_eq_left below.le, min_eq_left (show s ≤ x by linarith)]
    have cost : (s+p)*(1-p) ≤ loss s p x e := by
      unfold loss
      rw [if_pos (by linarith : s < x)]
      split
      · rename_i h
        rcases h with lo | hi
        · nlinarith [mul_le_mul_of_nonneg_left lo hx.le, mul_nonneg hx.le ha]
        · exact mul_le_mul below.le (by linarith) (by linarith) hx.le
      · rw [min_eq_left below.le]
        nlinarith
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hu)]
  · have hL : 0 ≤ loss s p x e := by
      unfold loss
      split
      · split
        · positivity
        · exact le_min (by linarith) hx.le
      · exact le_rfl
    have h0 := le_min hs hx.le
    have h1 : min s x ≤ min (s+p) x := min_le_min (by linarith) le_rfl
    nlinarith

/-- Telescope both sides with the same stopped score and the same losses. -/
theorem clipped_squares (p : ℕ → ℝ) (n : ℕ) {a x e d : ℝ}
    (hp : ∀ j < n, 0 ≤ p j ∧ p j ≤ 1)
    (ha : 0 ≤ a) (hx : 0 < x) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hc : d ≤ x*(1-a-e)-1 ∨ d = 0) :
    let S := fun i => ∑ j ∈ range i, p j
    let B := 2 * ∑ j ∈ range n, gain (S j) (p j) a x
    let L := 2 * ∑ j ∈ range n, loss (S j) (p j) x e
    (min (S n) d)^2 ≤ B + L ∧ B ≤ (min (S n) x)^2 + min (S n) x + L := by
  intro S B L
  let f := fun i => (min (S i) d)^2
  let g := fun i => (min (S i) x)^2 + min (S i) x
  have hf : ∑ j ∈ range n, (f (j+1)-f j) = (min (S n) d)^2 := by
    rw [sum_range_sub, show f 0 = 0 by simp [f, S, min_eq_left hd], sub_zero]
  have hg : ∑ j ∈ range n, (g (j+1)-g j) = (min (S n) x)^2 + min (S n) x := by
    rw [sum_range_sub, show g 0 = 0 by simp [g, S, min_eq_left hx.le], sub_zero]
  have hs : ∀ j < n, 0 ≤ S j := by
    intro j hj
    exact sum_nonneg fun i hi => (hp i (lt_trans (mem_range.mp hi) hj)).1
  unfold B L
  rw [← hf, ← hg, mul_sum, mul_sum]
  constructor
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    have lt := mem_range.mp hj
    unfold f
    rw [show S (j+1) = S j + p j from sum_range_succ p j]
    exact lower_step (hs j lt) (hp j lt).1 (hp j lt).2 ha hx he hd hc
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    have lt := mem_range.mp hj
    unfold g
    rw [show S (j+1) = S j + p j from sum_range_succ p j]
    linarith only [upper_step (hs j lt) (hp j lt).1 (hp j lt).2 ha hx he]

/-- A hit within the next w slots of a zero run is detected by its first hit. -/
theorem last_zeros (u : ℕ → Bool) (a w b : ℕ)
    (first : u b = true) (after : a < b)
    (before : ∀ j, a ≤ j → j < b → u j = false) :
    (u a = false ∧ ∃ j, a < j ∧ j ≤ a+w ∧ u j = true) ↔ b-a ≤ w := by
  constructor
  · rintro ⟨_, j, hj, hj', hh⟩
    by_contra! h
    rw [before j (by omega) (by omega)] at hh
    contradiction
  · intro h
    exact ⟨before a le_rfl after, b, after, by omega, first⟩

open Collatz.Cycles

/-- A hit and a miss with this deadline gap cannot meet at the specified ages. -/
theorem meeting_delay {x y early late i j : ℕ}
    (yes : HitsBy x early) (no : ¬ HitsBy y late)
    (before : j < late) (clock : j + early ≤ i + late) :
    T₁^[i] x ≠ T₁^[j] y := by
  intro meet
  apply no
  obtain ⟨t, ht, arrived⟩ := yes
  by_cases h : i ≤ t
  · refine ⟨t-i+j, by omega, ?_⟩
    rw [Function.iterate_add_apply, ← meet, ← Function.iterate_add_apply,
      Nat.sub_add_cancel h, arrived]
  · have orbit : T₁^[j] y = T₁^[i-t] 1 := by
      rw [← meet, ← arrived, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    rcases (iterate_T₁_one_two (i-t)).1 with h1 | h2
    · exact ⟨j, by omega, orbit.trans h1⟩
    · refine ⟨j+1, by omega, ?_⟩
      rw [Function.iterate_succ_apply', orbit, h2]
      decide

/-- The shifts covered by chosen representatives, with no disjointness assumption. -/
theorem shift_cover (s t : Finset ℕ) (w : ℕ)
    (h : ∀ i ∈ s, ∃ j ∈ t, j ≤ i ∧ i < j+w) :
    s.card ≤ t.card * w := by
  have sub : s ⊆ t.biUnion (fun j => Ico j (j+w)) := by
    intro i hi
    obtain ⟨j,hj,l,u⟩ := h i hi
    exact mem_biUnion.mpr ⟨j,hj,mem_Ico.mpr ⟨l,u⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ j ∈ t, (Ico j (j+w)).card := card_biUnion_le
    _ = _ := by simp

end Collatz.PeriodEleven.Stopped
