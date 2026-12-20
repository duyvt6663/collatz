import Collatz.Statements

/-!
# Maximizing over the fibers of a finite map

A destination contributes the maximum of zero and all the available weights.
This allows a destination to be skipped if its fiber is empty or all of its
weights are negative. The sum is precisely the largest weight of a set of
starts with pairwise distinct destinations in the prescribed box.
-/

noncomputable section
namespace Collatz.Escape
open Finset

/-- Largest weight above `y`, allowing the contribution zero. -/
def fiberMax (A : Finset ℕ) (F : ℕ → ℕ) (w : ℕ → ℝ) (y : ℕ) : ℝ :=
  (insert 0 ((A.filter fun x => F x = y).image w)).max' ⟨0, mem_insert_self _ _⟩

theorem fiberMax_nonneg (A : Finset ℕ) (F : ℕ → ℕ) (w : ℕ → ℝ) (y : ℕ) :
    0 ≤ fiberMax A F w y :=
  le_max' _ _ (mem_insert_self _ _)

theorem le_fiberMax (A : Finset ℕ) (F : ℕ → ℕ) (w : ℕ → ℝ) (x : ℕ)
    (hx : x ∈ A) : w x ≤ fiberMax A F w (F x) := by
  unfold fiberMax
  apply le_max'
  exact mem_insert_of_mem (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩, rfl⟩)

private theorem fiberMax_cases (A : Finset ℕ) (F : ℕ → ℕ) (w : ℕ → ℝ) (y : ℕ) :
    fiberMax A F w y = 0 ∨ ∃ x ∈ A, F x = y ∧ fiberMax A F w y = w x := by
  have h : fiberMax A F w y ∈ insert 0 ((A.filter fun x => F x = y).image w) :=
    max'_mem _ _
  rcases mem_insert.mp h with e | h
  · exact Or.inl e
  · obtain ⟨x, hx, he⟩ := mem_image.mp h
    obtain ⟨ha, hf⟩ := mem_filter.mp hx
    exact Or.inr ⟨x, ha, hf, he.symm⟩

/-- If some weight in the fiber is nonnegative, an actual start attains the maximum. -/
theorem fiberMax_attained (A : Finset ℕ) (F : ℕ → ℕ) (w : ℕ → ℝ) (y : ℕ)
    (h : ∃ x ∈ A, F x = y ∧ 0 ≤ w x) :
    ∃ x ∈ A, F x = y ∧ fiberMax A F w y = w x := by
  rcases fiberMax_cases A F w y with e | h'
  · obtain ⟨x, hx, rfl, hw⟩ := h
    exact ⟨x, hx, rfl, le_antisymm (e.le.trans hw) (le_fiberMax A F w x hx)⟩
  · exact h'

/-- Any selection with distinct destinations is bounded by the sum of fiber maxima. -/
theorem sum_le_fibers (A B s : Finset ℕ) (F : ℕ → ℕ) (w : ℕ → ℝ)
    (hs : s ⊆ A) (hb : ∀ x ∈ s, F x ∈ B) (hi : Set.InjOn F ↑s) :
    ∑ x ∈ s, w x ≤ ∑ y ∈ B, fiberMax A F w y := by
  have sub : s.image F ⊆ B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hb x hx
  calc
    _ ≤ ∑ x ∈ s, fiberMax A F w (F x) :=
      sum_le_sum (fun x hx => le_fiberMax A F w x (hs hx))
    _ = ∑ y ∈ s.image F, fiberMax A F w y := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => fiberMax_nonneg A F w y)

/-- Choose a single maximizing start at every destination with positive maximum. -/
theorem fibers_attained (A B : Finset ℕ) (F : ℕ → ℕ) (w : ℕ → ℝ) :
    ∃ s : Finset ℕ, s ⊆ A ∧ (∀ x ∈ s, F x ∈ B) ∧ Set.InjOn F ↑s ∧
      ∑ y ∈ B, fiberMax A F w y = ∑ x ∈ s, w x := by
  induction B using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert y B hy ih =>
    obtain ⟨s, hs, hb, hi, hsum⟩ := ih
    rw [sum_insert hy, hsum]
    by_cases h : fiberMax A F w y = 0
    · exact ⟨s, hs, fun x hx => mem_insert_of_mem (hb x hx), hi, by rw [h, zero_add]⟩
    obtain ⟨x, hx, hf, he⟩ := (fiberMax_cases A F w y).resolve_left h
    have hxs : x ∉ s := fun hx' => hy (hf ▸ hb x hx')
    refine ⟨insert x s, insert_subset hx hs, ?_, ?_, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_insert.mpr (Or.inl hf)
      · exact mem_insert_of_mem (hb z hz')
    · rw [coe_insert, Set.injOn_insert (show x ∉ (↑s : Set ℕ) from hxs)]
      refine ⟨hi, ?_⟩
      rintro ⟨z, hz, ez⟩
      exact hy ((ez.trans hf) ▸ hb z hz)
    · rw [sum_insert hxs, he]

end Collatz.Escape
end
