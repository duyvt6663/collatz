import Collatz.Escape.Offset

/-!
# Adding the bounds for disjoint escaping components

A component allows meetings at different times. Each forward path and all
of its even ancestors use mass only from that component. Hence paths
that never meet, even at different times, can be counted together.
-/

noncomputable section
namespace Collatz.Escape
open Finset
open scoped Classical

/-- Two starts in the same component may meet at different dates. -/
def sameComponent (x y : ℕ) : Prop := ∃ i j : ℕ, T₁^[i] x = T₁^[j] y

theorem common_component {x y z : ℕ} (hx : sameComponent x z) (hy : sameComponent y z) :
    sameComponent x y := by
  obtain ⟨i,j,hi⟩ := hx
  obtain ⟨a,b,ha⟩ := hy
  refine ⟨b+i, j+a, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hi, ha,
      ← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm b j]

/-- Restrict the equal-date class masses to the whole component of x. -/
def componentAtom (x z : ℕ) : ℝ := if sameComponent x z then atom z else 0

theorem componentAtom_nonneg (x z : ℕ) : 0 ≤ componentAtom x z := by
  unfold componentAtom
  split
  · exact atom_nonneg z
  · exact le_rfl

theorem componentAtom_summable (x : ℕ) : Summable (componentAtom x) :=
  Summable.of_nonneg_of_le (componentAtom_nonneg x)
    (fun z => by unfold componentAtom; split; exact le_rfl; exact atom_nonneg z) atom_summable

/-- Any forward trajectory spends only the mass of its component. -/
theorem forward_component_le {x y : ℕ} (h : sameComponent x y)
    (hy : 0 < y) (hu : ¬BoundedPath y) :
    4 - (4*(y:ℝ)+1) * limitScore y ≤ ∑' z, componentAtom x z := by
  obtain ⟨z, inj, hz⟩ := trajectory_classes hy hu
  rw [← (forward_mass hy hu).tsum_eq]
  refine (trajectory_summable hy hu).tsum_le_tsum_of_inj z inj
    (fun w _ => componentAtom_nonneg x w) ?_ (componentAtom_summable x)
  intro i
  obtain ⟨_,⟨k,hk⟩,hle⟩ := hz i
  have he : sameComponent (z i) y := ⟨k,k+i, by rw [Function.iterate_add_apply, hk]⟩
  rw [componentAtom, if_pos (common_component h he)]
  exact hle

private theorem even_ancestor (x k : ℕ) : T₁^[k] (2^k*x) = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply,
      show T₁ (2*(2^k*x)) = 2^k*x by simp [T₁], ih]

/-- The full offset bound holds within the single component of x. -/
theorem component_offset {x : ℕ} (hx : 0 < x) (hu : ¬BoundedPath x) :
    4 - 4 * (x:ℝ) * limitScore x ≤ ∑' z, componentAtom x z := by
  refine offset_mass_of_forward hx hu (fun k hp hq => ?_)
  exact forward_component_le ⟨0,k,(even_ancestor x k).symm⟩ hp hq

/-- Disjoint components use each equal-date class at most once. -/
theorem components_le (s : Finset ℕ)
    (hd : Set.Pairwise (↑s : Set ℕ) (fun x y => ¬sameComponent x y)) :
    ∑ x ∈ s, (∑' z, componentAtom x z) ≤ ∑' z, atom z := by
  have hs : ∀ x ∈ s, Summable (componentAtom x) := fun x _ => componentAtom_summable x
  rw [← Summable.tsum_finsetSum hs]
  refine (summable_sum hs).tsum_le_tsum ?_ atom_summable
  intro z
  by_cases h : ∃ x ∈ s, sameComponent x z
  · obtain ⟨x,hx,hxz⟩ := h
    rw [sum_eq_single_of_mem x hx, componentAtom, if_pos hxz]
    intro y hy hne
    exact if_neg (fun hyz => hd hy hx hne (common_component hyz hxz))
  · refine le_trans (le_of_eq (sum_eq_zero ?_)) (atom_nonneg z)
    intro x hx
    exact if_neg (fun he => h ⟨x,hx,he⟩)

/-- Sum the bounds using the actual limiting scores of the chosen starts. -/
theorem components_offset (s : Finset ℕ)
    (hu : ∀ x ∈ s, 0 < x ∧ ¬BoundedPath x)
    (hd : Set.Pairwise (↑s : Set ℕ) (fun x y => ¬sameComponent x y)) :
    ∑ x ∈ s, (4 - 4 * (x:ℝ) * limitScore x) ≤ ∑' z, atom z :=
  le_trans (sum_le_sum fun x hx => component_offset (hu x hx).1 (hu x hx).2)
    (components_le s hd)

/-- The lower bounds 4/(x+1) add over escaping paths that never meet. -/
theorem components_lower (s : Finset ℕ)
    (hu : ∀ x ∈ s, 0 < x ∧ ¬BoundedPath x)
    (hd : Set.Pairwise (↑s : Set ℕ) (fun x y => ¬sameComponent x y)) :
    ∑ x ∈ s, 4 / ((x:ℝ)+1) ≤ ∑' z, atom z :=
  le_trans (sum_le_sum fun x hx => component_height_le (hu x hx).1 (hu x hx).2)
    (components_offset s hu hd)

/-- Any selector of disjoint components, possibly infinite, has summable
component masses whose total is bounded by the full escape mass. -/
theorem selector_mass (s : Set ℕ) (hd : s.Pairwise (fun x y => ¬sameComponent x y)) :
    Summable (fun x : s => ∑' z, componentAtom x z) ∧
    (∑' x : s, ∑' z, componentAtom x z) ≤ ∑' z, atom z := by
  have bound (t : Finset s) : ∑ x ∈ t, (∑' z, componentAtom x z) ≤ ∑' z, atom z := by
    have sub : (↑(t.image Subtype.val) : Set ℕ) ⊆ s := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact y.property
    have h := components_le (t.image Subtype.val) (hd.mono sub)
    rwa [sum_image Subtype.val_injective.injOn] at h
  have h := summable_of_sum_le (fun x : s => tsum_nonneg (componentAtom_nonneg x)) bound
  exact ⟨h, h.tsum_le_of_sum_le bound⟩

/-- The corrected-score bound for a possibly infinite selector of escaping paths. -/
theorem selector_offset (s : Set ℕ) (hu : ∀ x ∈ s, 0 < x ∧ ¬BoundedPath x)
    (hd : s.Pairwise (fun x y => ¬sameComponent x y)) :
    Summable (fun x : s => 4 - 4 * (x:ℝ) * limitScore x) ∧
    (∑' x : s, (4 - 4 * (x:ℝ) * limitScore x)) ≤ ∑' z, atom z := by
  obtain ⟨hs,le⟩ := selector_mass s hd
  have h := fun x : s => component_offset (hu x x.property).1 (hu x x.property).2
  have hn (x : s) : 0 ≤ 4 - 4 * (x:ℝ) * limitScore x :=
    le_trans (by positivity) (component_height_le (hu x x.property).1 (hu x x.property).2)
  have hc := Summable.of_nonneg_of_le hn h hs
  exact ⟨hc, (hc.tsum_le_tsum h hs).trans le⟩

/-- The starting-value bound holds for arbitrary selectors, with convergence. -/
theorem selector_lower (s : Set ℕ) (hu : ∀ x ∈ s, 0 < x ∧ ¬BoundedPath x)
    (hd : s.Pairwise (fun x y => ¬sameComponent x y)) :
    Summable (fun x : s => 4 / ((x:ℝ)+1)) ∧
    (∑' x : s, (4 / ((x:ℝ)+1))) ≤ ∑' z, atom z := by
  obtain ⟨hs,le⟩ := selector_offset s hu hd
  have h := fun x : s => component_height_le (hu x x.property).1 (hu x x.property).2
  have hc := Summable.of_nonneg_of_le (fun x : s => by positivity) h hs
  exact ⟨hc, (hc.tsum_le_tsum h hs).trans le⟩

end Collatz.Escape
