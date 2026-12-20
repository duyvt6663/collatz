import Collatz.Escape.Components

/-!
# A finite test using ordinary integer comparisons

Keep x when its path up to the chosen date has no repetition and does
not meet the tested path of any smaller positive start. No multipliers,
corrected heights, or inverse paths need to be computed.
-/

noncomputable section
namespace Collatz.Escape
open Filter Finset Cycles
open scoped Classical Topology

/-- A start with no repeat and no meeting with a smaller start by date n. -/
def clear (x n : ℕ) : Prop :=
  ∀ y : ℕ, 0 < y → y ≤ x → ∀ i j : ℕ, i ≤ n → j ≤ n →
    T₁^[i] x = T₁^[j] y → x = y ∧ i = j

theorem clear_anti {x n m : ℕ} (h : n ≤ m) (a : clear x m) : clear x n :=
  fun y hy hxy i j hi hj => a y hy hxy i j (hi.trans h) (hj.trans h)

/-- An unbounded path visits no state twice, and the converse holds. -/
theorem no_repeat_iff {x : ℕ} :
    Function.Injective (fun i : ℕ => T₁^[i] x) ↔ ¬BoundedPath x := by
  refine ⟨?_, path_inj⟩
  rintro h ⟨B,hB⟩
  have e := card_le_card_of_injOn (s := range (B+2)) (t := range (B+1))
    (fun i => T₁^[i] x) (fun i _ => mem_range.mpr (Nat.lt_succ_of_le (hB i))) h.injOn
  simp only [card_range] at e
  omega

/-- The least ordinary start in an escaping component. -/
def rootStart (x : ℕ) : Prop :=
  0 < x ∧ ¬BoundedPath x ∧ ∀ y, 0 < y → sameComponent x y → x ≤ y

theorem root_iff {x : ℕ} (hx : 0 < x) : rootStart x ↔ ∀ n, clear x n := by
  constructor
  · rintro ⟨_,hu,he⟩ n y hy hxy i j _ _ eq
    have e := le_antisymm (he y hy ⟨i,j,eq⟩) hxy
    subst y
    exact ⟨rfl,path_inj hu eq⟩
  · intro h
    refine ⟨hx, no_repeat_iff.mp ?_, ?_⟩
    · exact fun i j eq => (h (max i j) x hx le_rfl i j (le_max_left _ _) (le_max_right _ _) eq).2
    · rintro y hy ⟨i,j,eq⟩
      rcases le_total x y with le | le
      · exact le
      exact (h (max i j) y hy le i j (le_max_left _ _) (le_max_right _ _) eq).1.le

theorem unbounded_in_component {x y : ℕ} (hu : ¬BoundedPath x)
    (h : sameComponent x y) : ¬BoundedPath y := by
  obtain ⟨i,j,eq⟩ := h
  rintro ⟨B,hB⟩
  apply hu
  refine ⟨max B (2^i*x), fun k => ?_⟩
  rcases le_total i k with le | le
  · apply le_max_of_le_left
    have ht := hB (k-i+j)
    rwa [Function.iterate_add_apply, ← eq, ← Function.iterate_add_apply, Nat.sub_add_cancel le] at ht
  · exact le_max_of_le_right ((upper_endpoint x k).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)))

theorem root_exists {x : ℕ} (hx : 0 < x) (hu : ¬BoundedPath x) :
    ∃ y, y ≤ x ∧ sameComponent x y ∧ rootStart y := by
  have some : ∃ y, 0 < y ∧ sameComponent x y := ⟨x,hx,0,0,rfl⟩
  let y := Nat.find some
  have hy : 0 < y ∧ sameComponent x y := Nat.find_spec some
  refine ⟨y,Nat.find_min' some ⟨hx,0,0,rfl⟩,hy.2,hy.1,
    unbounded_in_component hu hy.2,?_⟩
  rintro z hz ⟨i,j,e⟩
  exact Nat.find_min' some ⟨hz,common_component hy.2 ⟨j,i,e.symm⟩⟩

theorem root_unique {x y : ℕ} (hx : rootStart x) (hy : rootStart y)
    (h : sameComponent x y) : x = y := by
  obtain ⟨i,j,e⟩ := h
  exact le_antisymm (hx.2.2 y hy.1 ⟨i,j,e⟩) (hy.2.2 x hx.1 ⟨j,i,e.symm⟩)

/-- A surviving positive start must ascend strictly for the entire tested prefix. -/
theorem clear_ascent {x n : ℕ} (hx : 0 < x) (h : clear x n) {i : ℕ}
    (hi : 0 < i) (hin : i ≤ n) : x < T₁^[i] x := by
  by_contra! le
  have e := h _ (iterate_T₁_pos hx i) le i 0 hin (Nat.zero_le _) rfl
  exact hi.ne e.2.symm

/-- The finite list left after testing all starts through B through date n. -/
def remaining (B n : ℕ) : Finset ℕ := (Icc 1 B).filter (fun x => clear x n)

theorem remaining_anti (B : ℕ) : Antitone (remaining B) := by
  intro n m h x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,clear_anti h (mem_filter.mp hx).2⟩

/-- Stabilization is exact, without changing the cutoff B. -/
theorem remaining_stable (B : ℕ) :
    ∀ᶠ n in atTop, remaining B n = (Icc 1 B).filter rootStart := by
  have h : ∀ᶠ n in atTop, ∀ x ∈ Icc 1 B, clear x n ↔ rootStart x := by
    apply (eventually_all_finset _).2
    intro x hx
    rw [root_iff (mem_Icc.mp hx).1]
    by_cases a : ∀ n, clear x n
    · exact Eventually.of_forall fun n => ⟨fun _ => a,fun _ => a n⟩
    · obtain ⟨m,hm⟩ := not_forall.mp a
      filter_upwards [eventually_ge_atTop m] with n hn
      exact ⟨fun e => (hm (clear_anti hn e)).elim,fun e => e n⟩
  filter_upwards [h] with n hn
  exact filter_congr hn

/-- A single empty list proves boundedness through B. -/
theorem empty_excludes {B n : ℕ} (h : remaining B n = ∅) :
    ∀ x : ℕ, 0 < x → x ≤ B → BoundedPath x := by
  intro x hx hb
  by_contra hu
  obtain ⟨y,hy,_,hr⟩ := root_exists hx hu
  have hm : y ∈ remaining B n :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.1,hy.trans hb⟩,(root_iff hr.1).mp hr n⟩
  simp [h] at hm

/-- Exact certificate at each ordinary cutoff. There is no claim of an
effective upper bound on n, or that the left hand side holds for every B. -/
theorem trace_iff (B : ℕ) :
    (∃ n, remaining B n = ∅) ↔ ∀ x : ℕ, 0 < x → x ≤ B → BoundedPath x := by
  constructor
  · rintro ⟨n,hn⟩
    exact empty_excludes hn
  · intro h
    obtain ⟨n,hn⟩ := (remaining_stable B).exists
    refine ⟨n,hn.trans (eq_empty_of_forall_notMem ?_)⟩
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    exact h₂.2.1 (h x h₂.1 (mem_Icc.mp h₁).2)

theorem trace_all_iff :
    (∀ B, ∃ n, remaining B n = ∅) ↔ NoDivergentOrbits := by
  rw [bounded_iff]
  exact ⟨fun h x hx => (trace_iff x).mp (h x) x hx le_rfl,
    fun h B => (trace_iff B).mpr fun x hx _ => h x hx⟩

end Collatz.Escape
