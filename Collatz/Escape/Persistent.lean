import Collatz.Escape.Winners

/-! # Permanent winners of unbounded equal-date meeting classes -/

namespace Collatz.Escape
open Cycles Real Finset Filter

/-- A meeting at the same date persists at every later date. -/
theorem meet_later {x z k n : ℕ} (he : T₁^[k] z = T₁^[k] x) (hk : k ≤ n) :
    T₁^[n] z = T₁^[n] x := by
  rw [← Nat.sub_add_cancel hk, Function.iterate_add_apply, Function.iterate_add_apply, he]

theorem unbounded_of_meet {x z : ℕ} (hu : ¬ BoundedPath x)
    (h : ∃ k : ℕ, T₁^[k] z = T₁^[k] x) : ¬ BoundedPath z := by
  obtain ⟨k, he⟩ := h
  rintro ⟨B,hB⟩
  apply hu
  refine ⟨max B (2^k * x), fun n => ?_⟩
  rcases le_total k n with ge | le
  · rw [← meet_later he ge]
    exact (hB n).trans (le_max_left _ _)
  · exact (upper_endpoint x n).trans
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)).trans (le_max_right _ _))

/-- A permanent winner dominates every equal-time rival after the meeting. -/
theorem persistent_ge {x z : ℕ} (hx : 0 < x)
    (h : ∃ k : ℕ, T₁^[k] z = T₁^[k] x) (hw : ∀ n, canon z n) :
    ∀ᶠ m : ℕ in atTop, score x m ≤ score z m := by
  obtain ⟨k, he⟩ := h
  filter_upwards [eventually_ge_atTop k] with m hm
  rcases hw m x hx (meet_later he hm).symm with lt | ⟨eq, _⟩
  · exact lt.le
  · exact eq.le

/-- In the equal-time class of an escaping path, some start wins at all dates.
The score floor restricts potential winners to a finite set. Once every
candidate has had time to lose, a remaining winner must be permanent. -/
theorem persistent_exists {x : ℕ} (hx : 0 < x) (hu : ¬ BoundedPath x) :
    ∃ z : ℕ, 0 < z ∧ (∃ k : ℕ, T₁^[k] z = T₁^[k] x) ∧ (∀ n, canon z n) ∧ ¬ BoundedPath z := by
  let d := exp (-184) / (x:ℝ)
  have dp : 0 < d := by unfold d; positivity
  obtain ⟨B,hB⟩ := exists_nat_gt (1 / d)
  by_contra none
  have noMore : ∀ᶠ n : ℕ in atTop, ∀ z ∈ Ico 1 B,
      (∃ k : ℕ, T₁^[k] z = T₁^[k] x) → ¬ canon z n := by
    apply (eventually_all_finset _).2
    intro z hz
    by_cases h : ∃ k : ℕ, T₁^[k] z = T₁^[k] x
    · have lose : ¬ ∀ n, canon z n := fun win =>
        none ⟨z, (mem_Ico.mp hz).1, h, win, unbounded_of_meet hu h⟩
      obtain ⟨k, hk⟩ := not_forall.mp lose
      filter_upwards [eventually_ge_atTop k] with n hn
      exact fun _ hw => hk (canon_anti hn hw)
    exact Eventually.of_forall (fun _ he => (h he).elim)
  obtain ⟨n, hn, hy⟩ := (noMore.and (eventually_in_box x)).exists
  have he : T₁^[n] x ∈ targets n := mem_Icc.mpr ⟨iterate_T₁_pos hx n, hy⟩
  obtain ⟨z, hz, eq, hw, hv⟩ := canon_exists he
  have hfloor : d ≤ 1 / (z:ℝ) := calc
    _ ≤ score x n := score_floor hx hu n
    _ ≤ V n (T₁^[n] x) := le_V hx he
    _ = score z n := hv
    _ ≤ _ := score_bound z n
  have limit : (z:ℝ) ≤ 1 / d := by
    rw [le_div_iff₀ dp, mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hfloor
  have zlt : z < B := by exact_mod_cast limit.trans_lt hB
  exact hn z (mem_Ico.mpr ⟨hz, zlt⟩) ⟨n, eq⟩ hw

end Collatz.Escape
