import Collatz.Escape.Rivals

/-!
# One permanent winner per escaping component

Take a maximum over starts in the component, then resolve any ties at a
common date using the permanent equal-date winner. Unequal arrival times
cannot tie, since equality of multipliers forces equality of durations.
-/

namespace Collatz.Escape
open Cycles Finset

private theorem component_maximum {x : ℕ} (hx : 0 < x) (hu : ¬BoundedPath x) :
    ∃ y, 0 < y ∧ sameComponent x y ∧ 0 < limitScore y ∧
      ∀ u, sameComponent x u → limitScore u ≤ limitScore y := by
  classical
  have hp := (limitScore_pos hx).mpr hu
  obtain ⟨B,hB⟩ := exists_nat_gt (1 / limitScore x)
  let s := (range (B+x+1)).filter (sameComponent x)
  have hxs : x ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),0,0,rfl⟩
  obtain ⟨y,hy,hmax⟩ := exists_max_image s limitScore ⟨x,hxs⟩
  have hxy := hmax x hxs
  have hyp := hp.trans_le hxy
  refine ⟨y, ?_, (mem_filter.mp hy).2, hyp, fun u hu' => ?_⟩
  · apply Nat.pos_of_ne_zero
    rintro rfl
    simpa using hyp.trans_le (limitScore_bound 0)
  · by_cases h : u < B+x+1
    · exact hmax u (mem_filter.mpr ⟨mem_range.mpr h,hu'⟩)
    have hpos : 0 < (u:ℝ) := by exact_mod_cast (show 0 < u by omega)
    have hlt : 1 / limitScore x < (u:ℝ) :=
      hB.trans_le (by exact_mod_cast (show B ≤ u by omega))
    refine (limitScore_bound u).trans (le_trans ?_ hxy)
    rw [div_le_iff₀ hpos, mul_comm]
    exact ((div_lt_iff₀ hp).mp hlt).le

/-- At a meeting of two paths, unequal durations turn a weak inequality
of limiting scores into a strict inequality of the scores at the meeting. -/
theorem strict_score_of_meet {x y n m : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hp : 0 < limitScore x) (h : limitScore y ≤ limitScore x)
    (he : T₁^[m] y = T₁^[n] x) (hne : m ≠ n) :
    score y m < score x n := by
  have ht : 0 < limitScore (T₁^[n] x) := by
    rw [score_shift_iterate hx n] at hp
    exact pos_of_mul_pos_right hp (by positivity)
  rw [score_shift_iterate hy m, score_shift_iterate hx n, he,
    mul_le_mul_iff_left₀ ht] at h
  have hlt := lt_of_le_of_ne h (by
    intro e
    rw [div_eq_div_iff (by positivity) (by positivity)] at e
    have ee : 3^oddCount y m * 2^n = 3^oddCount x n * 2^m := by exact_mod_cast e
    exact hne (le_antisymm (clock_le ee.symm) (clock_le ee)))
  have hz : (0:ℝ) < T₁^[n] x := by exact_mod_cast iterate_T₁_pos hx n
  rw [score_eq hy m, score_eq hx n, he, div_mul_eq_div_div, div_mul_eq_div_div]
  exact div_lt_div_of_pos_right hlt hz

/-- An unbounded component has a permanent winner against all tested dates,
whose limiting score is at least that of the given start. -/
theorem best_exists {x : ℕ} (hx : 0 < x) (hu : ¬BoundedPath x) :
    ∃ z, 0 < z ∧ sameComponent x z ∧ (∀ n, competes z n) ∧ limitScore x ≤ limitScore z := by
  obtain ⟨y,hy,hxy,hp,hmax⟩ := component_maximum hx hu
  obtain ⟨z,hz,k,hk⟩ := (class_unique hy ((limitScore_pos hy).mp hp)).exists
  obtain ⟨hzp,hc,_⟩ := atom_pos.mp hz
  have hyz : limitScore y ≤ atom z := (class_max hz).2 ⟨y,hy,⟨k,hk⟩,rfl⟩
  rw [atom, if_pos ⟨hzp,hc⟩] at hyz
  have hxz := common_component hxy (show sameComponent z y from ⟨k,k,hk⟩)
  refine ⟨z,hzp,hxz,fun n => ⟨hc n,?_⟩,(hmax x ⟨0,0,rfl⟩).trans hyz⟩
  intro u m hup _ hne he
  have hxu := common_component hxz (show sameComponent u z from ⟨m,n,he⟩)
  exact strict_score_of_meet hzp hup (hp.trans_le hyz) ((hmax u hxu).trans hyz) he hne

/-- Two permanent winners cannot meet, even at different dates. Extend
the meeting equally on both paths so that each date is in the other's test. -/
theorem best_unique {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (a : ∀ n, competes x n) (b : ∀ n, competes y n) (h : sameComponent x y) : x = y := by
  obtain ⟨i,j,he⟩ := h
  by_cases e : i = j
  · subst j
    exact unique_canon hx hy (a i).1 (b i).1 he
  have late : T₁^[i+j+i] x = T₁^[i+j+j] y := by
    rw [Function.iterate_add_apply T₁ (i+j) i, Function.iterate_add_apply T₁ (i+j) j, he]
  exact (lt_asymm ((a _).2 y _ hy (by omega) (by omega) late.symm)
    ((b _).2 x _ hx (by omega) (by omega) late)).elim

end Collatz.Escape
