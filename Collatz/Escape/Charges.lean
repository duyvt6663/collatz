import Collatz.Escape.Tail

/-!
# How often can a nonrepeating orbit stay low?

On an unbounded positive shortcut path the sum of the reciprocal states
converges. Hence the dates with height at most `M * n` have finite harmonic
weight for each fixed `M`. Their fraction in `[n, 2*n)` tends to zero.
-/

namespace Collatz.Escape
open Finset Cycles Filter
open scoped Topology

/-- An unbounded path has summable reciprocal states. -/
theorem orbit_summable {x : ℕ} (hx : 0 < x) (hu : ¬ BoundedPath x) :
    Summable (fun n : ℕ => 1 / (T₁^[n] x : ℝ)) := by
  apply summable_of_sum_range_le (c := tailCost 0) (fun _ => by positivity)
  intro n
  apply orbit_tail hu n 0
  intro i _
  simpa using (show 1 ≤ T₁^[i] x from iterate_T₁_pos hx i)

/-- Dates below any fixed linear threshold have finite harmonic weight. -/
theorem low_charges_mul {x : ℕ} (hx : 0 < x) (hu : ¬ BoundedPath x) (M : ℕ) :
    Summable (fun n : ℕ => if T₁^[n] x ≤ M * n then 1 / (n : ℝ) else 0) := by
  apply Summable.of_nonneg_of_le _ _ ((orbit_summable hx hu).mul_left (M : ℝ))
  · intro n
    split <;> positivity
  · intro n
    split
    · next h =>
        have hp := iterate_T₁_pos hx n
        have hn : 0 < n := Nat.pos_of_ne_zero (by intro e; subst n; simp [hx.ne'] at h)
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact_mod_cast h
    · positivity

theorem low_charges {x : ℕ} (hx : 0 < x) (hu : ¬ BoundedPath x) :
    Summable (fun n : ℕ => if T₁^[n] x ≤ n then 1 / (n : ℝ) else 0) := by
  simpa only [one_mul] using low_charges_mul hx hu 1

/-- The fraction below a fixed linear threshold in every late doubling interval
tends to zero. No lower growth rate is assumed. -/
theorem low_fraction {x : ℕ} (hx : 0 < x) (hu : ¬ BoundedPath x) (M : ℕ) :
    Tendsto (fun n : ℕ =>
      (((Ico n (2*n)).filter fun i => T₁^[i] x ≤ M * i).card : ℝ) / n)
      atTop (𝓝 0) := by
  let p := fun i : ℕ => T₁^[i] x ≤ M * i
  let f := fun i : ℕ => if p i then 1 / (i : ℝ) else 0
  have hf : Summable f := low_charges_mul hx hu M
  have hs := hf.hasSum.tendsto_sum_nat
  have hd : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show id n ≤ 2*n by simp only [id_eq]; omega) tendsto_id
  have ht : Tendsto (fun n : ℕ => 2 * ∑ i ∈ Ico n (2*n), f i) atTop (𝓝 0) := by
    have he (n : ℕ) : ∑ i ∈ Ico n (2*n), f i =
        ∑ i ∈ range (2*n), f i - ∑ i ∈ range n, f i := sum_Ico_eq_sub f (by omega)
    simp_rw [he]
    simpa only [Function.comp_def, sub_self, mul_zero] using
      ((hs.comp hd).sub hs).const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    calc
      _ = ∑ _i ∈ (Ico n (2*n)).filter p, 1 / (n : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ i ∈ (Ico n (2*n)).filter p, 2 * f i := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hb, hp⟩ := mem_filter.mp hi
        have hil := mem_Ico.mp hb
        have hip : 0 < i := lt_of_lt_of_le hn hil.1
        rw [show f i = 1 / (i : ℝ) by simp [f, hp], mul_one_div,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact_mod_cast hil.2.le
      _ ≤ ∑ i ∈ Ico n (2*n), 2 * f i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => by
          unfold f
          split <;> positivity)
      _ = _ := (mul_sum _ _ _).symm

/-- Every sufficiently late doubling interval contains a date above its own index. -/
theorem late_high {x : ℕ} (hx : 0 < x) (hu : ¬ BoundedPath x) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ i ∈ Ico n (2*n), n < i+1 ∧ T₁^[i] x > i := by
  apply Eventually.exists_forall_of_atTop
  filter_upwards [(low_fraction hx hu 1).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    eventually_gt_atTop (0 : ℕ)] with n h hn
  by_contra! hbad
  have he : ((Ico n (2*n)).filter fun i => T₁^[i] x ≤ 1 * i) = Ico n (2*n) := by
    apply filter_eq_self.mpr
    intro i hi
    rw [one_mul]
    exact hbad i hi (by have := mem_Ico.mp hi; omega)
  rw [he, Nat.card_Ico, show 2*n - n = n by omega, div_self (by positivity)] at h
  exact lt_irrefl _ h

end Collatz.Escape
