import Collatz.Escape.Variation

/-! # A finite upper certificate

For one index j, retain starts up to 2^(38j) at date 76j and add
one tail bound. This rational number bounds all later full rows.
The bound converges to the same limit. A successful comparison at
one index excludes unbounded orbits from a specified finite range.
Whether every finite range admits such a comparison remains open. -/

noncomputable section
namespace Collatz.Escape
open Filter Real Cycles Finset
open scoped Topology

/-- Rational upper estimate on every full row from date 76j onward. -/
def upper (j : ℕ) : ℝ := cut (76*j) (2^(38*j)) + tailCost j

theorem upper_controls (j n : ℕ) (h : 76*j ≤ n) : Q n ≤ upper j :=
  cut_controls h (Or.inr le_rfl) le_rfl

theorem upper_limit {L : ℝ} (h : Tendsto Q atTop (𝓝 L)) :
    Tendsto upper atTop (𝓝 L) := by
  have h76 : Tendsto (fun j : ℕ => 76*j) atTop atTop :=
    tendsto_atTop_mono (fun j => show id j ≤ 76*j by simp only [id_eq]; omega) tendsto_id
  have hq : Tendsto (fun j : ℕ => Q (76*j)) atTop (𝓝 L) := h.comp h76
  have ht := hq.add tailCost_zero
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hq ht
    (fun j => upper_controls j _ le_rfl) (fun _ => add_le_add_left (cut_le _ _) _)

private theorem small_constant : 1 / (2:ℝ)^266 ≤ exp (-184) := by
  rw [exp_neg, one_div]
  apply (inv_le_inv₀ (by positivity) (by positivity)).2
  rw [← log_le_log_iff (by positivity) (by positivity), log_exp, log_pow]
  norm_num
  linarith [log_two_gt]

/-- One finite comparison implies boundedness for every start through B.
The constants are conservative and the comparison can be very expensive. -/
theorem exclude_through {j B : ℕ} (cert : upper j < 1 / (2^266 * (B:ℝ))) :
    ∀ x : ℕ, 0 < x → x ≤ B → BoundedPath x := by
  intro x hx hb
  by_contra hu
  obtain ⟨n, hn, hy⟩ := ((eventually_ge_atTop (76*j)).and (eventually_in_box x)).exists
  have hbox : T₁^[n] x ∈ targets n := mem_Icc.mpr ⟨iterate_T₁_pos hx n, hy⟩
  apply (not_le_of_gt cert)
  calc
    _ ≤ 1 / ((2:ℝ)^266 * x) := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity))
    _ = 1 / (2:ℝ)^266 / x := by field_simp
    _ ≤ exp (-184) / (x:ℝ) := div_le_div_of_nonneg_right small_constant (by positivity)
    _ ≤ score x n := score_floor hx hu n
    _ ≤ Q n := score_le_row hx (Finset.Subset.refl _) hbox
    _ ≤ upper j := upper_controls j n hn

/-- The quantifier over B is essential. Discharging it remains open. -/
theorem certificates_iff :
    (∀ B : ℕ, 0 < B → ∃ j : ℕ, upper j < 1 / (2^266 * (B:ℝ))) ↔
    NoDivergentOrbits := by
  constructor
  · intro h
    apply bounded_iff.mpr
    intro x hx
    obtain ⟨j, hj⟩ := h x hx
    exact exclude_through hj x hx le_rfl
  · intro h B hb
    exact ((upper_limit (Q_zero_iff.mpr h)).eventually_lt_const (by positivity :
      0 < 1 / (2^266 * (B:ℝ)))).exists

end Collatz.Escape
end
