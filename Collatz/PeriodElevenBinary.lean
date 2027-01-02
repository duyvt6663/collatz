import Collatz.PeriodEleven

/-!
# Local bounds for the binary-prefix parity test

The merger and distributional estimates are separate inputs in the note.
-/

namespace Collatz.PeriodEleven.Binary
open Finset

/-- A large bias forces a discrepancy on a short end interval. -/
theorem end_interval {d total localSum k r t : ℝ}
    (ht : 0 < t) (hd : 0 ≤ d) (hcost : 2*t*total ≤ r*d)
    (hshort : localSum ≤ total) (hk : r ≤ k*t) :
    total ≤ k*d - localSum := by
  have : 2*total ≤ k*d := by
    apply le_of_mul_le_mul_left _ ht
    linarith [mul_le_mul_of_nonneg_right hk hd]
  linarith

/-- One step of the truncated square estimate. -/
theorem layer_step {s q a x e d : ℝ}
    (hs : 0 ≤ s) (hq : 0 ≤ q) (hu : q ≤ 1) (ha : 0 ≤ a)
    (hx : 0 < x) (he : 0 < e) (hd : 0 ≤ d)
    (cut : d ≤ x*(1-a-e) - 1 ∨ d = 0) :
    e * ((min (s+q) d)^2 - (min s d)^2) ≤
      2*e*(if s+q < x*(q-a) then s+q else 0) + 2*x*(q*(1-q)) := by
  have hn : 0 ≤ 2*x*(q*(1-q)) := by
    have := sub_nonneg.mpr hu
    positivity
  by_cases h : d ≤ s
  · rw [min_eq_right (show d ≤ s+q by linarith), min_eq_right h]
    split <;> nlinarith
  rw [min_eq_left (le_of_not_ge h)]
  have hd' : d ≤ x*(1-a-e) - 1 := cut.resolve_right (by intro hh; linarith)
  have hm := min_le_left (s+q) d
  have sq : (min (s+q) d)^2 ≤ (s+q)^2 := by
    have : 0 ≤ min (s+q) d := le_min (by linarith) hd
    nlinarith
  have base : e * ((min (s+q) d)^2 - s^2) ≤ 2*e*((s+q)*q) := by
    have h0 : (min (s+q) d)^2 - s^2 ≤ 2*((s+q)*q) := by nlinarith [sq_nonneg q]
    linarith [mul_le_mul_of_nonneg_left h0 he.le]
  split
  · nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*e*(s+q) by positivity)]
  · rename_i miss
    have h1 : q ≤ 1-e := by
      apply le_of_mul_le_mul_left _ hx
      linarith
    have h2 : s+q ≤ x := by
      nlinarith [mul_nonneg hx.le ha, mul_nonneg hx.le he.le]
    have hh := mul_le_mul h2 (show e ≤ 1-q by linarith) he.le hx.le
    nlinarith [mul_le_mul_of_nonneg_right hh hq]

/-- Summing the tests through any chosen last date. -/
theorem layers (p : ℕ → ℝ) (n : ℕ) {a x e d : ℝ}
    (hp : ∀ j < n, 0 ≤ p j ∧ p j ≤ 1)
    (ha : 0 ≤ a) (hx : 0 < x) (he : 0 < e) (hd : 0 ≤ d)
    (cut : d ≤ x*(1-a-e) - 1 ∨ d = 0) :
    let S := fun i => ∑ j ∈ range i, p j
    e * (min (S n) d)^2 ≤
    2*e*(∑ j ∈ range n, if S (j+1) < x*(p j-a) then S (j+1) else 0) +
      2*x*(∑ j ∈ range n, p j*(1-p j)) := by
  intro S
  let f := fun i => (min (S i) d)^2
  have hzero : f 0 = 0 := by simp [f, S, min_eq_left hd]
  have hsum : ∑ j ∈ range n, (f (j+1) - f j) = (min (S n) d)^2 := by
    rw [sum_range_sub, hzero, sub_zero]
  rw [← hsum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  have hs : 0 ≤ S j := sum_nonneg fun k hk => (hp k (lt_trans (mem_range.mp hk) hj')).1
  change e * ((min (S (j+1)) d)^2 - (min (S j) d)^2) ≤ _
  rw [show S (j+1) = S j + p j from sum_range_succ p j]
  exact layer_step hs (hp j hj').1 (hp j hj').2 ha hx he hd cut

theorem layer_budget {q e x d : ℝ}
    (hq : 0 ≤ q) (hu : q ≤ 1) (he : 0 ≤ e) (hx : 0 < x)
    (hd : d = max (x*(1-q-e)-1) 0) :
    1-q ≤ (d/x)^2 + q*(1-q) + 2*(e+1/x) := by
  have h : 1-q-e-1/x ≤ d/x := by
    rw [le_div_iff₀ hx, sub_mul, div_mul_cancel₀ _ hx.ne', hd]
    linarith [le_max_left (x*(1-q-e)-1) (0 : ℝ)]
  nlinarith [sq_nonneg (d/x-(1-q)),
    mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hu),
    mul_nonneg hq (show 0 ≤ e + 1/x by positivity)]

/-- The entire finite comparison (10). The last sample is p (n-1). -/
theorem comparison (p : ℕ → ℝ) (n k : ℕ) {a x e : ℝ}
    (hp : ∀ j < n, 0 ≤ p j ∧ p j ≤ 1) (hk : 0 < k) (hkn : k ≤ n)
    (ha : 0 ≤ a) (hu : a ≤ 1) (hx : 0 < x) (he : 0 < e) :
    let S := fun i => ∑ j ∈ range i, p j
    let W := ∑ j ∈ range n, if S (j+1) < x*(p j-a) then S (j+1) else 0
    let F := ∑ j ∈ range n, p j*(1-p j)
    let L := ∑ j ∈ Ico (n-k) n, |p (n-1)-p j|
    p (n-1) - a ≤ 2*W/x^2 + a*(1-a) + 2*(e+1/x) + 2*F/(e*x) + (x+L)/k := by
  intro S W F L
  have hS : ∀ i ≤ n, 0 ≤ S i := by
    intro i hi
    exact sum_nonneg fun j hj => (hp j (lt_of_lt_of_le (mem_range.mp hj) hi)).1
  have hW : 0 ≤ W := by
    apply sum_nonneg
    intro j hj
    split
    · exact hS (j+1) (mem_range.mp hj)
    · exact le_rfl
  have hF : 0 ≤ F := by
    apply sum_nonneg
    intro j hj
    obtain ⟨h1,h2⟩ := hp j (mem_range.mp hj)
    exact mul_nonneg h1 (sub_nonneg.mpr h2)
  have hL : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
  have hb := sub_nonneg.mpr hu
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  by_cases enough : S n < x
  · have compare : (k:ℝ) * p (n-1) ≤ S n + L := by
      calc
        _ = ∑ _j ∈ Ico (n-k) n, p (n-1) := by
          rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show n - (n-k) = k by omega]
        _ ≤ ∑ j ∈ Ico (n-k) n, (p j + |p (n-1)-p j|) := by
          apply sum_le_sum
          intro j _
          linarith [le_abs_self (p (n-1)-p j)]
        _ ≤ S n + L := by
          rw [sum_add_distrib]
          apply add_le_add_left
          apply sum_le_sum_of_subset_of_nonneg
          · intro j hj
            exact mem_range.mpr (mem_Ico.mp hj).2
          · intro j hj _
            exact (hp j (mem_range.mp hj)).1
    have last : p (n-1) ≤ (x+L)/k := by
      rw [le_div_iff₀ hkr]
      linarith
    have nn : 0 ≤ 2*W/x^2 + a*(1-a) + 2*(e+1/x) + 2*F/(e*x) := by positivity
    linarith
  · let d := max (x*(1-a-e)-1) 0
    have hd : 0 ≤ d := le_max_right _ _
    have hd' : d ≤ x*(1-a-e)-1 ∨ d = 0 := by
      unfold d
      rcases le_total 0 (x*(1-a-e)-1) with h|h
      · exact Or.inl (le_of_eq (max_eq_left h))
      · exact Or.inr (max_eq_right h)
    have hdn : d ≤ S n := by
      refine max_le ?_ (hS n le_rfl)
      nlinarith [mul_nonneg hx.le ha, mul_nonneg hx.le he.le]
    have ht : e * (min (S n) d)^2 ≤ 2*e*W + 2*x*F :=
      layers p n hp ha hx he hd hd'
    rw [min_eq_right hdn] at ht
    have heq : (d/x)^2 ≤ 2*W/x^2 + 2*F/(e*x) := by
      field_simp
      nlinarith
    have hh := layer_budget ha hu he.le hx (show d = _ from rfl)
    have he' : 0 ≤ (x+L)/k := by positivity
    linarith [(hp (n-1) (by omega)).2]

theorem quarter_margin : (1.98 : ℝ) / 10^6 < 4*0.000000663*0.75 := by
  norm_num

end Collatz.PeriodEleven.Binary
