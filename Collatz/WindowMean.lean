import Collatz.WindowSum

namespace Collatz.Cycles.Window
open Finset Real
noncomputable section

variable {G : Row}

lemma one_slot {B : ℕ} (A : Path G B) (hB : 0 < B) (i : ℕ) (hi : i < G.den) :
    G.d * Grid.weight * ((B : ℝ)/A.x i + loss G (A.r i) (A.h i)) ≤ Grid.dropAt G.d (A.r i) := by
  have hx : (0:ℝ) < A.x i := by
    exact_mod_cast (show 0 < A.x i by have := A.odd i hi; omega)
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have h : (B : ℝ) / A.x i ≤ exp (3*G.d) * exp (-(A.r i : ℝ)*G.d) / 2^A.h i := by
    rw [← exp_log hb, ← exp_log hx, ← exp_sub, ← exp_add,
      show (2:ℝ)^A.h i = exp (A.h i * log 2) by
        rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)], ← exp_sub, exp_le_exp]
    linarith only [(A.band i hi).1]
  have hd := dpos G
  have hw : 0 < Grid.weight := by norm_num [Grid.weight]
  have hsmall : Grid.weight ≤ exp (-(4*G.d)) := by
    unfold Grid.weight
    linarith only [(tiny G).2.2,add_one_le_exp (-(4*G.d))]
  have he : (B : ℝ) / A.x i + loss G (A.r i) (A.h i) ≤ exp (3*G.d) * exp (-(A.r i : ℝ)*G.d) := by
    have hl : 0 ≤ loss G (A.r i) (A.h i) := by
      unfold loss
      exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr
        (div_le_self (by norm_num) (one_le_pow₀ (by norm_num))))
    have hh := mul_le_mul_of_nonneg_right
      (one_le_exp_iff.mpr (by linarith : 0 ≤ 3*G.d)) hl
    unfold loss at *
    simp only [div_eq_mul_inv] at h hh ⊢
    linarith only [hh,h]
  refine le_trans ?_ (Grid.step_le_dropAt G.d (A.r i))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hd.le
  refine (mul_le_mul_of_nonneg_left he hw.le).trans ?_
  refine (mul_le_mul_of_nonneg_right hsmall (by positivity)).trans_eq ?_
  rw [← exp_add, ← exp_add]
  push_cast
  congr 1
  ring

lemma sum_slots {B : ℕ} (A : Path G B) (hB : 0 < B) :
    Grid.weight * ((∑ i ∈ range G.den, (B : ℝ)/A.x i) +
      ∑ i ∈ range G.den, loss G (A.r i) (A.h i)) * (69314718 / 10^8) ≤ (G.den : ℝ) / 2 := by
  have h := sum_le_sum (s := range G.den) (fun i hi => one_slot A hB i (mem_range.mp hi))
  rw [← mul_sum, sum_add_distrib, ← sum_image A.inj, A.perm, Grid.sum_dropAt (qd G)] at h
  have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) G.den)
  rw [← mul_assoc, ← mul_assoc, qd G] at h'
  let u := (∑ i ∈ range G.den, (B : ℝ)/A.x i) + ∑ i ∈ range G.den, loss G (A.r i) (A.h i)
  by_cases hu : 0 ≤ Grid.weight * u
  · have hc := mul_le_mul_of_nonneg_left
      (show (69314718:ℝ)/10^8 ≤ log 2 by linarith only [log_two_gt]) hu
    unfold u at hc
    linarith only [hc,h']
  change Grid.weight * u * _ ≤ _
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hu).le (by norm_num)) (by positivity)

/-- All quantities in the remaining comparison are natural numbers.
The threshold 'need' is measured in units of 1/(C.slots*S). -/
lemma mean {B n L need : ℕ} (C : Scheme) (cs : List (ℕ × ℕ)) (hB : 0 < B)
    (v : C.valid) (hcheck : need + 2*C.len*C.top + (C.grid.den+C.len)*C.tip ≤ C.check B 0 cs)
    (hv : C.inputs B) (hc : oddCount n L = C.grid.den)
    (hu : ∀ k, T₁^[k] n % 3 ≠ 0) (ha : 4 < B → ∀ k, ¬ ReachesOne (T₁^[k] n))
    (hs : corr n L < C.grid.d) (hg : ∀ k, B ≤ T₁^[k] n) :
    Grid.weight * (C.slots * C.S * total B n L + need) * (69314718 / 10^8) ≤
      (C.slots : ℝ) * C.S * C.grid.den / 2 := by
  obtain ⟨A,e⟩ := makePath C.grid hB hc hu ha hs hg
  have he := hcheck.trans (C.lower A hv v hB cs)
  have hn : (need : ℝ) ≤ C.slots * ∑ i ∈ range C.grid.den, (C.raw A i : ℝ) := by
    exact_mod_cast (show need ≤ C.slots * ∑ i ∈ range C.grid.den, C.raw A i by omega)
  have hraw (i : ℕ) (_ : i ∈ range C.grid.den) : (C.raw A i : ℝ) ≤ C.S * loss C.grid (A.r i) (A.h i) := by
    apply Nat.floor_le
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (exp_pos _).le
      (sub_nonneg.mpr (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))))
  have hh := hn.trans (mul_le_mul_of_nonneg_left (sum_le_sum hraw) (Nat.cast_nonneg C.slots))
  rw [← mul_sum] at hh
  have hw : (0:ℝ) ≤ Grid.weight := by norm_num [Grid.weight]
  have hi := mul_le_mul_of_nonneg_left (sum_slots A hB)
    (show (0:ℝ) ≤ C.slots * C.S from mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [e]
  linarith only [hi, mul_le_mul_of_nonneg_left hh hw]

end
end Collatz.Cycles.Window
