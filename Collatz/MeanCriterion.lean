import Collatz.Records
import Collatz.Dense

/-!
# One signed mean at date `5 b` decides the conjecture, given the predecessor-density theorem (N2477 §2)

Map finding N2477 ("At 5b one unfiltered mean of the odd count would suffice") considers all starts
`1 ≤ x < 2 ^ b`, the signed count `S_t(x) = 2 K_t(x) - t` (`K_t` the number of odd inputs among the first `t`
shortcut steps) and its mean `D_b(t)` over the box. Its §2 says: on the fixed-target predecessor-density
theorem attributed to Mazur, the single estimate `D_b(5 b) ≤ o(b)` along an unbounded sequence of widths
implies the Collatz conjecture.

This file proves that implication, with the density theorem as an explicit hypothesis
(`Collatz.Dense.PredecessorsPositiveLowerDensity`, not proved here):

`conjecture_of_signedMean : PredecessorsPositiveLowerDensity →
  (∀ ε > 0, ∀ B, ∃ b ≥ B, signedMean b (5 * b) ≤ ε * b) → Conjecture`.

The route follows N2477 §2 with two simplifications. The reference date is the final record `τ` of
`Collatz.Records.typical_height_walk` itself rather than `⌊b / d⌋`, and the floor of the stopped stretch is 2,
which needs no finite computation.

* `two_pow_mul_iterate_le`: `2 ^ L * T₁^[L] z ≤ 4 ^ k * z`. So a window of `L` steps from `z < 2 ^ m` has signed
  count above `-m` (`window_lower`).
* `two_pow_mul_three_pow_mul_iterate_le`: if the orbit avoids 1 then `2 ^ L * 3 ^ k * T₁^[L] z ≤ 10 ^ k * z`.
  With `10 ^ 4 ≤ 2 ^ 7 * 3 ^ 4` the signed count of the window is above `(L - 8 m) / 7` (`window_lower_never`).
* `signed_lower_of_record`: the bound for one start from its height at one date `τ ≤ 5 b`.
* `sum_lower`: the sum over the box, split into failing starts, never-converging starts and the rest.
* `signedSum_lower`: for `M ≥ 10 ^ 5` and `b ≥ M ^ 16`, if a proportion `c ≥ 10 ^ 5 / M` of the box never
  reaches 1 then the signed sum at `5 b` is at least `c b 2 ^ b / 1000`.
-/

namespace Collatz
namespace MeanCriterion

open Finset Collatz.Cycles Collatz.Affine Collatz.Records

/-! ## Windows -/

/-- Each odd step at most doubles and each even step halves: `2 ^ L * T₁^[L] z ≤ 4 ^ k * z`. -/
theorem two_pow_mul_iterate_le {z : ℕ} (hz : 0 < z) (L : ℕ) :
    2 ^ L * T₁^[L] z ≤ 4 ^ oddCount z L * z := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hstep : T₁^[L + 1] z = T₁ (T₁^[L] z) := Function.iterate_succ_apply' T₁ L z
    have hy : 0 < T₁^[L] z := iterate_T₁_pos hz L
    rw [hstep, oddCount_succ]
    generalize T₁^[L] z = y at ih hy ⊢
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · have h2 : 2 * (y / 2) = y := by omega
      rw [T₁_even h, h, Nat.add_zero, pow_succ]
      calc 2 ^ L * 2 * (y / 2) = 2 ^ L * (2 * (y / 2)) := by ring
        _ = 2 ^ L * y := by rw [h2]
        _ ≤ 4 ^ oddCount z L * z := ih
    · have h2 : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
      rw [T₁_odd h, h, pow_succ, pow_succ]
      calc 2 ^ L * 2 * ((3 * y + 1) / 2) = 2 ^ L * (2 * ((3 * y + 1) / 2)) := by ring
        _ = 2 ^ L * (3 * y + 1) := by rw [h2]
        _ ≤ 2 ^ L * (4 * y) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * (2 ^ L * y) := by ring
        _ ≤ 4 * (4 ^ oddCount z L * z) := Nat.mul_le_mul_left _ ih
        _ = 4 ^ oddCount z L * 4 * z := by ring

/-- **Every window.** From `z < 2 ^ m`, `L` steps contain more than `(L - m) / 2` odd inputs:
the signed count of the window is above `-m`. -/
theorem window_lower {z m : ℕ} (hz : 0 < z) (hzm : z < 2 ^ m) (L : ℕ) :
    L < 2 * oddCount z L + m := by
  have h := two_pow_mul_iterate_le hz L
  have hpos : 0 < T₁^[L] z := iterate_T₁_pos hz L
  have h1 : 2 ^ L ≤ 4 ^ oddCount z L * z := le_trans (Nat.le_mul_of_pos_right _ hpos) h
  have h2 : 2 ^ L < 2 ^ (2 * oddCount z L + m) := by
    calc 2 ^ L ≤ 4 ^ oddCount z L * z := h1
      _ < 4 ^ oddCount z L * 2 ^ m := mul_lt_mul_of_pos_left hzm (by positivity)
      _ = 2 ^ (2 * oddCount z L + m) := by
          rw [pow_add, pow_mul]
          norm_num
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2

/-- While the orbit avoids 1, an odd input is at least 3 and its step multiplies by at most `5 / 3`:
`2 ^ L * 3 ^ k * T₁^[L] z ≤ 10 ^ k * z`. -/
theorem two_pow_mul_three_pow_mul_iterate_le {z : ℕ} (hz : 0 < z) (L : ℕ)
    (hne : ∀ i < L, T₁^[i] z ≠ 1) :
    2 ^ L * 3 ^ oddCount z L * T₁^[L] z ≤ 10 ^ oddCount z L * z := by
  induction L with
  | zero => simp
  | succ L ih =>
    have ih' := ih (fun i hi => hne i (Nat.lt_succ_of_lt hi))
    have hstep : T₁^[L + 1] z = T₁ (T₁^[L] z) := Function.iterate_succ_apply' T₁ L z
    have hy : 0 < T₁^[L] z := iterate_T₁_pos hz L
    have hy1 : T₁^[L] z ≠ 1 := hne L (Nat.lt_succ_self L)
    rw [hstep, oddCount_succ]
    generalize T₁^[L] z = y at ih' hy hy1 ⊢
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · have h2 : 2 * (y / 2) = y := by omega
      rw [T₁_even h, h, Nat.add_zero, pow_succ]
      calc 2 ^ L * 2 * 3 ^ oddCount z L * (y / 2)
          = 2 ^ L * 3 ^ oddCount z L * (2 * (y / 2)) := by ring
        _ = 2 ^ L * 3 ^ oddCount z L * y := by rw [h2]
        _ ≤ 10 ^ oddCount z L * z := ih'
    · have h2 : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
      have hy3 : 3 ≤ y := by omega
      rw [T₁_odd h, h, pow_succ, pow_succ, pow_succ]
      calc 2 ^ L * 2 * (3 ^ oddCount z L * 3) * ((3 * y + 1) / 2)
          = 2 ^ L * 3 ^ oddCount z L * (3 * (2 * ((3 * y + 1) / 2))) := by ring
        _ = 2 ^ L * 3 ^ oddCount z L * (3 * (3 * y + 1)) := by rw [h2]
        _ ≤ 2 ^ L * 3 ^ oddCount z L * (10 * y) := Nat.mul_le_mul_left _ (by omega)
        _ = 10 * (2 ^ L * 3 ^ oddCount z L * y) := by ring
        _ ≤ 10 * (10 ^ oddCount z L * z) := Nat.mul_le_mul_left _ ih'
        _ = 10 ^ oddCount z L * 10 * z := by ring

/-- **A window that avoids 1.** From `z < 2 ^ m`, `L` steps that avoid 1 contain more than `(4 L - 4 m) / 7`
odd inputs: the signed count of the window is above `(L - 8 m) / 7`. -/
theorem window_lower_never {z m : ℕ} (hz : 0 < z) (hzm : z < 2 ^ m) (L : ℕ)
    (hne : ∀ i < L, T₁^[i] z ≠ 1) : 4 * L < 7 * oddCount z L + 4 * m := by
  have h := two_pow_mul_three_pow_mul_iterate_le hz L hne
  have hpos : 0 < T₁^[L] z := iterate_T₁_pos hz L
  have h1 : 2 ^ L * 3 ^ oddCount z L ≤ 10 ^ oddCount z L * z :=
    le_trans (Nat.le_mul_of_pos_right _ hpos) h
  have h10 : (10 : ℕ) ^ 4 ≤ 2 ^ 7 * 3 ^ 4 := by norm_num
  have h2 : (2 ^ L * 3 ^ oddCount z L) ^ 4 ≤ (10 ^ oddCount z L * z) ^ 4 :=
    Nat.pow_le_pow_left h1 4
  have h3 : (10 ^ oddCount z L * z) ^ 4 ≤ (2 ^ 7 * 3 ^ 4) ^ oddCount z L * z ^ 4 := by
    calc (10 ^ oddCount z L * z) ^ 4 = (10 ^ oddCount z L) ^ 4 * z ^ 4 := mul_pow _ _ _
      _ = (10 ^ 4) ^ oddCount z L * z ^ 4 := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm (oddCount z L) 4]
      _ ≤ (2 ^ 7 * 3 ^ 4) ^ oddCount z L * z ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h10 _)
  have h4 : 3 ^ (4 * oddCount z L) * 2 ^ (4 * L) ≤ 3 ^ (4 * oddCount z L) * (2 ^ (7 * oddCount z L) * z ^ 4) := by
    calc 3 ^ (4 * oddCount z L) * 2 ^ (4 * L) = (2 ^ L * 3 ^ oddCount z L) ^ 4 := by ring
      _ ≤ (2 ^ 7 * 3 ^ 4) ^ oddCount z L * z ^ 4 := h2.trans h3
      _ = 3 ^ (4 * oddCount z L) * (2 ^ (7 * oddCount z L) * z ^ 4) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
          ring
  have h5 : 2 ^ (4 * L) ≤ 2 ^ (7 * oddCount z L) * z ^ 4 := Nat.le_of_mul_le_mul_left h4 (by positivity)
  have hz4 : z ^ 4 < 2 ^ (4 * m) := by
    calc z ^ 4 < (2 ^ m) ^ 4 := Nat.pow_lt_pow_left hzm (by norm_num)
      _ = 2 ^ (4 * m) := by ring
  have h6 : 2 ^ (4 * L) < 2 ^ (7 * oddCount z L + 4 * m) := by
    calc 2 ^ (4 * L) ≤ 2 ^ (7 * oddCount z L) * z ^ 4 := h5
      _ < 2 ^ (7 * oddCount z L) * 2 ^ (4 * m) := mul_lt_mul_of_pos_left hz4 (by positivity)
      _ = 2 ^ (7 * oddCount z L + 4 * m) := by rw [pow_add]
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h6

/-! ## The signed count of one start -/

/-- The signed count `S_t(x) = 2 K_t(x) - t`. -/
noncomputable def signed (x t : ℕ) : ℝ := 2 * (oddCount x t : ℝ) - t

lemma signed_add (x t L : ℕ) : signed x (t + L) = signed x t + signed (T₁^[t] x) L := by
  unfold signed
  rw [oddCount_add]
  push_cast
  ring

/-- `S_t log₂ 3 = 2 (d t - h_t)`: the signed count is the distance of the height from the drift line. -/
lemma signed_mul_α (x t : ℕ) : signed x t * α = 2 * (drift * t - height x t) := by
  unfold signed drift height
  ring

lemma neg_le_signed (x t : ℕ) : -(t : ℝ) ≤ signed x t := by
  unfold signed
  have h : (0 : ℝ) ≤ oddCount x t := Nat.cast_nonneg _
  linarith

/-- `log₂ 3 < 149 / 94`, from `3 ^ 94 < 2 ^ 149`. So the drift exceeds `0.2074`. -/
lemma α_lt' : α < (149 : ℝ) / 94 := by
  unfold α
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  apply lt_of_pow_lt_pow_left₀ 94 (by positivity)
  rw [← Real.rpow_natCast (2 ^ ((149 : ℝ) / 94)) 94, ← Real.rpow_mul (by norm_num)]
  have e : (149 : ℝ) / 94 * ((94 : ℕ) : ℝ) = ((149 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_natCast]
  norm_num

/-- A height within `D` of the drift line gives a signed count above `-1.27 D`. -/
lemma signed_ge_of_dev {x τ : ℕ} {D : ℝ} (h : |height x τ - drift * τ| ≤ D) :
    -(127 / 100) * D ≤ signed x τ := by
  have hα := α_gt
  have h1 := signed_mul_α x τ
  have h2 := (abs_le.mp h).2
  have hD : 0 ≤ D := le_trans (abs_nonneg _) h
  by_contra hcon
  rw [not_le] at hcon
  have hs : signed x τ < 0 := by linarith
  have h3 : signed x τ * (α - 158 / 100) < 0 := mul_neg_of_neg_of_pos hs (by linarith)
  linarith

/-- A height within `D` of the drift line and at most `b` is reached by date `(b + D) / 0.2074`. -/
lemma date_le_of_dev {x τ b : ℕ} {D : ℝ} (h : |height x τ - drift * τ| ≤ D) (hb : height x τ ≤ b) :
    (2074 / 10000 : ℝ) * τ ≤ b + D := by
  have hα := α_lt'
  have hd : (2074 : ℝ) / 10000 < drift := by
    unfold drift
    linarith
  have h1 := (abs_le.mp h).1
  have h2 : (2074 / 10000 : ℝ) * τ ≤ drift * τ := mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg τ)
  linarith

/-- **One start.** If at some date `τ ≤ 5 b` the height is within `D` of the drift line and the value is below
`2 ^ m`, then `S_{5b} ≥ -1.27 D - m`; if moreover the orbit never visits 1, then
`S_{5b} ≥ -1.27 D + (5 b - τ - 8 m) / 7`. -/
theorem signed_lower_of_record {x b τ m : ℕ} {D : ℝ} (hx : 0 < x)
    (hτ : τ ≤ 5 * b) (hdev : |height x τ - drift * τ| ≤ D) (hz : T₁^[τ] x < 2 ^ m) :
    -(127 / 100) * D - m ≤ signed x (5 * b) ∧
    ((∀ i, T₁^[i] x ≠ 1) →
      -(127 / 100) * D + (((5 * b - τ : ℕ) : ℝ) - 8 * m) / 7 ≤ signed x (5 * b)) := by
  obtain ⟨L, hL⟩ := Nat.exists_eq_add_of_le hτ
  have hzpos : 0 < T₁^[τ] x := iterate_T₁_pos hx τ
  have hS := signed_ge_of_dev hdev
  have hadd := signed_add x τ L
  rw [← hL] at hadd
  have hLsub : 5 * b - τ = L := by omega
  constructor
  · have hw := window_lower hzpos hz L
    have hw' : (L : ℝ) < 2 * (oddCount (T₁^[τ] x) L : ℝ) + m := by exact_mod_cast hw
    have h1 : -(m : ℝ) ≤ signed (T₁^[τ] x) L := by
      unfold signed
      linarith
    linarith
  · intro hne
    have hne' : ∀ i < L, T₁^[i] (T₁^[τ] x) ≠ 1 := by
      intro i _
      rw [← Function.iterate_add_apply]
      exact hne (i + τ)
    have hw := window_lower_never hzpos hz L hne'
    have hw' : 4 * (L : ℝ) < 7 * (oddCount (T₁^[τ] x) L : ℝ) + 4 * m := by exact_mod_cast hw
    have h1 : ((L : ℝ) - 8 * m) / 7 ≤ signed (T₁^[τ] x) L := by
      unfold signed
      linarith
    rw [hLsub]
    linarith

/-! ## The sum over the box -/

/-- Splitting a sum by a set of failing points and a set of gaining points. -/
lemma sum_lower {G Bad Nev : Finset ℕ} {f : ℕ → ℝ} {A g T : ℝ} (hA : 0 ≤ A) (hg : 0 ≤ g)
    (hall : ∀ x ∈ G, -T ≤ f x)
    (hgood : ∀ x ∈ G, x ∉ Bad → -A ≤ f x)
    (hnev : ∀ x ∈ G, x ∉ Bad → x ∈ Nev → -A + g ≤ f x) :
    g * ((G ∩ Nev).card : ℝ) - (T + g) * ((G ∩ Bad).card : ℝ) - A * (G.card : ℝ)
      ≤ ∑ x ∈ G, f x := by
  have hpt : ∀ x ∈ G, (if x ∈ Nev then g else 0) - (if x ∈ Bad then T + g else 0) - A ≤ f x := by
    intro x hx
    by_cases hB : x ∈ Bad
    · have h1 := hall x hx
      by_cases hN : x ∈ Nev
      · rw [if_pos hN, if_pos hB]
        linarith
      · rw [if_neg hN, if_pos hB]
        linarith
    · by_cases hN : x ∈ Nev
      · have h1 := hnev x hx hB hN
        rw [if_pos hN, if_neg hB]
        linarith
      · have h1 := hgood x hx hB
        rw [if_neg hN, if_neg hB]
        linarith
  have e1 : ∑ x ∈ G, (if x ∈ Nev then g else 0) = g * ((G ∩ Nev).card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, mul_comm]
  have e2 : ∑ x ∈ G, (if x ∈ Bad then T + g else 0) = (T + g) * ((G ∩ Bad).card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, mul_comm]
  have e3 : ∑ _x ∈ G, A = A * (G.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
  calc g * ((G ∩ Nev).card : ℝ) - (T + g) * ((G ∩ Bad).card : ℝ) - A * (G.card : ℝ)
      = ∑ x ∈ G, ((if x ∈ Nev then g else 0) - (if x ∈ Bad then T + g else 0) - A) := by
        rw [sum_sub_distrib, sum_sub_distrib, e1, e2, e3]
    _ ≤ ∑ x ∈ G, f x := sum_le_sum hpt

/-- The unnormalised signed sum over the starts `1 ≤ x < 2 ^ b`. -/
noncomputable def signedSum (b t : ℕ) : ℝ := ∑ x ∈ Ico 1 (2 ^ b), signed x t

/-- `D_b(t)` of N2477: the mean of the signed count over the starts `1 ≤ x < 2 ^ b`. -/
noncomputable def signedMean (b t : ℕ) : ℝ := signedSum b t / ((2 : ℝ) ^ b - 1)

/-- The starts `1 ≤ x < 2 ^ b` whose shortcut orbit never visits 1. -/
noncomputable def neverSet (b : ℕ) : Finset ℕ :=
  cfilter (Ico 1 (2 ^ b)) (fun x => ∀ i, T₁^[i] x ≠ 1)

lemma mem_neverSet {b x : ℕ} : x ∈ neverSet b ↔ x ∈ Ico 1 (2 ^ b) ∧ ∀ i, T₁^[i] x ≠ 1 := by
  unfold neverSet
  rw [mem_cfilter]

/-! ## The main inequality -/

/-- `(y / 7) ^ 7 ≤ exp y`. -/
lemma pow_seven_le_exp {y : ℝ} (hy : 0 ≤ y) : (y / 7) ^ 7 ≤ Real.exp y := by
  have h1 : y / 7 + 1 ≤ Real.exp (y / 7) := Real.add_one_le_exp _
  have h2 : (y / 7) ^ 7 ≤ Real.exp (y / 7) ^ 7 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 7
  have h3 : Real.exp (y / 7) ^ 7 = Real.exp y := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [← h3]
  exact h2

/-- The polynomial factor in the count of failing starts is beaten by `exp (2 s)` once `s ≥ b / M ^ 2` and
`b` is large against `M`. -/
lemma poly_le_exp {b M c s : ℝ} (hM : 100000 ≤ M) (hb4 : 4 ≤ b) (hb15 : 10 ^ 8 * M ^ 15 ≤ b ^ 2)
    (hc0 : 0 < c) (hcM : 100000 ≤ c * M) (hs : b / M ^ 2 ≤ s) :
    12 * b * ((9 * b + 1) ^ 3 * (9 * b + 4)) ≤ c / 10000 * Real.exp (2 * s) := by
  have hM0 : 0 < M := by linarith
  have hb0 : 0 < b := by linarith
  have ht0 : 0 ≤ b / M ^ 2 := div_nonneg hb0.le (pow_nonneg hM0.le 2)
  have h1 : 12 * b * ((9 * b + 1) ^ 3 * (9 * b + 4)) ≤ 120000 * b ^ 5 := by
    have e1 : 9 * b + 1 ≤ 10 * b := by linarith
    have e2 : 9 * b + 4 ≤ 10 * b := by linarith
    have p1 : (9 * b + 1) ^ 3 ≤ (10 * b) ^ 3 := pow_le_pow_left₀ (by linarith) e1 3
    have p2 : (9 * b + 1) ^ 3 * (9 * b + 4) ≤ (10 * b) ^ 3 * (10 * b) :=
      mul_le_mul p1 e2 (by linarith) (pow_nonneg (by linarith) 3)
    calc 12 * b * ((9 * b + 1) ^ 3 * (9 * b + 4))
        ≤ 12 * b * ((10 * b) ^ 3 * (10 * b)) := mul_le_mul_of_nonneg_left p2 (by linarith)
      _ = 120000 * b ^ 5 := by ring
  have h2 : (2 * (b / M ^ 2) / 7) ^ 7 ≤ Real.exp (2 * s) := by
    calc (2 * (b / M ^ 2) / 7) ^ 7 ≤ Real.exp (2 * (b / M ^ 2)) := pow_seven_le_exp (by linarith)
      _ ≤ Real.exp (2 * s) := Real.exp_le_exp.mpr (by linarith)
  have hM14 : (0 : ℝ) < M ^ 14 := pow_pos hM0 14
  have hkey : 988251600000000 * M ^ 14 ≤ c * 128 * b ^ 2 := by
    calc 988251600000000 * M ^ 14 ≤ 100000 * (128 * 10 ^ 8 * M ^ 14) := by nlinarith
      _ ≤ c * M * (128 * 10 ^ 8 * M ^ 14) := mul_le_mul_of_nonneg_right hcM (by positivity)
      _ = c * 128 * (10 ^ 8 * M ^ 15) := by ring
      _ ≤ c * 128 * b ^ 2 := mul_le_mul_of_nonneg_left hb15 (by linarith)
  have e : c / 10000 * (2 * (b / M ^ 2) / 7) ^ 7 = c * 128 * b ^ 7 / (10000 * 823543 * M ^ 14) := by
    field_simp
    ring
  have h3 : 120000 * b ^ 5 ≤ c / 10000 * (2 * (b / M ^ 2) / 7) ^ 7 := by
    rw [e, le_div_iff₀ (mul_pos (by norm_num) hM14)]
    have h4 := mul_le_mul_of_nonneg_left hkey (pow_nonneg hb0.le 5)
    nlinarith
  calc 12 * b * ((9 * b + 1) ^ 3 * (9 * b + 4)) ≤ 120000 * b ^ 5 := h1
    _ ≤ c / 10000 * (2 * (b / M ^ 2) / 7) ^ 7 := h3
    _ ≤ c / 10000 * Real.exp (2 * s) := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The sizes of the parameters `m = 401 s + 3 M ^ 2 + 1` and `D = 26 (b / M + M)` when `M ≥ 10 ^ 5`,
`b ≥ 10 ^ 6 M ^ 3` and `M ^ 2 s ≤ b + M ^ 2`. -/
lemma sizes {M b s m D : ℝ} (hM : 100000 ≤ M) (hb3 : 10 ^ 6 * M ^ 3 ≤ b) (hs0 : 0 ≤ s)
    (hs : M ^ 2 * s ≤ b + M ^ 2) (hm : m = 401 * s + 3 * M ^ 2 + 1) (hD : D = 26 * (b / M + M)) :
    127 / 100 * D + m ≤ 34 * (b / M) ∧ b / 142 ≤ (b / 20 - m) / 7 ∧ (b / 20 - m) / 7 ≤ b ∧
      0 ≤ D ∧ 0 ≤ m ∧ 4 ≤ b ∧ (∀ t : ℝ, 2074 / 10000 * t ≤ b + D → t ≤ 495 / 100 * b) := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hM13 : M ≤ M ^ 3 := by
    calc M = M ^ 1 := (pow_one _).symm
      _ ≤ M ^ 3 := pow_le_pow_right₀ hM1 (by norm_num)
  have hM23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM1 (by norm_num)
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb3
  have h6M : 10 ^ 6 * M ≤ b := (mul_le_mul_of_nonneg_left hM13 (by norm_num)).trans hb3
  have h6M2 : 10 ^ 6 * M ^ 2 ≤ b := (mul_le_mul_of_nonneg_left hM23 (by norm_num)).trans hb3
  have hq0 : 0 ≤ b / M := div_nonneg hb0.le hM0.le
  have hM2r : 0 < M ^ 2 := pow_pos hM0 2
  have G1 : b / M ≤ b / 100000 := div_le_div_of_nonneg_left hb0.le (by norm_num) hM
  have G2 : M ≤ b / 10 ^ 6 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have G3 : M ≤ b / M / 10 ^ 6 := by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ hM0]
    calc M * 10 ^ 6 * M = 10 ^ 6 * M ^ 2 := by ring
      _ ≤ b := h6M2
  have G4 : M ^ 2 ≤ b / M / 10 ^ 6 := by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ hM0]
    calc M ^ 2 * 10 ^ 6 * M = 10 ^ 6 * M ^ 3 := by ring
      _ ≤ b := hb3
  have G5 : b / M ^ 2 ≤ b / M / 100000 := by
    rw [pow_two, ← div_div]
    exact div_le_div_of_nonneg_left hq0 (by norm_num) hM
  have G6 : 10 ^ 6 ≤ b / M := by
    rw [le_div_iff₀ hM0]
    exact h6M
  have hs_up : s ≤ b / M ^ 2 + 1 := by
    have h : s * M ^ 2 ≤ (b / M ^ 2 + 1) * M ^ 2 := by
      rw [add_mul, div_mul_cancel₀ _ hM2r.ne']
      linarith
    exact le_of_mul_le_mul_right h hM2r
  have hm0 : 0 ≤ m := by
    rw [hm]
    linarith
  have hD0 : 0 ≤ D := by
    rw [hD]
    linarith
  have hA : 127 / 100 * D + m ≤ 34 * (b / M) := by
    rw [hD, hm]
    linarith
  refine ⟨hA, by linarith, by linarith, hD0, hm0, by linarith, fun t ht => ?_⟩
  rw [hD] at ht
  linarith

/-- `√(b s) ≤ b / M + M` when `M ^ 2 s ≤ b + M ^ 2`. -/
lemma sqrt_mul_le {M b s : ℝ} (hM0 : 0 < M) (hb0 : 0 ≤ b) (hs : M ^ 2 * s ≤ b + M ^ 2) :
    Real.sqrt (b * s) ≤ b / M + M := by
  have hM2r : 0 < M ^ 2 := pow_pos hM0 2
  have hW : (b / M + M) * M = b + M ^ 2 := by
    rw [add_mul, div_mul_cancel₀ _ hM0.ne']
    ring
  have h1 : b * s * M ^ 2 ≤ (b / M + M) ^ 2 * M ^ 2 := by
    calc b * s * M ^ 2 = b * (M ^ 2 * s) := by ring
      _ ≤ b * (b + M ^ 2) := mul_le_mul_of_nonneg_left hs hb0
      _ ≤ (b + M ^ 2) * (b + M ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = ((b / M + M) * M) ^ 2 := by rw [hW]; ring
      _ = (b / M + M) ^ 2 * M ^ 2 := by ring
  have h2 : b * s ≤ (b / M + M) ^ 2 := le_of_mul_le_mul_right h1 hM2r
  have h3 : 0 ≤ b / M + M := by
    have h4 := div_nonneg hb0 hM0.le
    linarith
  calc Real.sqrt (b * s) ≤ Real.sqrt ((b / M + M) ^ 2) := Real.sqrt_le_sqrt h2
    _ = b / M + M := Real.sqrt_sq h3

/-- The value at the final record is below `2 ^ m`: `2 ^ (400 s) + 3 b ≤ 2 ^ m` with
`m = 401 s + 3 M ^ 2 + 1` and `b < M ^ 2 s`. -/
lemma value_size {M b s m : ℕ} (hs_lt : b < M ^ 2 * s) (hm : m = 401 * s + 3 * M ^ 2 + 1) :
    2 ^ (400 * s) + 3 * b ≤ 2 ^ m := by
  have h2 : 1 + 3 * b ≤ 3 * (M ^ 2 * s) := by omega
  have h3 : s < 2 ^ s := @Nat.lt_two_pow_self s
  have h4 : 3 * M ^ 2 < 2 ^ (3 * M ^ 2) := @Nat.lt_two_pow_self (3 * M ^ 2)
  have h6 : 1 + 3 * b ≤ 2 ^ (s + 3 * M ^ 2 + 1) := by
    calc 1 + 3 * b ≤ 3 * (M ^ 2 * s) := h2
      _ = 3 * M ^ 2 * s := by ring
      _ ≤ 2 ^ (3 * M ^ 2) * 2 ^ s := Nat.mul_le_mul h4.le h3.le
      _ = 2 ^ (s + 3 * M ^ 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ (s + 3 * M ^ 2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1p : 1 ≤ 2 ^ (400 * s) := Nat.one_le_two_pow
  calc 2 ^ (400 * s) + 3 * b = 2 ^ (400 * s) + 3 * b * 1 := by ring
    _ ≤ 2 ^ (400 * s) + 3 * b * 2 ^ (400 * s) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ h1p) _
    _ = 2 ^ (400 * s) * (1 + 3 * b) := by ring
    _ ≤ 2 ^ (400 * s) * 2 ^ (s + 3 * M ^ 2 + 1) := Nat.mul_le_mul_left _ h6
    _ = 2 ^ m := by
        rw [hm, ← pow_add]
        congr 1
        ring

/-- **A start that passes its record tests**, with the parameter `u = s`: the signed count at date `5 b` is
at least `-(1.27 D + m)`, and at least `(b / 20 - m) / 7` more if the orbit never visits 1. -/
lemma signed_lower_of_good {M b s m x : ℕ} {D : ℝ} (hM : (100000 : ℝ) ≤ M)
    (hb3 : (10 : ℝ) ^ 6 * (M : ℝ) ^ 3 ≤ b) (hs1 : 1 ≤ s) (hs_lt : b < M ^ 2 * s)
    (hs_le : M ^ 2 * s ≤ b + M ^ 2) (hm : m = 401 * s + 3 * M ^ 2 + 1)
    (hD : D = 26 * ((b : ℝ) / M + M)) (hx1 : 1 ≤ x) (hxb : x < 2 ^ b)
    (hgood : x ∉ failSomeRecordTest b (9 * b) (s : ℝ)) :
    -(127 / 100 * D + m) ≤ signed x (5 * b) ∧
    ((∀ i, T₁^[i] x ≠ 1) →
      -(127 / 100 * D + m) + ((b : ℝ) / 20 - m) / 7 ≤ signed x (5 * b)) := by
  have hu : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hM0 : (0 : ℝ) < M := by linarith
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hs_le' : (M : ℝ) ^ 2 * (s : ℝ) ≤ (b : ℝ) + (M : ℝ) ^ 2 := by exact_mod_cast hs_le
  have hm_r : (m : ℝ) = 401 * (s : ℝ) + 3 * (M : ℝ) ^ 2 + 1 := by
    rw [hm]
    push_cast
    ring
  obtain ⟨_, _, _, _, _, _, hdate5⟩ := sizes hM hb3 (Nat.cast_nonneg s) hs_le' hm_r hD
  obtain ⟨τ, hτ9, hrec, hlo, hhi, hall, hval⟩ := (typical_height_walk b (s : ℝ) hu).2 x hxb hgood
  have hsqrt := sqrt_mul_le hM0 hb0 hs_le'
  have hdev : |height x τ - drift * τ| ≤ D := by
    refine (hall τ le_rfl).2.trans ?_
    rw [hD]
    linarith
  have hτr : (τ : ℝ) ≤ 495 / 100 * b := hdate5 τ (date_le_of_dev hdev hhi)
  have hτ5 : τ ≤ 5 * b := by
    have h : (τ : ℝ) ≤ ((5 * b : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  have hpow := value_size hs_lt hm
  have hpow' : (2 : ℝ) ^ (400 * (s : ℝ)) + 3 * b ≤ 2 ^ m := by
    have e1 : (400 * (s : ℝ)) = ((400 * s : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e1, Real.rpow_natCast]
    exact_mod_cast hpow
  have hz : T₁^[τ] x < 2 ^ m := by
    have h : ((T₁^[τ] x : ℕ) : ℝ) < ((2 ^ m : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  obtain ⟨hA, hN⟩ := signed_lower_of_record hx1 hτ5 hdev hz
  refine ⟨by linarith, fun hne => ?_⟩
  have h2 := hN hne
  have hcast : ((5 * b - τ : ℕ) : ℝ) = 5 * (b : ℝ) - τ := by
    rw [Nat.cast_sub hτ5]
    push_cast
    ring
  rw [hcast] at h2
  linarith

/-- The gain from the never-converging starts. -/
lemma term_never {c bR P g N : ℝ} (hc : 0 ≤ c) (hP : 0 ≤ P) (hg : bR / 142 ≤ g) (hg0 : 0 ≤ g)
    (hN : c * P ≤ N) : c * bR * P / 142 ≤ g * N := by
  calc c * bR * P / 142 = bR / 142 * (c * P) := by ring
    _ ≤ g * N := mul_le_mul hg hN (mul_nonneg hc hP) hg0

/-- The loss from the starts that fail a record test. -/
lemma term_bad {c bR P coef Bd Bd' E poly : ℝ} (hb : 0 ≤ bR) (hP : 0 ≤ P) (hE : 0 < E)
    (hcoef : coef ≤ 6 * bR) (hBd0 : 0 ≤ Bd) (hBd : Bd ≤ Bd')
    (hBad : Bd' * E ≤ 2 * bR * poly * P) (hpoly : 12 * bR * poly ≤ c / 10000 * E) :
    coef * Bd ≤ c * bR * P / 10000 := by
  have h1 : coef * Bd ≤ 6 * bR * Bd' := mul_le_mul hcoef hBd hBd0 (by linarith)
  have h2 : 6 * bR * Bd' * E ≤ c * bR * P / 10000 * E := by
    calc 6 * bR * Bd' * E = 6 * bR * (Bd' * E) := by ring
      _ ≤ 6 * bR * (2 * bR * poly * P) := mul_le_mul_of_nonneg_left hBad (by linarith)
      _ = (12 * bR * poly) * (bR * P) := by ring
      _ ≤ (c / 10000 * E) * (bR * P) := mul_le_mul_of_nonneg_right hpoly (mul_nonneg hb hP)
      _ = c * bR * P / 10000 * E := by ring
  exact h1.trans (le_of_mul_le_mul_right h2 hE)

/-- The loss from the typical position of every start. -/
lemma term_rest {c bR P M A Gc : ℝ} (hb : 0 ≤ bR) (hM0 : 0 < M) (hcM : 100000 ≤ c * M)
    (hA : A ≤ 34 * (bR / M)) (hG0 : 0 ≤ Gc) (hG : Gc ≤ P) :
    A * Gc ≤ 34 * (c * bR * P) / 100000 := by
  have hP : 0 ≤ P := hG0.trans hG
  have h1 : bR / M ≤ c * bR / 100000 := by
    rw [div_le_div_iff₀ hM0 (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hcM hb]
  have hq0 : 0 ≤ bR / M := div_nonneg hb hM0.le
  calc A * Gc ≤ 34 * (bR / M) * P := mul_le_mul hA hG hG0 (by linarith)
    _ ≤ 34 * (c * bR / 100000) * P :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hP
    _ = 34 * (c * bR * P) / 100000 := by ring

lemma assemble {c bR P g T A N Bd Gc S : ℝ} (hcbP : 0 ≤ c * bR * P)
    (hsum : g * N - (T + g) * Bd - A * Gc ≤ S) (I1 : c * bR * P / 142 ≤ g * N)
    (I2 : (T + g) * Bd ≤ c * bR * P / 10000) (I3 : A * Gc ≤ 34 * (c * bR * P) / 100000) :
    c / 1000 * bR * P ≤ S := by
  linarith

/-- **The main inequality.** Let `M ≥ 10 ^ 5` and let `b` be large against `M`. If at least `c 2 ^ b` of the
starts `1 ≤ x < 2 ^ b` never reach 1, with `c M ≥ 10 ^ 5`, then the signed sum at date `5 b` is at least
`c b 2 ^ b / 1000`. -/
theorem signedSum_lower {M b : ℕ} {c : ℝ} (hM : 100000 ≤ M) (hb3 : 10 ^ 6 * M ^ 3 ≤ b)
    (hb15 : 10 ^ 8 * M ^ 15 ≤ b ^ 2) (hc0 : 0 < c) (hcM : 100000 ≤ c * M)
    (hnev : c * 2 ^ b ≤ ((neverSet b).card : ℝ)) :
    c / 1000 * b * 2 ^ b ≤ signedSum b (5 * b) := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = b / M ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 401 * s + 3 * M ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 26 * ((b : ℝ) / M + M) := ⟨_, rfl⟩
  have hMpos : 0 < M := by omega
  have hM2 : 0 < M ^ 2 := pow_pos hMpos 2
  have hs1 : 1 ≤ s := by
    rw [hs]
    exact Nat.le_add_left 1 _
  have hs_lt : b < M ^ 2 * s := by
    rw [hs]
    exact Nat.lt_mul_div_succ b hM2
  have hs_le : M ^ 2 * s ≤ b + M ^ 2 := by
    rw [hs]
    have h := Nat.mul_div_le b (M ^ 2)
    calc M ^ 2 * (b / M ^ 2 + 1) = M ^ 2 * (b / M ^ 2) + M ^ 2 := by ring
      _ ≤ b + M ^ 2 := Nat.add_le_add_right h _
  clear hs
  have hMr : (100000 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hb3r : (10 : ℝ) ^ 6 * (M : ℝ) ^ 3 ≤ b := by exact_mod_cast hb3
  have hb15r : (10 : ℝ) ^ 8 * (M : ℝ) ^ 15 ≤ (b : ℝ) ^ 2 := by exact_mod_cast hb15
  have hs_le' : (M : ℝ) ^ 2 * (s : ℝ) ≤ (b : ℝ) + (M : ℝ) ^ 2 := by exact_mod_cast hs_le
  have hs_lt' : (b : ℝ) < (M : ℝ) ^ 2 * (s : ℝ) := by exact_mod_cast hs_lt
  have hm_r : (m : ℝ) = 401 * (s : ℝ) + 3 * (M : ℝ) ^ 2 + 1 := by
    rw [hm]
    push_cast
    ring
  obtain ⟨hA_le, hg_lo, hg_hi, hD0, hm0, hb4, _⟩ :=
    sizes hMr hb3r (Nat.cast_nonneg s) hs_le' hm_r hD
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hg0 : 0 ≤ ((b : ℝ) / 20 - m) / 7 := le_trans (div_nonneg hb0 (by norm_num)) hg_lo
  have hA0 : 0 ≤ 127 / 100 * D + m := by linarith
  have hM2r : (0 : ℝ) < (M : ℝ) ^ 2 := pow_pos hM0 2
  have hs_ge : (b : ℝ) / (M : ℝ) ^ 2 ≤ s := by
    rw [div_le_iff₀ hM2r]
    linarith
  have hu : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  -- every start
  have hsum := sum_lower (G := Ico 1 (2 ^ b)) (Bad := failSomeRecordTest b (9 * b) (s : ℝ))
    (Nev := neverSet b) (f := fun x => signed x (5 * b)) (T := ((5 * b : ℕ) : ℝ)) hA0 hg0
    (fun x _ => neg_le_signed x (5 * b))
    (fun x hx hxbad =>
      (signed_lower_of_good hMr hb3r hs1 hs_lt hs_le hm hD (mem_Ico.mp hx).1 (mem_Ico.mp hx).2
        hxbad).1)
    (fun x hx hxbad hxnev =>
      (signed_lower_of_good hMr hb3r hs1 hs_lt hs_le hm hD (mem_Ico.mp hx).1 (mem_Ico.mp hx).2
        hxbad).2 (mem_neverSet.mp hxnev).2)
  have hNevG : Ico 1 (2 ^ b) ∩ neverSet b = neverSet b :=
    inter_eq_right.mpr (fun x hx => (mem_neverSet.mp hx).1)
  rw [hNevG] at hsum
  -- the three terms
  have hP : (0 : ℝ) ≤ 2 ^ b := by positivity
  have I1 := term_never hc0.le hP hg_lo hg0 hnev
  have hBadG : ((Ico 1 (2 ^ b) ∩ failSomeRecordTest b (9 * b) (s : ℝ)).card : ℝ)
      ≤ ((failSomeRecordTest b (9 * b) (s : ℝ)).card : ℝ) := by
    exact_mod_cast card_le_card inter_subset_right
  have hcoef : ((5 * b : ℕ) : ℝ) + ((b : ℝ) / 20 - m) / 7 ≤ 6 * b := by
    push_cast
    linarith
  have I2 := term_bad hb0 hP (Real.exp_pos (2 * (s : ℝ))) hcoef (Nat.cast_nonneg _) hBadG
    (typical_height_walk b (s : ℝ) hu).1 (poly_le_exp hMr hb4 hb15r hc0 hcM hs_ge)
  have hGcard : ((Ico 1 (2 ^ b)).card : ℝ) ≤ 2 ^ b := by
    have h : (Ico 1 (2 ^ b)).card ≤ 2 ^ b := by
      rw [Nat.card_Ico]
      exact Nat.sub_le _ _
    exact_mod_cast h
  have I3 := term_rest hb0 hM0 hcM hA_le (Nat.cast_nonneg _) hGcard
  have hcbP : 0 ≤ c * (b : ℝ) * 2 ^ b := mul_nonneg (mul_nonneg hc0.le hb0) hP
  have hfinal := assemble hcbP hsum I1 I2 I3
  unfold signedSum
  exact hfinal

/-! ## The criterion -/

/-- A lower bound for a filter of `range X` taken with any decidability instance passes to any set that
contains the points with the property. -/
lemma le_card_of_le_card_filter {X : ℕ} {p : ℕ → Prop} {ip : DecidablePred p} {S : Finset ℕ} {v : ℝ}
    (hv : v ≤ ((@Finset.filter ℕ p ip (range X)).card : ℝ)) (h : ∀ n < X, p n → n ∈ S) :
    v ≤ (S.card : ℝ) := by
  have h1 : (@Finset.filter ℕ p ip (range X)).card ≤ S.card := by
    apply card_le_card
    intro n hn
    obtain ⟨h2, h3⟩ := (@Finset.mem_filter ℕ p ip (range X) n).mp hn
    exact h n (mem_range.mp h2) h3
  exact hv.trans (by exact_mod_cast h1)

/-- **N2477 §2, the sufficient direction.** Assume the fixed-target predecessor-density theorem. If for every
`ε > 0` there are arbitrarily large widths `b` with `D_b(5 b) ≤ ε b`, where `D_b(t)` is the mean over the
starts `1 ≤ x < 2 ^ b` of the signed count `2 K_t(x) - t`, then every positive integer reaches 1. -/
theorem conjecture_of_signedMean (hpred : Dense.PredecessorsPositiveLowerDensity)
    (hmean : ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ b ≥ B, signedMean b (5 * b) ≤ ε * b) : Conjecture := by
  intro n hn
  by_contra hnot
  obtain ⟨j, hj⟩ := Dense.exists_iterate_not_three_dvd n hn
  have hapos : 0 < T^[j] n := Dense.iterate_T_pos hn j
  have hanot : ¬ ReachesOne (T^[j] n) := by
    rintro ⟨k, hk⟩
    exact hnot ⟨k + j, by rw [Function.iterate_add_apply]; exact hk⟩
  obtain ⟨c, hc, X₀, hX⟩ := hpred (T^[j] n) hapos hj
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, 100000 ≤ M ∧ (100000 : ℝ) ≤ c * M := by
    obtain ⟨k, hk⟩ := exists_nat_gt (100000 / c)
    refine ⟨k + 100000, by omega, ?_⟩
    have h1 : 100000 / c < ((k + 100000 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h2 := (div_lt_iff₀ hc).mp h1
    linarith
  obtain ⟨b, hbB, hbmean⟩ := hmean (c / 2000) (div_pos hc (by norm_num)) (M ^ 16 + X₀ + 1)
  have hbM : M ^ 16 ≤ b := by omega
  have hb1 : 1 ≤ b := by omega
  have h13 : 10 ^ 6 ≤ M ^ 13 := by
    calc 10 ^ 6 ≤ 100000 ^ 13 := by norm_num
      _ ≤ M ^ 13 := Nat.pow_le_pow_left hM1 13
  have h17 : 10 ^ 8 ≤ M ^ 17 := by
    calc 10 ^ 8 ≤ 100000 ^ 17 := by norm_num
      _ ≤ M ^ 17 := Nat.pow_le_pow_left hM1 17
  have hb3 : 10 ^ 6 * M ^ 3 ≤ b := by
    calc 10 ^ 6 * M ^ 3 ≤ M ^ 13 * M ^ 3 := Nat.mul_le_mul_right _ h13
      _ = M ^ 16 := by ring
      _ ≤ b := hbM
  have hb15 : 10 ^ 8 * M ^ 15 ≤ b ^ 2 := by
    calc 10 ^ 8 * M ^ 15 ≤ M ^ 17 * M ^ 15 := Nat.mul_le_mul_right _ h17
      _ = (M ^ 16) ^ 2 := by ring
      _ ≤ b ^ 2 := Nat.pow_le_pow_left hbM 2
  -- the never-converging starts in the box
  have hX0 : X₀ ≤ 2 ^ b := by
    have h := @Nat.lt_two_pow_self b
    omega
  have hcount : c * (2 : ℝ) ^ b ≤ ((neverSet b).card : ℝ) := by
    have h1 := le_card_of_le_card_filter (S := neverSet b) (hX (2 ^ b) hX0) (fun m hm hp => by
      have hmnot : ¬ ReachesOne m := Dense.not_reachesOne_of_reaches hanot hp.2
      refine mem_neverSet.mpr ⟨mem_Ico.mpr ⟨hp.1, hm⟩, fun i hi => hmnot ?_⟩
      obtain ⟨k, _, e⟩ := exists_iterate_T_eq_iterate_T₁ i m
      exact ⟨k, by rw [e, hi]⟩)
    push_cast at h1
    exact h1
  have hlow := signedSum_lower hM1 hb3 hb15 hc hM2 hcount
  -- the hypothesis at this width
  have hP1 : (1 : ℝ) < 2 ^ b := by
    have h : 1 < 2 ^ b := Nat.one_lt_two_pow (by omega)
    exact_mod_cast h
  have hden : (0 : ℝ) < 2 ^ b - 1 := by linarith
  unfold signedMean at hbmean
  rw [div_le_iff₀ hden] at hbmean
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hP0 : (0 : ℝ) < 2 ^ b := by positivity
  have hcb' : 0 < c * (b : ℝ) := mul_pos hc (by linarith)
  have hcb : 0 < c * (b : ℝ) * 2 ^ b := mul_pos hcb' hP0
  nlinarith

end MeanCriterion
end Collatz

#print axioms Collatz.MeanCriterion.window_lower
#print axioms Collatz.MeanCriterion.window_lower_never
#print axioms Collatz.MeanCriterion.signed_lower_of_record
#print axioms Collatz.MeanCriterion.sum_lower
#print axioms Collatz.MeanCriterion.poly_le_exp
#print axioms Collatz.MeanCriterion.signed_lower_of_good
#print axioms Collatz.MeanCriterion.signedSum_lower
#print axioms Collatz.MeanCriterion.conjecture_of_signedMean
