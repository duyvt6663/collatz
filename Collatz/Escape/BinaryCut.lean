import Collatz.Escape.Calibration
import Collatz.Escape.Diagonal

/-!
# Exactly when the corrected-height cutoff is redundant

After n steps the endpoint lies in the same ternary block (indexed
using the odd count) as the binary block of the starting value.
All comparisons are exact at the endpoints. No ascent condition is used.
-/

namespace Collatz.Escape
open Cycles Finset
open scoped Classical

theorem odd_front (x n : ℕ) :
    oddCount x (n+1) = oddCount (T₁ x) n + x % 2 := by
  simp only [oddCount, sum_range_succ', Function.iterate_succ_apply, Function.iterate_zero_apply]

/-- The two block comparisons preserve equality as well as either strict side. -/
theorem block_compare (x n q : ℕ) :
    (T₁^[n] x ≤ 3^oddCount x n * q ↔ x ≤ 2^n * q) ∧
    (T₁^[n] x < 3^oddCount x n * q ↔ x < 2^n * q) := by
  induction n generalizing x q with
  | zero => simp [oddCount]
  | succ n ih =>
    rw [Function.iterate_succ_apply, odd_front, pow_add, mul_assoc, pow_succ', mul_assoc]
    rw [(ih (T₁ x) (3^(x%2)*q)).1, (ih (T₁ x) (3^(x%2)*q)).2]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [T₁_even h,h,pow_zero,one_mul]
      omega
    · rw [T₁_odd h,h,pow_one,mul_left_comm (2^n) 3]
      omega

theorem height_test_nat {x B : ℕ} (hx : 0 < x) (hb : 0 < B) (n : ℕ) :
    1 / (B:ℝ) ≤ score x n ↔ 2^n * T₁^[n] x ≤ 3^oddCount x n * B := by
  have ht : (0:ℝ) < T₁^[n] x := by exact_mod_cast iterate_T₁_pos hx n
  rw [score_eq hx, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  norm_cast

/-- For every multiple of the binary scale the two cutoffs coincide. -/
theorem aligned_height {x B n : ℕ} (hx : 0 < x) (hb : 0 < B) (h : 2^n ∣ B) :
    1 / (B:ℝ) ≤ score x n ↔ x ≤ B := by
  rw [height_test_nat hx hb]
  obtain ⟨q,rfl⟩ := h
  rw [mul_left_comm (3^oddCount x n) (2^n)]
  exact (show 2^n * T₁^[n] x ≤ 2^n * (3^oddCount x n * q) ↔
      T₁^[n] x ≤ 3^oddCount x n * q from
    ⟨fun he => Nat.le_of_mul_le_mul_left he (by positivity), Nat.mul_le_mul_left _⟩).trans
      (block_compare x n q).1

/-- Conversely it suffices to test the start at the right endpoint. -/
theorem height_boundary {B : ℕ} (hb : 0 < B) (n : ℕ) :
    1 / (B:ℝ) ≤ score B n ↔ 2^n ∣ B := by
  constructor
  · intro h
    have e : 2^n * T₁^[n] B = 3^oddCount B n * B := by
      have he := le_antisymm h (score_bound B n)
      have ht : (0:ℝ) < T₁^[n] B := by exact_mod_cast iterate_T₁_pos hb n
      rw [score_eq hb, div_eq_div_iff (by positivity) (by positivity), one_mul] at he
      exact_mod_cast he
    apply ((show Nat.Coprime 2 3 by decide).pow n (oddCount B n)).dvd_of_dvd_mul_left
    exact ⟨_,e.symm⟩
  · intro h
    exact (aligned_height hb hb h).mpr le_rfl

theorem all_height_iff {B : ℕ} (hb : 0 < B) (n : ℕ) :
    (∀ x : ℕ, 0 < x → (1 / (B:ℝ) ≤ score x n ↔ x ≤ B)) ↔ 2^n ∣ B :=
  ⟨fun h => (height_boundary hb n).mp ((h B hb).mpr le_rfl),
   fun h _ hx => aligned_height hx hb h⟩

/-- The binary row needs no separate corrected-height filter. -/
theorem binary_membership {x n : ℕ} :
    x ∈ retained (2^n) n ↔ 0 < x ∧ x ≤ 2^n ∧ competes x n := by
  rw [retained, mem_filter, mem_Icc, qualified]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.1⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2,
    (aligned_height h.1 (by positivity) (dvd_refl _)).mpr h.2.1⟩⟩

/-- Separation gives the ordinary list at the actual binary cutoff. -/
theorem binary_first_of_separated {x n B : ℕ} (hx : 0 < x) (hb : B ≤ x)
    (hs : separated B n) :
    x ∈ retained (2^n) n ↔ x ≤ 2^n ∧ firstOrigin x n := by
  rw [binary_membership, and_iff_right hx, competes_iff_firstOrigin hx hb hs]

end Collatz.Escape
