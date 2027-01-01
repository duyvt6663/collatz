import Collatz.PeriodElevenMoving

/-!
# Exact triples and signed changes in rows of integers

Finite ingredients for the moving rows. The hypotheses on whole intervals
and the large-scale estimates for their means are separate from this file.
-/

namespace Collatz.PeriodEleven.Rows

open Collatz.Affine Collatz.Cycles Finset

/-- A physical low word determines the signed shift in the level index. -/
def gap (u d : ℕ) : ℤ := 1 + (oddCount (3 * u) d : ℤ) - oddCount u d

theorem same_gap (u v d : ℕ) (h : v ≡ 3 * u [MOD 2 ^ d]) :
    1 + (oddCount v d : ℤ) - oddCount u d = gap u d := by
  rw [oddCount_eq_of_modEq h]
  rfl

private theorem flip (x d q : ℕ) (hq : q % 2 = 1) :
    T₁^[d] (x + 2 ^ d * q) % 2 = 1 - T₁^[d] x % 2 := by
  have h (a : ℕ) : 3 ^ a % 2 = 1 := by
    induction a with
    | zero => rfl
    | succ a ha => rw [pow_succ, Nat.mul_mod, ha]
  rw [iterate_add_two_pow_mul, Nat.add_mod, Nat.mul_mod, h, hq]
  omega

theorem children (u d : ℕ) :
    let a := (T₁^[d] (3 * u) % 2 : ℤ) - (T₁^[d] u % 2 : ℤ)
    gap u (d + 1) = gap u d + a ∧
    gap (u + 2 ^ d) (d + 1) = gap u d - a := by
  have hx : u + 2 ^ d ≡ u [MOD 2 ^ d] := by simp [Nat.ModEq]
  have hy := hx.mul_left 3
  have hf := flip u d 1 (by decide)
  rw [mul_one] at hf
  have hg := flip (3 * u) d 3 (by decide)
  rw [show 3 * u + 2 ^ d * 3 = 3 * (u + 2 ^ d) by ring] at hg
  dsimp only [gap]
  simp only [oddCount_succ, oddCount_eq_of_modEq hx, oddCount_eq_of_modEq hy]
  omega

/-- Both positive and negative masses increase by the same amount. -/
theorem increment (u d : ℕ) :
    let cost : ℤ := if gap u d = 0 ∧ T₁^[d] (3*u) % 2 ≠ T₁^[d] u % 2 then 1 else 0
    (max (gap u (d+1)) 0 + max (gap (u+2^d) (d+1)) 0 = 2 * max (gap u d) 0 + cost) ∧
    (max (-gap u (d+1)) 0 + max (-gap (u+2^d) (d+1)) 0 = 2 * max (-gap u d) 0 + cost) := by
  obtain ⟨hl, hr⟩ := children u d
  dsimp only
  split <;> omega

theorem sum_gap (d : ℕ) : ∑ u ∈ range (2 ^ d), gap u d = (2 : ℤ) ^ d := by
  induction d with
  | zero => simp [gap, oddCount]
  | succ d ih =>
    rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
    have he (i : ℕ) : gap i (d+1) + gap (2^d+i) (d+1) = gap i d + gap i d := by
      obtain ⟨hl, hr⟩ := children i d
      rw [Nat.add_comm (2^d) i, hl, hr]
      ring
    simp_rw [he]
    rw [sum_add_distrib, ih, pow_succ, mul_two]

theorem exact_residue (u b m i : ℕ) (hb : u ≡ b [MOD m]) :
    3 ^ i * u ≡ 3 ^ i * b [MOD m] := hb.mul_left _

theorem exact_crossing (f : ℕ → Prop) (u n : ℕ)
    (lo : ¬ f u) (hi : f (3 ^ n * u)) :
    ∃ i < n, ¬ f (3 ^ i * u) ∧ f (3 * (3 ^ i * u)) := by
  classical
  induction n with
  | zero => simp [lo] at hi
  | succ n ih =>
    by_cases hm : f (3 ^ n * u)
    · obtain ⟨i, hi', h⟩ := ih hm
      exact ⟨i, by omega, h⟩
    · refine ⟨n, by omega, hm, ?_⟩
      rw [pow_succ', mul_assoc] at hi
      exact hi

/-- Translate a row sum inside constant lower and upper margins. -/
theorem edge (f : ℕ → ℚ) (n m : ℕ) (c : ℚ)
    (lo : ∀ i < m, f i = 0) (hi : ∀ i < m, f (n+i) = c) :
    (∑ i ∈ range n, f (m+i)) = (∑ i ∈ range n, f i) + m*c := by
  have he : (∑ i ∈ range m, f i) + (∑ i ∈ range n, f (m+i)) =
      (∑ i ∈ range n, f i) + ∑ i ∈ range m, f (n+i) := by
    rw [← sum_range_add, ← sum_range_add, Nat.add_comm m n]
  rw [sum_eq_zero (fun i h => lo i (mem_range.mp h)), zero_add] at he
  have hc : (∑ i ∈ range m, f (n+i)) = ∑ _i ∈ range m, c :=
    sum_congr rfl (fun i h => hi i (mem_range.mp h))
  rw [hc] at he
  simpa using he

end Collatz.PeriodEleven.Rows
