import Relaunch.Window

/-! Finite growth and sum estimates on an allowed orbit. -/
namespace Collatz.RestartStudy.Packet

def Mul (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 1
  | i+1 => Mul w i * factor (w i)

def Den (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 1
  | i+1 => Den w i * width (w i)

theorem Mul_pos (w : ℕ → Bool) (n : ℕ) : 0 < Mul w n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ i ih =>
    rw [Mul]
    exact Nat.mul_pos ih (by unfold factor; split <;> decide)

theorem Den_pos (w : ℕ → Bool) (n : ℕ) : 0 < Den w n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ i ih =>
    rw [Den]
    exact Nat.mul_pos ih (by unfold width; split <;> decide)

variable {w : ℕ → Bool} {x : ℕ → ℕ} {n : ℕ}

theorem growth_full (p : 2 ≤ x 0)
    (path : ∀ i<n, Allowed (x i) ∧ (w i = decide (x i %2=1)) ∧ nextU (x i)=x (i+1)) :
    2 ≤ x n ∧
    Mul w n * (x 0-1) ≤ Den w n * (x n-1) ∧
    Den w n * x n ≤ Mul w n * x 0 ∧
    (∑ i : Fin (n+1), x i.val) + 8 * x 0 ≤ 9 * x n := by
  induction n with
  | zero =>
    simp [Mul, Den]
    omega
  | succ n ih =>
    obtain ⟨pos, lo, hi, total⟩ := ih (fun i l => path i (by omega))
    obtain ⟨ok, row, step⟩ := path n (by omega)
    have one :
        factor (w n) * (x n-1) ≤ width (w n) * (x (n+1)-1) ∧
        width (w n) * x (n+1) ≤ factor (w n) * x n ∧
        9 * x n ≤ 8 * x (n+1) := by
      rw [row, ←step]
      unfold Allowed at ok
      unfold factor width nextU
      by_cases o : x n % 2 = 1 <;>
        simp only [o, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> omega
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [Mul, Den, Nat.mul_comm (Mul w n), Nat.mul_assoc, Nat.mul_assoc]
      have h := Nat.mul_le_mul_left (factor (w n)) lo
      rw [Nat.mul_left_comm (factor (w n)) (Den w n)] at h
      exact h.trans (Nat.mul_le_mul_left (Den w n) one.1)
    · rw [Mul, Den, Nat.mul_comm (Mul w n), Nat.mul_assoc, Nat.mul_assoc]
      have h := Nat.mul_le_mul_left (factor (w n)) hi
      rw [Nat.mul_left_comm (factor (w n)) (Den w n)] at h
      exact (Nat.mul_le_mul_left (Den w n) one.2.1).trans h
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      omega

theorem growth (p : 2 ≤ x 0)
    (path : ∀ i<n, Allowed (x i) ∧ (w i = decide (x i %2=1)) ∧ nextU (x i)=x (i+1)) :
    Mul w n * (x 0-1) ≤ Den w n * (x n-1) ∧
    Den w n * x n ≤ Mul w n * x 0 ∧
    (∑ i : Fin (n+1), x i.val) ≤ 9 * x n := by
  obtain ⟨_,lo,hi,total⟩ := growth_full p path
  exact ⟨lo,hi,by omega⟩

theorem growth_sum (p : 2 ≤ x 0)
    (path : ∀ i<n, Allowed (x i) ∧ (w i = decide (x i %2=1)) ∧ nextU (x i)=x (i+1)) :
    4 * (∑ i : Fin (n+1), x i.val) * Den w n ≤ (36*x 0)*Mul w n := by
  obtain ⟨_,hi,total⟩ := growth p path
  calc
    _ ≤ 4 * (9 * x n) * Den w n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ total)
    _ = 36 * (Den w n * x n) := by ring
    _ ≤ 36 * (Mul w n * x 0) := Nat.mul_le_mul_left _ hi
    _ = _ := by ring

end Collatz.RestartStudy.Packet
