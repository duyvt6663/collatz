import DHard
import DInverse

/-! A unit obstruction survives every single-run inverse comparison at
    every date of an arbitrarily long initial climb. -/
namespace Descent
open Collatz Cycles

private theorem inverse_count {r u b z : ℕ} (eq : 2^b*z+1 = 3^r*u) :
    oddCount (2^r*u-1) (b+r) ≤ r := by
  induction b generalizing z with
  | zero =>
    rw [Nat.zero_add]
    generalize 2^r*u-1 = y
    clear eq
    induction r with
    | zero => simp [oddCount]
    | succ r ih => rw [oddCount_succ]; omega
  | succ b ih =>
    rw [pow_succ, Nat.mul_assoc] at eq
    have h := ih eq
    rw [Nat.succ_add, oddCount_succ, inverse_path eq]
    omega

private theorem short_halvings {a m z r b u : ℕ} (ha : 16 ≤ a) (hm : m < 108^a)
    (hz : m ≤ z) (eq : 2^b*z+1 = 3^r*u) (bad : 2^r*u ≤ m) :
    2^(b+1) < (3:ℕ)^(3*a) := by
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at eq; omega)
  have hr : r < 7*a := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    rw [Nat.pow_mul]
    exact ((Nat.le_mul_of_pos_right _ hu).trans bad).trans_lt
      (hm.trans_le (Nat.pow_le_pow_left (by decide) _))
  have hbr : 2^(b+r) < (3:ℕ)^r := by
    apply Nat.lt_of_mul_lt_mul_right (a := u)
    rw [pow_add, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (bad.trans hz)).trans_lt (by omega)
  have h5 : 5*(b+r) < 8*r := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    rw [Nat.mul_comm 5, Nat.pow_mul, Nat.pow_mul 2 8 r]
    have hh := Nat.pow_lt_pow_left hbr (by decide : 5 ≠ 0)
    rw [← pow_mul 3, Nat.mul_comm r 5, pow_mul 3] at hh
    exact hh.trans_le (Nat.pow_le_pow_left (by decide) r)
  apply (Nat.pow_lt_pow_iff_left (n := 2) (by decide)).mp
  rw [← pow_mul, ← pow_mul, show 3*a*2 = 2*(3*a) by omega, pow_mul 3]
  calc
    _ ≤ (2:ℕ)^(3*(3*a)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ < (3^2)^(3*a) := by
      rw [pow_mul]
      exact Nat.pow_lt_pow_left (by decide) (by omega)

private theorem impossible_residue {a m i z b r u : ℕ} (hm : 1 ≤ m)
    (hd : 3^(3*a) ∣ m-1) (hi : 2^i*(z+1) = 3^i*(m+1))
    (eq : 2^b*z+1 = 3^r*u) (hr : i+3*a < r)
    (hb : 2^(b+1) < (3:ℕ)^(3*a)) : False := by
  have h23 : 2^i ≤ (3:ℕ)^i := Nat.pow_le_pow_left (by decide) _
  let v := 2*3^i-2^i
  have he : 2^i*z = 3^i*(m-1) + v := by
    rw [show m+1 = (m-1)+2 by omega, Nat.mul_add (3^i), Nat.mul_succ] at hi
    unfold v
    omega
  have hdiv : 3^(i+3*a) ∣ 2^b*v + 2^i := by
    have hd₁ : 3^(i+3*a) ∣ 2^b*(3^i*(m-1)) := by
      rw [pow_add]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left _ hd) _
    have hd₂ : 3^(i+3*a) ∣ 2^i*(2^b*z+1) := by
      rw [eq]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow 3 hr.le) _) _
    rw [Nat.mul_succ, Nat.mul_left_comm, he, Nat.mul_add, Nat.add_assoc] at hd₂
    exact (Nat.dvd_add_right hd₁).mp hd₂
  have ht : 2^b*v + 2^i < 3^(i+3*a) := by
    calc
      _ ≤ 2^b*v + 2^b*2^i := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by positivity)) _
      _ = 2^(b+1)*3^i := by
        rw [← Nat.mul_add, show v + 2^i = 2*3^i by unfold v; omega,
          pow_succ, Nat.mul_assoc]
      _ < _ := by
        rw [pow_add 3, Nat.mul_comm (3^i)]
        exact Nat.mul_lt_mul_of_pos_right hb (by positivity)
  exact (Nat.not_le.mpr ht) (Nat.le_of_dvd (by positivity) hdiv)

/-- The stronger congruence prevents every inverse block from witnessing
    a strict descent during the initial climb. The eventual descent occurs
    by time 2a. -/
theorem hard_safe (a : ℕ) (ha : 16 ≤ a) :
    ∃ m : ℕ, 36000 ≤ m ∧ m%4 = 3 ∧ m%3 = 1 ∧ m%27 = 1 ∧
    3^(3*a) ∣ m-1 ∧ 2^a ≤ m+1 ∧ m < 108^a ∧
    (∀ i < a, T₁^[i] m < T₁^[i+1] m) ∧ T₁^[2*a] m < m ∧
    (∀ y i j : ℕ, y < m → i ≤ a → T₁^[j] y = T₁^[i] m → i+3*a < oddCount y j) ∧
    (∀ i ≤ a, BlockSafe m (T₁^[i] m)) := by
  obtain ⟨m,hm,h4,h3,lb,ub,rise,drop,hd,climb⟩ := hard_parameters a (3*a) ha (by omega)
  rw [pow_mul, ← Nat.mul_pow] at ub
  have h27 : 27 ∣ m-1 := dvd_trans (Nat.pow_dvd_pow 3 (by omega : 3 ≤ 3*a)) hd
  refine ⟨m,hm,h4,h3,by omega,hd,lb,ub,rise,drop,?_,?_⟩
  · exact fun _ i _ hy hi meet => odd_excess (by omega) hd (climb i hi) hy meet
  intro i hi r b u eq _
  have hz : m ≤ T₁^[i] m := by
    clear eq
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (ih (by omega)).trans (rise i hi).le
  by_contra! bad
  have hb := short_halvings ha ub hz eq (by omega)
  have hr := (odd_excess (by omega : 1 ≤ m) hd (climb i hi)
    (by omega : 2^r*u-1 < m) (inverse_path eq)).trans_le (inverse_count eq)
  exact impossible_residue (by omega) hd (climb i hi) eq hr hb

end Descent
