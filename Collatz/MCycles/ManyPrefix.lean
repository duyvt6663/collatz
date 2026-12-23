import Collatz.MCycles.ManyObstruction

/-! The arithmetic estimates plus any fixed initial stretch of rising steps
    can hold even when the supposed least minimum later decreases. -/
namespace ManyRise
open Collatz

private theorem square_residue (a : ℕ) :
    ∃ q : ℕ, 3^(2^a) = 1 + 2^(a+1)*q := by
  induction a with
  | zero => exact ⟨1, rfl⟩
  | succ a ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q+2^a*q^2, ?_⟩
    rw [pow_succ 2 a, pow_mul, hq]
    ring

private theorem climb (a u : ℕ) (hu : 0 < u) :
    T₁^[a] (2^a*u-1) + 1 = 3^a*u ∧
    ∀ i < a, T₁^[i] (2^a*u-1) < T₁^[i+1] (2^a*u-1) := by
  induction a generalizing u with
  | zero =>
    simp
    omega
  | succ a ih =>
    have hp : 0 < 2^a*u := by positivity
    have step : T₁ (2^(a+1)*u-1) = 2^a*(3*u)-1 := by
      rw [pow_succ', Nat.mul_assoc]
      unfold T₁
      rw [if_neg (by omega), Nat.mul_left_comm (2^a) 3 u]
      omega
    obtain ⟨top,rise⟩ := ih (3*u) (by omega)
    constructor
    · rw [Function.iterate_succ_apply, step, top, pow_succ, Nat.mul_assoc]
    · intro i hi
      cases i with
      | zero =>
        rw [Function.iterate_zero_apply, Function.iterate_one, step, pow_succ',
          Nat.mul_assoc, Nat.mul_left_comm (2^a)]
        omega
      | succ i =>
        rw [Function.iterate_succ_apply _ i, Function.iterate_succ_apply _ (i+1), step]
        exact rise i (by omega)

private theorem fall (a q : ℕ) : T₁^[a] (2^a*q) = q := by
  induction a with
  | zero => simp
  | succ a ih =>
    have step : T₁ (2^(a+1)*q) = 2^a*q := by
      rw [pow_succ', Nat.mul_assoc]
      unfold T₁
      rw [if_pos (by omega)]
      omega
    rw [Function.iterate_succ_apply, step, ih]

/-- Any prescribed number of initially rising steps, followed by a drop
    below the proposed minimum by twice that time. -/
theorem long_false_positives (a : ℕ) (ha : 16 ≤ a) :
    ∃ m : ℕ, 2^a ≤ m ∧ m % 3 = 2 ∧ Constraints m m (2*m) (nextExponent (2*m)) ∧
      (∀ i < a, T₁^[i] m < T₁^[i+1] m) ∧ T₁^[2*a] m < m := by
  let u := 3^(2^a-a)
  let m := 2^a*u-1
  have hlarge : 65536 ≤ (2:ℕ)^a :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha
  have htwice : 2*a ≤ 2^a := by
    clear hlarge
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ a ha ih => rw [Nat.pow_succ]; omega
  have hu : 2^a ≤ u := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) a).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hm : m+1 = 2^a*u := Nat.sub_add_cancel (by exact Nat.mul_pos (by omega) (by omega))
  have hm' : 2^a ≤ m := by
    have := Nat.mul_le_mul_left (2^a) (show 2 ≤ u by omega)
    omega
  have hmod : m%3 = 2 := by
    have heu : u = 3 * 3^(2^a-a-1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2^a-a)]
    rw [heu, Nat.mul_left_comm] at hm
    omega
  obtain ⟨htop,hrise⟩ := climb a u (by omega)
  refine ⟨m, hm', hmod, obstruction m m (by omega) le_rfl, hrise, ?_⟩
  obtain ⟨q,hq⟩ := square_residue a
  have he : 3^a*u = 1 + 2^a*(2*q) := by
    unfold u
    rw [← Nat.pow_add, Nat.add_sub_of_le (show a ≤ 2^a by omega), hq, pow_succ,
      Nat.mul_assoc]
  have htop' : T₁^[a] m = 2^a*(2*q) := by
    change T₁^[a] m + 1 = 3^a*u at htop
    omega
  rw [two_mul, Function.iterate_add_apply, htop', fall]
  apply Nat.lt_of_mul_lt_mul_left (a := 2^a)
  have hgap : 3^a + 1 ≤ 2^a*2^a := by
    rw [← Nat.mul_pow]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have hmul := Nat.mul_le_mul_right u hgap
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← hm, Nat.mul_add, Nat.mul_one] at hmul
  omega

end ManyRise
