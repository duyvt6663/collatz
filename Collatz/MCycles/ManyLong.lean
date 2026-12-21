import Collatz.MCycles.RhinClosed

/-! A finite bound on the odd-step count for each positive number of minima. -/
namespace ManyRise
set_option exponentiation.threshold 400

/-- Combine the upper bound from the orbit with the explicit lower bound
    for the linear form in logarithms. -/
theorem poly (m t K D : ℕ) (hm : 0 < m) (hk : 2 ≤ K) (hd : K ≤ D) (hd' : D ≤ 2*K)
    (hu : |(D:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3| < (t:ℝ)/m) :
    m < 2*10^306*t*(2*K)^14 := by
  have hlo := OneRise.log_gap D K hk hd hd'
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hk' : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hp := hlo.trans_lt hu
  rw [div_lt_div_iff₀ (by positivity) hm', one_mul] at hp
  have hr : (m:ℝ) < 2*10^306*t*(2*K)^14 := by
    exact hp.trans_eq (by ring)
  exact_mod_cast hr

/-- A gain of sixteen in j at most doubles the degree-fourteen factor. -/
private theorem step (j w : ℕ) (hj : 1175 ≤ j) (hw : w ≤ j+16) :
    (2*(w+1))^14 ≤ 2*(2*(j+1))^14 := by
  have h : 64*(2*(w+1)) ≤ 65*(2*(j+1)) := by omega
  have hpow := Nat.pow_le_pow_left h 14
  rw [Nat.mul_pow, Nat.mul_pow 65] at hpow
  apply Nat.le_of_mul_le_mul_left (c := 64^14) _ (Nat.pow_pos (by decide))
  rw [← Nat.mul_assoc (64^14) 2]
  exact hpow.trans (Nat.mul_le_mul_right _ (by decide +kernel))

set_option exponentiation.threshold 1175 in
private theorem base (j : ℕ) (hj : 1175 ≤ j) :
    2*10^306*(2*(j+1))^14 < 2^j := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction w with
  | zero => decide +kernel
  | succ w ih =>
    rw [← Nat.add_assoc, Nat.pow_succ 2 (1175+w), Nat.mul_comm (2^(1175+w))]
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (step (1175+w) (1175+w+1)
      (by omega) (by omega)))
    rw [Nat.mul_left_comm _ 2]
    exact Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 2)

/-- One more local minimum costs a factor of at most 2^15 outside
    the degree-fourteen factor, absorbed by increasing j by sixteen. -/
theorem exponential (t j : ℕ) (hj : 1175+16*t ≤ j) :
    2^(15*t)*(2*10^306*(2*(j+1))^14) < 2^j := by
  induction t generalizing j with
  | zero =>
    simpa only [Nat.mul_zero, Nat.pow_zero, Nat.one_mul] using base j (by omega)
  | succ t ih =>
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le (show 16 ≤ j by omega)
    have h := ih w (by omega)
    rw [Nat.mul_succ, Nat.pow_add, Nat.pow_add 2 16 w]
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (step w (16+w) (by omega) (by omega))))
    apply lt_of_eq_of_lt _ (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2^16))
    ring

/-- Strict upper bound on the number of odd inputs in a period with t minima. -/
def cap (t h : ℕ) : ℕ := (1175+16*t)*h

theorem bounded (m t K h : ℕ) (ht : 0 < t) (hh : 0 < h) (hh' : h ≤ 2^t-1)
    (hp : m < 2*10^306*t*(2*K)^14) (hs : 2^(K/h) ≤ m+1) : K < cap t h := by
  have ht' : t < 2^t := Nat.lt_two_pow_self
  have hh'' : h < 2^t := hh'.trans_lt (Nat.sub_lt (ht.trans ht') (by decide))
  unfold cap
  apply (Nat.div_lt_iff_lt_mul hh).mp
  by_contra! hj
  let j := K/h
  have hK : K ≤ 2^t*(j+1) :=
    (Nat.lt_mul_div_succ K hh).le.trans (Nat.mul_le_mul_right _ hh''.le)
  exact (Nat.lt_irrefl (2^j)) (calc
    2^j ≤ m+1 := hs
    _ ≤ 2*10^306*t*(2*K)^14 := hp
    _ ≤ 2*10^306*2^t*(2*(2^t*(j+1)))^14 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ ht'.le)
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hK) _)
    _ = 2^(15*t)*(2*10^306*(2*(j+1))^14) := by
      rw [Nat.mul_comm 15 t, Nat.pow_mul]
      ring
    _ < 2^j := exponential t j hj)

end ManyRise
