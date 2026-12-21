import Relaunch.Landings

/-! Finite algebra for Smoothing.md. The merger packets and the analytic
estimates that supply the hypotheses are written arguments. -/
namespace Collatz.RestartStudy.Packet

/-- Small rounding errors in two consecutive approximations imply an exact step. -/
theorem neighbor_round {x y : ℝ} {u v a : ℕ}
    (ax : (a : ℝ)*y = 3*x) (small : a ≤ 4)
    (hx : |(u : ℝ) - x| < 2/25) (hy : |(v : ℝ) - y| < 2/25) :
    a*v = 3*u := by
  obtain ⟨p,q⟩ := abs_lt.mp hx
  obtain ⟨r,s⟩ := abs_lt.mp hy
  have h : (a : ℝ) ≤ 4 := by exact_mod_cast small
  have lo := mul_le_mul_of_nonneg_left r.le (Nat.cast_nonneg (α := ℝ) a)
  have hi := mul_le_mul_of_nonneg_left s.le (Nat.cast_nonneg (α := ℝ) a)
  have h1 : a*v < 3*u+1 := by
    have e : (a : ℝ)*v < 3*u+1 := by linarith
    exact_mod_cast e
  have h2 : 3*u < a*v+1 := by
    have e : 3*(u : ℝ) < a*v+1 := by linarith
    exact_mod_cast e
  omega

/-- A chain of exact steps forces a large power of two in its first term. -/
theorem neighbor_chain (t u : ℕ → ℕ) (n : ℕ)
    (step : ∀ i < n, 2^(t (i+1))*u (i+1) = 3*(2^(t i)*u i)) :
    2^(t n - t 0) ∣ u 0 := by
  have h : 2^(t n)*u n = 3^n*(2^(t 0)*u 0) := by
    induction n with
    | zero => simp
    | succ i ih =>
      rw [step i (by omega), ih (fun j hj => step j (by omega)), pow_succ', mul_assoc]
  by_cases ht : t 0 ≤ t n
  · have hd : 2^(t n - t 0) ∣ 3^n*u 0 := by
      refine ⟨u n, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^(t 0) by positivity)
      rw [← mul_assoc _ (2 ^ _), ← pow_add, Nat.add_sub_of_le ht, h]
      ring
    exact ((show Nat.Coprime 2 3 by decide).pow_left _ |>.pow_right _).dvd_of_dvd_mul_left hd
  · simp [Nat.sub_eq_zero_of_le (by omega : t n ≤ t 0)]

/-- At a level where each surviving cut is charged to erased intervals,
the sum of the two quantities contracts on passage to the next level. -/
theorem neighbor_contract {B W C Z r : ℝ}
    (cover : B ≤ 48 * W) (rate : r ≤ 1) (flow : Z = r*W + (B-C)) :
    C+Z ≤ (1-(1-r)/49)*(B+W) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr rate) (sub_nonneg.mpr cover)]

theorem neighbor_decay (B W : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) (rate : r ≤ 1)
    (cover : ∀ i, B i ≤ 48 * W i)
    (flow : ∀ i, W (i+1) = r*W i + (B i-B (i+1))) (n : ℕ) :
    B n + W n ≤ (1-(1-r)/49)^n * (B 0 + W 0) := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    exact (neighbor_contract (cover i) rate (flow i)).trans
      (mul_le_mul_of_nonneg_left ih (by linarith))

/-- Large increases alone account for nearly half of total variation,
allowing for the net endpoint change and the small increments. -/
theorem neighbor_signed {gain loss small large : ℝ}
    (net : loss - gain ≤ 1) (split : gain ≤ small + large) :
    (gain+loss-1)/2 - small ≤ large := by
  linarith

end Collatz.RestartStudy.Packet
