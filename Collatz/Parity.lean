import Collatz.Statements
import Mathlib.Algebra.Order.Ring.Star

/-!
# Terras' parity-vector lemma

The shortcut Collatz map `T₁` is the project's Terras map from `Collatz.Statements`.
For an integer `n`, its first `k` parity bits are the residues modulo `2` of
`n, T₁ n, …, T₁^[k-1] n`.  Terras' parity-vector lemma says that these bits
depend only on `n mod 2^k`.

This file states the lemma and proves it.  The proof is elementary: congruence
modulo a power of two is preserved by `T₁` after the exponent drops by one.
-/

namespace Collatz

/-- The first `k` parity bits of the `T₁`-orbit of `n`. -/
def parityVector (n k : ℕ) : Fin k → ℕ :=
  fun i => T₁^[(i : ℕ)] n % 2

/-- One step of `T₁` loses one power of two from a congruence: if `x ≡ y`
modulo `2^(s+1)`, then `T₁ x ≡ T₁ y` modulo `2^s`. -/
lemma T₁_modEq_of_modEq_pow_succ {s x y : ℕ}
    (h : x ≡ y [MOD 2 ^ (s + 1)]) :
    T₁ x ≡ T₁ y [MOD 2 ^ s] := by
  have hpar : x % 2 = y % 2 := by
    exact Nat.ModEq.of_dvd (by exact dvd_pow_self 2 (Nat.succ_ne_zero s)) h
  by_cases hx : x % 2 = 0
  · have hy : y % 2 = 0 := by omega
    have hx2 : 2 ∣ x := Nat.dvd_iff_mod_eq_zero.mpr hx
    have hy2 : 2 ∣ y := Nat.dvd_iff_mod_eq_zero.mpr hy
    have h' : 2 * (x / 2) ≡ 2 * (y / 2) [MOD 2 ^ (s + 1)] := by
      simpa [Nat.mul_div_cancel' hx2, Nat.mul_div_cancel' hy2] using h
    have hc := Nat.ModEq.cancel_left_div_gcd (m := 2 ^ (s + 1)) (c := 2)
      (by positivity) h'
    simpa [T₁, hx, hy, Nat.pow_succ] using hc
  · have hy : y % 2 ≠ 0 := by omega
    have hx1 : x % 2 = 1 := by omega
    have hy1 : y % 2 = 1 := by omega
    have hx2 : 2 ∣ 3 * x + 1 := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      omega
    have hy2 : 2 ∣ 3 * y + 1 := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      omega
    have hlin : 3 * x + 1 ≡ 3 * y + 1 [MOD 2 ^ (s + 1)] := by
      exact (h.mul_left 3).add_right 1
    have h' : 2 * ((3 * x + 1) / 2) ≡ 2 * ((3 * y + 1) / 2) [MOD 2 ^ (s + 1)] := by
      simpa [Nat.mul_div_cancel' hx2, Nat.mul_div_cancel' hy2] using hlin
    have hc := Nat.ModEq.cancel_left_div_gcd (m := 2 ^ (s + 1)) (c := 2)
      (by positivity) h'
    simpa [T₁, hx, hy, Nat.pow_succ] using hc

/-- The `i`-th iterate of `T₁` preserves congruence modulo `2^(r-i)`, for
`i ≤ r`. -/
lemma iterate_T₁_modEq {r x y : ℕ} (h : x ≡ y [MOD 2 ^ r]) :
    ∀ i ≤ r, T₁^[i] x ≡ T₁^[i] y [MOD 2 ^ (r - i)] := by
  induction r generalizing x y with
  | zero =>
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      simpa using h
  | succ r ih =>
      intro i hi
      cases i with
      | zero => simpa using h
      | succ j =>
          have hj : j ≤ r := by omega
          have hstep : T₁ x ≡ T₁ y [MOD 2 ^ r] :=
            T₁_modEq_of_modEq_pow_succ h
          have hind := ih hstep j hj
          simpa [Function.iterate_succ_apply] using hind

/-- **Terras' parity-vector lemma.**  The first `k` parities of the
`T₁`-orbit depend only on the residue class of `n` modulo `2^k`. -/
theorem parityVector_eq_of_modEq {k n m : ℕ}
    (h : n ≡ m [MOD 2 ^ k]) :
    parityVector n k = parityVector m k := by
  funext i
  have hi : (i : ℕ) ≤ k := i.isLt.le
  have hiter := iterate_T₁_modEq h (i : ℕ) hi
  have hpos : 0 < k - (i : ℕ) := Nat.sub_pos_of_lt i.isLt
  have hdvd : 2 ∣ 2 ^ (k - (i : ℕ)) :=
    dvd_pow_self 2 (Nat.ne_of_gt hpos)
  change T₁^[(i : ℕ)] n % 2 = T₁^[(i : ℕ)] m % 2
  exact Nat.ModEq.of_dvd hdvd hiter

#check parityVector
#check parityVector_eq_of_modEq
#print axioms parityVector_eq_of_modEq

end Collatz
