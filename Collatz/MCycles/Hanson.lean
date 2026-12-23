import Collatz.MCycles.Division
import Collatz.MCycles.Weight
import Collatz.MCycles.Size

/-! Hanson's lcm inequality. Only n < 2500 uses finite checking. -/
namespace Hanson

/-- The inequality for the lcm of all positive integers through n, including n=0. -/
theorem all_n (n : ℕ) : initialLCM n ≤ 3^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 2500
    · exact small n hsmall
    have hlarge : 2500 ≤ n := by omega
    have hr : rest n < n := by unfold rest; omega
    let P := choices n (n/2) (n/3) (n/7) (n/43)
    have hp : 0 < P := Nat.pos_of_ne_zero fun h =>
      (Nat.factorial_ne_zero n) (by rw [← factor_eq (parts n)]; exact mul_eq_zero_of_left h _)
    calc
      _ ≤ P * initialLCM (rest n) :=
        Nat.le_of_dvd (Nat.mul_pos hp (Hanson.lcm_pos _)) (recurrence n)
      _ ≤ 2^(n/2) * 3^(n/3) * 7^(n/7) * 43^(n/43) * 1806^(rest n) * 3^(rest n) :=
        Nat.mul_le_mul (weight _ _ _ _ _ _ (parts n)) (ih _ hr)
      _ ≤ 3^n := size_bound n hlarge

/-- This interface applies to any definition with the same least-multiple property. -/
theorem of_least (f : ℕ → ℕ)
    (least : ∀ n z, 0 < z → (∀ k, 0 < k → k ≤ n → k ∣ z) → f n ≤ z) :
    ∀ n, f n ≤ 3^n := fun n =>
  (least n (initialLCM n) (Hanson.lcm_pos n) (fun _ hk hn => mem_dvd hk hn)).trans (all_n n)

end Hanson
