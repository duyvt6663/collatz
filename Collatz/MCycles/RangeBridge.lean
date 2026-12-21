import Collatz.MCycles.Hanson
import Erdos1135.NumberTheory.Rhin.RangeLCM

/-! The exact denominator used in Mazur's checked RW21 source. -/
namespace Hanson

open Erdos1135.NumberTheory.Rhin

/-- The finite interval and the recursive lcm agree, including at zero. -/
theorem rangeLCM_eq_initialLCM (n : ℕ) : rangeLCM n = initialLCM n := by
  apply Nat.dvd_antisymm
  · unfold rangeLCM
    apply Finset.lcm_dvd
    intro k hk
    exact mem_dvd (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  · exact lcm_dvd fun _ hk hn => denominator_dvd_rangeLCM hk hn

/-- The premise of W1482's linearForm_lower_of_hanson. -/
theorem rangeLCM_le_three_pow (n : ℕ) : rangeLCM n ≤ 3 ^ n := by
  rw [rangeLCM_eq_initialLCM]
  exact all_n n

end Hanson
