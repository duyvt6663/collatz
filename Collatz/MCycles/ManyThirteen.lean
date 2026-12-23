import Collatz.MCycles.ManyBounds
import Collatz.MCycles.ManyFar
import Collatz.MCycles.ManyNear

/-! An application of the arbitrary-count theorem. No global numerical
    verification input is used. -/
namespace ManyRise
open Collatz

theorem H_mono : Monotone H := by
  apply monotone_nat_of_le_succ
  intro t
  unfold H
  rw [J]
  omega

theorem cap_mono : Monotone oddCap := by
  intro t u htu
  unfold oddCap cap
  exact Nat.mul_le_mul (by omega) (H_mono htu)

/-- The exact finite comparison and one rational approximation together
    eliminate the entire permitted range, including the boundary at 20000. -/
theorem at_least_fourteen {t m K D : ℕ} (b : Constraints t m K D) : 14 ≤ t := by
  by_contra! h
  have ht : t ≤ 13 := by omega
  have hk : 0 < K := b.positive.trans_le b.rises
  have hlim : K < 943206 :=
    b.odd.trans_le ((cap_mono ht).trans (by decide +kernel : oddCap 13 ≤ 943206))
  have hh : H t ≤ 682 :=
    (H_mono ht).trans (by decide +kernel : H 13 ≤ 682)
  have hmin : 2^(K/682) ≤ m+1 :=
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left hh (H_pos b.positive))).trans b.size
  by_cases hs : K < 20000
  · have lo := near K D m hk hs b.gt b.large hmin
    have hi := b.gap.trans_le (Nat.mul_le_mul_right _ ht)
    exact (not_lt_of_ge lo) hi
  · have lo := far_plus K D hk (by omega) b.logpos
    have big : 2^29 ≤ m+1 :=
      (Nat.pow_le_pow_right (by decide) (by omega : 29 ≤ K/682)).trans hmin
    have hm : (208000000:ℝ) ≤ m := by
      exact_mod_cast (show 208000000 ≤ m by norm_num at big; omega)
    have ht' : (t:ℝ) ≤ 13 := by exact_mod_cast ht
    have hi := b.logupper.trans_le (div_le_div₀ (by norm_num) ht' (by norm_num) hm)
    exact (not_lt_of_ge (by norm_num : (13:ℝ)/208000000 ≤ 1/16000000)) (lo.trans hi)

theorem up_to_thirteen : NoMCyclesUpTo 13 := by
  intro t ht x hx hc
  obtain ⟨_,_,_,b,_⟩ := cycle_bounds hx hc
  have := at_least_fourteen b
  omega

/-- Even a nonprimitive closed walk of at most thirteen legs starting at
    its least minimum necessarily starts at 1. -/
theorem small_closed {m t K D : ℕ} (c : Chain m t m m K D)
    (ht : 0 < t) (hu : t ≤ 13) : m = 1 := by
  by_contra he
  have := at_least_fourteen (constrain c ht he)
  omega

end ManyRise
