import Collatz.FourRise.DyadicSearch
import Collatz.FourRise.Generate

/-! Closed tests for all the windows below 2^10. -/
namespace Collatz.FourRise.Dyadic.Test
set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async false

noncomputable def top := fourData% 10 16 10 3
noncomputable def mid := { (fourData% 11 15 10 3) with inv := top.inv }
noncomputable def bot := { (fourData% 13 13 10 3) with inv := top.inv }

theorem allWindows : Cap 10 16 := by
  apply sound (P := 28) (k := 18) (u := top.get 28)
    (checkInv_sound (by decide +kernel)) (by decide) (by decide) (by decide)
  · apply front_sound
    exact Slice.of_interval (by decide +kernel)
  intro j hj
  have hj' : j < 3 := by
    by_contra! h
    have : (8:ℕ) ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide) (show 3 ≤ j from h)
    omega
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · exact checked_sound (t := top) (r := 8) (W := 1) (by decide) (by decide +kernel)
  · exact checked_sound (t := mid) (r := 7) (W := 2) (by decide) (by decide +kernel)
  · exact checked_sound (t := bot) (r := 5) (W := 4) (by decide) (by decide +kernel)

-- Removing every key or dropping an eligible ancestor must be detected.
example : checked { mid with present := 0 } 10 16 28 18 7 2 = false := by decide +kernel
-- 111, 167, 251 have totals 16, 15, 14 in the four rises respectively.
example : restore 10 15 1 251 = true := by decide +kernel
example : restore 10 15 2 251 = false := by decide +kernel

-- The maximizing 74-bit input 16375805296118719578111 shifts once
-- to a value above the original cutoff. Stopping there misses it.
example : restore 74 88 0 24563707944178079367167 = true := by decide +kernel
example : restore 74 88 1 24563707944178079367167 = false := by decide +kernel

end Collatz.FourRise.Dyadic.Test
