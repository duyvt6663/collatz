import Collatz.RiseCapsStaticR3

/-!
# Sub-rectangles from bands of the second fall exponent

`ValidSubRect3 ... D_lo D_cap D_many ...` speaks of every start whose second fall exponent lies in
a range. Two adjacent ranges give their union.

This lets the stored entries of one table be divided among several tables by their value of `d`.
The kernel's lookup walks at most 1,024 entries of a bin (`survRun`, `survContains`), and one
table can need more than that in one bin: for a single `s` the right side can have the same key
for thousands of consecutive `d`.
-/

namespace Collatz.RiseCapsStaticR3

open Collatz Collatz.RiseCaps

/-- A sub-rectangle for the second fall exponent from `D_lo` on follows from the one up to `D_mid`
and the one from `D_mid + 1` on. -/
theorem ValidSubRect3.joinD {N B L_lo L_cap : ℕ} {L_many : Bool} {D_lo D_mid D_cap : ℕ}
    {D_many : Bool} {T G A_lo A_hi A_step K_step s_lo s_hi s_step : ℕ}
    (h1 : ValidSubRect3 N B L_lo L_cap L_many D_lo D_mid false T G A_lo A_hi A_step K_step
      s_lo s_hi s_step)
    (h2 : ValidSubRect3 N B L_lo L_cap L_many (D_mid + 1) D_cap D_many T G A_lo A_hi A_step K_step
      s_lo s_hi s_step) :
    ValidSubRect3 N B L_lo L_cap L_many D_lo D_cap D_many T G A_lo A_hi A_step K_step
      s_lo s_hi s_step := by
  intro n t_sh ho hN hal hsB hsl hL hD ht1 ht2 A S' hAlo hAhi hAmod hslo hshi hsmod
  by_cases hm : fallExp (riseStep n).2 ≤ D_mid
  · exact h1 n t_sh ho hN hal hsB hsl hL ⟨hD.1, Or.inr hm⟩ ht1 ht2 hAlo hAhi hAmod hslo hshi hsmod
  · exact h2 n t_sh ho hN hal hsB hsl hL ⟨by omega, hD.2⟩ ht1 ht2 hAlo hAhi hAmod hslo hshi hsmod

end Collatz.RiseCapsStaticR3
