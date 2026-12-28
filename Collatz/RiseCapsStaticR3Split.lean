import Collatz.RiseCapsStaticR3

/-!
# Sub-rectangles from one residue at a time

`ValidSubRect3 ... A_lo A_hi A_step K_step ...` speaks of every first index `A` with
`(A - A_lo) % A_step < K_step`. It follows from the `K_step` statements of one residue each.

This lets a left-side certificate be checked one residue at a time. A block of `K_step` values in
one kernel evaluation keeps every intermediate number alive until the declaration ends, and for
the larger tables that is tens of gigabytes; the pieces need a `K_step`-th of it.
-/

namespace Collatz.RiseCapsStaticR3

open Collatz Collatz.RiseCaps

/-- A sub-rectangle whose first index runs over `K_step` consecutive residues modulo `A_step`
follows from the `K_step` sub-rectangles of one residue each. -/
theorem ValidSubRect3.of_residues {N B L_lo L_cap : ℕ} {L_many : Bool} {D_lo D_cap : ℕ}
    {D_many : Bool} {T G A_lo A_hi A_step K_step s_lo s_hi s_step : ℕ}
    (h : ∀ r, r < K_step →
      ValidSubRect3 N B L_lo L_cap L_many D_lo D_cap D_many T G (A_lo + r) A_hi A_step 1
        s_lo s_hi s_step) :
    ValidSubRect3 N B L_lo L_cap L_many D_lo D_cap D_many T G A_lo A_hi A_step K_step
      s_lo s_hi s_step := by
  intro n t_sh ho hN hal hsB hsl hL hD ht1 ht2 A S' hAlo hAhi hAmod hslo hshi hsmod
  have hdm := Nat.div_add_mod (A - A_lo) A_step
  refine h ((A - A_lo) % A_step) hAmod n t_sh ho hN hal hsB hsl hL hD ht1 ht2 ?_ hAhi ?_
    hslo hshi hsmod
  · show A_lo + (A - A_lo) % A_step ≤ A
    have : (A - A_lo) % A_step ≤ A - A_lo := Nat.mod_le _ _
    omega
  · show (A - (A_lo + (A - A_lo) % A_step)) % A_step < 1
    have h1 : A - (A_lo + (A - A_lo) % A_step) = A_step * ((A - A_lo) / A_step) := by omega
    rw [h1, Nat.mul_mod_right]
    exact Nat.zero_lt_one

end Collatz.RiseCapsStaticR3
