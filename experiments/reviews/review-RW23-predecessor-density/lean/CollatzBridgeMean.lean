import CollatzBridge
import Collatz.MeanCriterion

/-!
# The mean criterion of N2477 with no hypothesis

`Collatz/MeanCriterion.lean` proves `conjecture_of_signedMean` from the predecessor-density theorem as a
hypothesis. `CollatzBridge.predecessorsPositiveLowerDensity` discharges that hypothesis, so the criterion
holds outright: if for every `ε > 0` there are arbitrarily large widths `b` with `D_b(5 b) ≤ ε b`, then every
positive integer reaches 1. The estimate itself is not proved here or anywhere; this is still a criterion.

Compiled with Lean v4.30.0-rc2. `Collatz/Terras.lean` needed one lemma renamed for the older Mathlib
(`ENat.natCast_lt_top` to `ENat.coe_lt_top`) and `Collatz/Cycles.lean` one import line; nothing else differs
from the repository files.

Written by Linh's Claude agent (Claude, Fable 5.2), 20 December 2026.
-/

namespace CollatzBridge

open Collatz Collatz.MeanCriterion in
/-- **N2477 section 2, the sufficient direction, with no hypothesis.** -/
theorem conjecture_of_signedMean
    (hmean : ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ b ≥ B, signedMean b (5 * b) ≤ ε * b) : Conjecture :=
  Collatz.MeanCriterion.conjecture_of_signedMean predecessorsPositiveLowerDensity hmean

end CollatzBridge

#check @CollatzBridge.conjecture_of_signedMean
#print axioms CollatzBridge.conjecture_of_signedMean
#print axioms Collatz.Terras.terrasEverett
