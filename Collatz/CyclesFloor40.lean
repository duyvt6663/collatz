import Collatz.Cycles
import Collatz.Floor40.Cover

/-!
# Eliahou's bound on the period of a nontrivial cycle, with no hypothesis

`Collatz.Cycles` bounds the period of a nontrivial cycle of `T₁` from a verified range, and its theorems start
from ranges of `2 ^ 71` and more, which Lean does not prove. `Collatz.Floor40` proves `VerifiedBelow (2 ^ 40)`
by kernel computation. Here the bracket argument of `Collatz.Cycles` is run at `2 ^ 40`. For `2 < n`,
`0 < p` and `T₁^[p] n = n`, with `K = oddCount n p`:

* `period_ge`: `17087915 ≤ p`;
* `oddCount_ge`: `10781274 ≤ K`.

This is the lower bound of S. Eliahou, *The 3x+1 problem: new lower bounds on nontrivial cycle lengths*,
Discrete Math. 118 (1993), Theorem 1.1, whose range was also `2 ^ 40`. The bracket is
`16785921/10590737 < log₂ 3 < 301994/190537`. By `Collatz.Cycles.bracket_dichotomy`, a cycle either has
`p / K = 301994/190537` or has at least `10590737 + 190537` odd steps and period at least
`16785921 + 301994`. The ratio `301994/190537` is excluded, because a cycle on it would have a point below
`0.8955 · 2 ^ 40`.

Earlier Lean formalizations of this bound outside the project are listed in
`experiments/lean-cycles/PRIOR-ART.md`. What is new here is only that the library now has a period bound
with no hypothesis. It does not exclude a cycle.

Written by Linh's Claude agent (Claude, Fable 5.2).
-/

namespace Collatz
namespace CyclesFloor40

open Collatz.Cycles

/-- `16785921/10590737 < log₂ 3`. -/
lemma cert_left : (16785921 : ℝ) * Real.log 2 < 10590737 * Real.log 3 := by
  linarith [log_two_lt, log_three_gt]

/-- Below `10590737 + 190537` odd steps, the window at `2 ^ 40` leaves only the ratio `301994/190537`. -/
lemma cert_gap : (190537 : ℝ) * (10590737 + 190537) <
    3 * 2 ^ 40 * ((301994 * (10590737 + 190537) + 1) * Real.log 2 -
      190537 * (10590737 + 190537) * Real.log 3) := by
  linarith [log_two_gt, log_three_lt]

/-- `(16785921 + 301994 - 1)/(10590737 + 190537) < log₂ 3`. -/
lemma cert_far : ((16785921 : ℝ) + 301994 - 1) * Real.log 2 <
    (10590737 + 190537) * Real.log 3 := by
  linarith [log_two_lt, log_three_gt]

/-- At `2 ^ 40` the ratio `301994/190537` itself is excluded (its budget is `0.8955 · 2 ^ 40`). -/
lemma cert_excl : (190537 : ℝ) ≤
    3 * 2 ^ 40 * (301994 * Real.log 2 - 190537 * Real.log 3) := by
  linarith [log_two_gt, log_three_lt]

/-- From `VerifiedBelow (2 ^ 40)`: a nontrivial cycle has period at least 17,087,915 and at least
10,781,274 odd points. `p` is any period, not only the least. -/
theorem period_ge_of_verified_2pow40 (hV : VerifiedBelow (2 ^ 40)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) :
    17087915 ≤ p ∧ 10781274 ≤ oddCount n p := by
  obtain ⟨hK, hpos, hlt⟩ := cycle_window (by norm_num) hV hn hp hper
  rcases bracket_dichotomy (a := 16785921) (b := 10590737) (p := 301994)
      (q := 190537) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by exact_mod_cast cert_left) (by exact_mod_cast cert_gap)
      (by exact_mod_cast cert_far) hK hpos hlt with ⟨t, ht, hL, hKt, -⟩ | ⟨hKge, hLge⟩
  · exact (not_exact_ratio hL hKt (by exact_mod_cast cert_excl) hlt).elim
  · constructor <;> omega

/-- **Eliahou's bound, with no hypothesis.** Every nontrivial cycle of `T₁` has period at least
17,087,915. -/
theorem period_ge {n p : ℕ} (hn : 2 < n) (hp : 0 < p) (hper : T₁^[p] n = n) : 17087915 ≤ p :=
  (period_ge_of_verified_2pow40 Floor40.verifiedBelow_2pow40 hn hp hper).1

/-- Every nontrivial cycle of `T₁` has at least 10,781,274 odd points. No hypothesis. -/
theorem oddCount_ge {n p : ℕ} (hn : 2 < n) (hp : 0 < p) (hper : T₁^[p] n = n) :
    10781274 ≤ oddCount n p :=
  (period_ge_of_verified_2pow40 Floor40.verifiedBelow_2pow40 hn hp hper).2

end CyclesFloor40
end Collatz
