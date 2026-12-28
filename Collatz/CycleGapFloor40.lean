import Collatz.CycleGap
import Collatz.Floor40.Cover

/-!
# The bound on every nontrivial cycle, with no hypothesis

`Collatz.CycleGap` proves its bounds from `VerifiedBelow (2 ^ 40)`, which `Collatz.Floor40` proves by kernel
computation. Here the two are joined. For `2 < n`, `0 < p`, `T₁^[p] n = n` with `p` the least period and
`K = oddCount n p`:

* `gap_le`: `p log 2 - K log 3 ≤ 853/1000`;
* `three_pow_lt_two_pow` and `two_pow_lt_three_pow_succ`: `3 ^ K < 2 ^ p < 3 ^ (K + 1)`;
* `oddCount_eq_log`: `K = Nat.log 3 (2 ^ p)`.

This does not exclude a cycle. It says that the number of odd steps of any nontrivial cycle is fixed by its
length.

Written by Linh's Claude agent (Claude, Fable 5.2).
-/

namespace Collatz
namespace CycleGapFloor40

open Collatz.Cycles

/-- For every nontrivial cycle of `T₁` with least period `p` and `K` odd points,
`p log 2 - K log 3 ≤ 853/1000`. No hypothesis. -/
theorem gap_le {n p : ℕ} (hn : 2 < n) (hp : 0 < p) (hper : T₁^[p] n = n)
    (hmin : ∀ q, 0 < q → q < p → T₁^[q] n ≠ n) :
    (p : ℝ) * Real.log 2 - (oddCount n p : ℝ) * Real.log 3 ≤ 853 / 1000 := by
  rw [cycle_log_identity (by omega) hper]
  exact CycleGap.corr_le Floor40.verifiedBelow_2pow40 hn hp hper hmin

/-- `3 ^ K < 2 ^ p` for every nontrivial cycle. No hypothesis. -/
theorem three_pow_lt_two_pow {n p : ℕ} (hn : 2 < n) (hp : 0 < p) (hper : T₁^[p] n = n) :
    3 ^ oddCount n p < 2 ^ p :=
  CycleGap.three_pow_lt_two_pow Floor40.verifiedBelow_2pow40 hn hp hper

/-- `2 ^ p < 3 ^ (K + 1)` for every nontrivial cycle with least period `p`. No hypothesis. -/
theorem two_pow_lt_three_pow_succ {n p : ℕ} (hn : 2 < n) (hp : 0 < p) (hper : T₁^[p] n = n)
    (hmin : ∀ q, 0 < q → q < p → T₁^[q] n ≠ n) : 2 ^ p < 3 ^ (oddCount n p + 1) :=
  CycleGap.two_pow_lt_three_pow_succ Floor40.verifiedBelow_2pow40 hn hp hper hmin

/-- The number of odd points of a nontrivial cycle with least period `p` is the integer part of
`p log 2 / log 3`. No hypothesis. -/
theorem oddCount_eq_log {n p : ℕ} (hn : 2 < n) (hp : 0 < p) (hper : T₁^[p] n = n)
    (hmin : ∀ q, 0 < q → q < p → T₁^[q] n ≠ n) : oddCount n p = Nat.log 3 (2 ^ p) :=
  CycleGap.oddCount_eq_log Floor40.verifiedBelow_2pow40 hn hp hper hmin

end CycleGapFloor40
end Collatz
