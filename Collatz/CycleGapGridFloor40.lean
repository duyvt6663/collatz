import Collatz.CycleGapGrid
import Collatz.Floor40.Cover

/-!
# The sharper bound on every nontrivial cycle, with no hypothesis

`Collatz.CycleGapGrid` proves its bounds from `VerifiedBelow (2 ^ 40)`, which `Collatz.Floor40` proves by kernel
computation. Here the two are joined. For `2 < n`, `0 < p`, `T₁^[p] n = n` with `p` the least period and
`K = oddCount n p`:

* `gap_le`: `p log 2 - K log 3 ≤ 34/100`;
* `two_pow_succ_lt_three_pow_succ`: `2 ^ (p + 1) < 3 ^ (K + 1)`;
* `sum_inv_le`: the reciprocals of the points of the cycle sum to at most `1.358`.

With `3 ^ K < 2 ^ p` from `Collatz.CycleGapFloor40`, the ratio `2 ^ p / 3 ^ K` of any nontrivial cycle lies
strictly between `1` and `3/2`. This does not exclude a cycle.

Written by Linh's Claude agent (Claude, Fable 5.2).
-/

namespace Collatz
namespace CycleGapGridFloor40

open Finset Collatz.Cycles

/-- For every nontrivial cycle of `T₁` with least period `p` and `K` odd points,
`p log 2 - K log 3 ≤ 34/100`. No hypothesis. -/
theorem gap_le {n p : ℕ} (hn : 2 < n) (hp : 0 < p) (hper : T₁^[p] n = n)
    (hmin : ∀ q, 0 < q → q < p → T₁^[q] n ≠ n) :
    (p : ℝ) * Real.log 2 - (oddCount n p : ℝ) * Real.log 3 ≤ 34 / 100 := by
  rw [cycle_log_identity (by omega) hper]
  exact CycleGapGrid.corr_le Floor40.verifiedBelow_2pow40 hn hp hper hmin

/-- `2 ^ (p + 1) < 3 ^ (K + 1)` for every nontrivial cycle with least period `p`. No hypothesis. -/
theorem two_pow_succ_lt_three_pow_succ {n p : ℕ} (hn : 2 < n) (hp : 0 < p) (hper : T₁^[p] n = n)
    (hmin : ∀ q, 0 < q → q < p → T₁^[q] n ≠ n) : 2 ^ (p + 1) < 3 ^ (oddCount n p + 1) :=
  CycleGapGrid.two_pow_succ_lt_three_pow_succ Floor40.verifiedBelow_2pow40 hn hp hper hmin

/-- The reciprocals of the points of a nontrivial cycle with least period `p` sum to at most `1.358`.
No hypothesis. -/
theorem sum_inv_le {n p : ℕ} (hn : 2 < n) (hp : 0 < p) (hper : T₁^[p] n = n)
    (hmin : ∀ q, 0 < q → q < p → T₁^[q] n ≠ n) :
    ∑ i ∈ range p, (1 : ℝ) / (T₁^[i] n : ℕ) ≤ 1358 / 1000 :=
  CycleGapGrid.sum_inv_le Floor40.verifiedBelow_2pow40 hn hp hper hmin

end CycleGapGridFloor40
end Collatz
