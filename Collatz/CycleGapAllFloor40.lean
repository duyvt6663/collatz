import Collatz.CycleGapAll
import Collatz.Floor40.Cover

/-!
# All nontrivial cycles together, with no hypothesis

`Collatz.CycleGapAll` proves its bounds from `VerifiedBelow (2 ^ 40)`, which `Collatz.Floor40` proves by kernel
computation. Here the two are joined. With `IsNontrivialPeriodic x` meaning that `x > 2` is a periodic point of
the shortcut map `T₁`:

* `tsum_inv_periodic_le`: the reciprocals of all such points form a convergent series
  (`summable_inv_periodic`) with sum at most `1.358`;
* `sum_inv_periodic_le`, `gap_sum_periodic_le`: the same for any finite set of them, and `34/100` for the
  terms `log (1 + 1 / (3 x))` over its odd members;
* `sum_corr_le`: the gaps `p log 2 - K log 3` of finitely many distinct nontrivial cycles sum to at most
  `34/100`.

This does not exclude a cycle and does not bound their number. It bounds what all nontrivial cycles can weigh
together.

Written by Linh's Claude agent (Claude, Fable 5.2).
-/

namespace Collatz
namespace CycleGapAllFloor40

open Finset Collatz.Cycles Collatz.CycleGap Collatz.CycleGapAll

/-- The reciprocals of any finite set of periodic points above `2` sum to at most `1.358`. No hypothesis. -/
theorem sum_inv_periodic_le {C : Finset ℕ} (hC : ∀ x ∈ C, IsNontrivialPeriodic x) :
    ∑ x ∈ C, (1 : ℝ) / x ≤ 1358 / 1000 :=
  CycleGapAll.sum_inv_periodic_le Floor40.verifiedBelow_2pow40 hC

/-- The terms `log (1 + 1 / (3 x))` over the odd members of any finite set of periodic points above `2` sum
to at most `34/100`. No hypothesis. -/
theorem gap_sum_periodic_le {C : Finset ℕ} (hC : ∀ x ∈ C, IsNontrivialPeriodic x) :
    ∑ x ∈ C, (if x % 2 = 1 then Real.log (1 + 1 / (3 * (x : ℝ))) else 0) ≤ 34 / 100 :=
  CycleGapAll.gap_sum_periodic_le Floor40.verifiedBelow_2pow40 hC

/-- The reciprocals of all periodic points above `2` form a convergent series. No hypothesis. -/
theorem summable_inv_periodic :
    Summable fun x : {x : ℕ // IsNontrivialPeriodic x} => (1 : ℝ) / (x : ℕ) :=
  CycleGapAll.summable_inv_periodic Floor40.verifiedBelow_2pow40

/-- **All nontrivial cycles at once.** The reciprocals of all periodic points above `2` sum to at most
`1.358`. No hypothesis. -/
theorem tsum_inv_periodic_le :
    ∑' x : {x : ℕ // IsNontrivialPeriodic x}, (1 : ℝ) / (x : ℕ) ≤ 1358 / 1000 :=
  CycleGapAll.tsum_inv_periodic_le Floor40.verifiedBelow_2pow40

/-- For finitely many nontrivial cycles, given by a point `n i` and the least period `p i` of each, no two
the same cycle, the gaps `p log 2 - K log 3` sum to at most `34/100`. No hypothesis. -/
theorem sum_corr_le {ι : Type*} (s : Finset ι) (n p : ι → ℕ)
    (hn : ∀ i ∈ s, 2 < n i) (hp : ∀ i ∈ s, 0 < p i) (hper : ∀ i ∈ s, T₁^[p i] (n i) = n i)
    (hmin : ∀ i ∈ s, ∀ q, 0 < q → q < p i → T₁^[q] (n i) ≠ n i)
    (hne : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ k, T₁^[k] (n i) ≠ n j) :
    ∑ i ∈ s, ((p i : ℝ) * Real.log 2 - (oddCount (n i) (p i) : ℝ) * Real.log 3) ≤ 34 / 100 := by
  have h := CycleGapAll.sum_corr_le Floor40.verifiedBelow_2pow40 s n p hn hp hper hmin hne
  refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) h
  exact cycle_log_identity (by have := hn i hi; omega) (hper i hi)

end CycleGapAllFloor40
end Collatz
