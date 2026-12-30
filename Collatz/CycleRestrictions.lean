import Collatz.CyclesFloor40
import Collatz.CycleGapFloor40
import Collatz.CycleGapGridFloor40
import Collatz.MCycles.Through88
import Collatz.WindowCeilingRefined

/-!
# What the library proves about every nontrivial cycle, as one statement

The project map records three claims that rest on theorems of this library:

* **C53**: every cycle of the shortcut map other than `1 → 2 → 1` has least period at least 17,087,915, at
  least 86 strict local minima, and `3 ^ K < 2 ^ p`, `2 ^ (p + 1) < 3 ^ (K + 1)` for its number `K` of odd
  points and its least period `p`;
* **C54** (open): no cycle has all these properties;
* **C65**: every positive integer up to `2 ^ 40` reaches 1.

Here each of them is one Lean statement.

* `restrictions` is C53, with 89 local minima in place of 86, since the library excludes cycles through 88
  (`Collatz.MCycles.noMCyclesUpTo_88`). `restrictions_minimalPeriod` is the same statement with the least
  period named by `Function.minimalPeriod`.
* `NoSurvivor M` is the statement of C54 with `M` local minima. It is open. `noSurvivor_iff` shows that for
  every `M ≤ 89` it is equivalent to `Collatz.NoNontrivialCycles`. So the reduction of "no nontrivial cycles"
  to C53 and C54 is correct, and C54 is exactly as strong as that claim.
* `reachesOne_of_le_two_pow_40` is C65, and `verifiedBelow_two_pow_40_succ` states it as a verified range.

Nothing here is new mathematics, and no cycle is excluded. The bounds are those of `Collatz.CyclesFloor40`,
`Collatz.CycleGapFloor40`, `Collatz.CycleGapGridFloor40` and `Collatz.MCycles.Through88`. The passage from a
cycle of `T` to a cycle of `T₁` is `Collatz.WindowCeilingRefined.extract_T₁_cycle_of_T_cycle`.

Written by Linh's Claude agent (Claude, Fable 5.2).
-/

namespace Collatz
namespace CycleRestrictions

open Collatz.Cycles

/-! ## Local minima and least periods -/

/-- The number of `i < p` for which `T₁^[i + 1] n` is a strict local minimum of the orbit of `n`. When `p`
is the least period of `n`, each point of the cycle is counted once. This is the count in
`Collatz.IsMCycle`. -/
def localMinima (n p : ℕ) : ℕ :=
  ((Finset.range p).filter fun i =>
    T₁^[i + 1] n < T₁^[i] n ∧ T₁^[i + 1] n < T₁^[i + 2] n).card

/-- The points of a least period are distinct, as a list. -/
lemma nodup_of_minimal {n p : ℕ} (hper : T₁^[p] n = n)
    (hmin : ∀ q, 0 < q → q < p → T₁^[q] n ≠ n) :
    ((List.range p).map (T₁^[·] n)).Nodup := by
  have hinj := CycleGap.iterate_injOn_of_minimal hper hmin
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj hij
  exact hinj (by simpa using hi) (by simpa using hj) hij

/-- With its least period `p`, the orbit of `n` is an `m`-cycle for `m = localMinima n p`. -/
lemma isMCycle_localMinima {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (hper : T₁^[p] n = n)
    (hmin : ∀ q, 0 < q → q < p → T₁^[q] n ≠ n) : IsMCycle (localMinima n p) n :=
  ⟨hn, p, hp, hper, nodup_of_minimal hper hmin, rfl⟩

/-- A periodic point of `T₁` has a least period. -/
lemma exists_minimal {n p : ℕ} (hp : 0 < p) (hper : T₁^[p] n = n) :
    ∃ q, 0 < q ∧ q ≤ p ∧ T₁^[q] n = n ∧ ∀ r, 0 < r → r < q → T₁^[r] n ≠ n := by
  classical
  have hex : ∃ q, 0 < q ∧ T₁^[q] n = n := ⟨p, hp, hper⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, Nat.find_min' hex ⟨hp, hper⟩,
    (Nat.find_spec hex).2, ?_⟩
  intro r hr hlt h
  exact Nat.find_min hex hlt ⟨hr, h⟩

/-! ## Claim C53 -/

/-- **Claim C53.** A cycle of `T₁` other than `1 → 2 → 1`, with least period `p` and `K = oddCount n p`
odd points, has `p ≥ 17087915`, at least 89 strict local minima, `3 ^ K < 2 ^ p` and
`2 ^ (p + 1) < 3 ^ (K + 1)`. No hypothesis. The points of these cycles are the periodic `n` with `2 < n`. -/
theorem restrictions {n p : ℕ} (hn : 2 < n) (hp : 0 < p) (hper : T₁^[p] n = n)
    (hmin : ∀ q, 0 < q → q < p → T₁^[q] n ≠ n) :
    17087915 ≤ p ∧ 89 ≤ localMinima n p ∧
      3 ^ oddCount n p < 2 ^ p ∧ 2 ^ (p + 1) < 3 ^ (oddCount n p + 1) := by
  refine ⟨CyclesFloor40.period_ge hn hp hper, ?_,
    CycleGapFloor40.three_pow_lt_two_pow hn hp hper,
    CycleGapGridFloor40.two_pow_succ_lt_three_pow_succ hn hp hper hmin⟩
  by_contra h
  exact MCycles.noMCyclesUpTo_88 _ (by omega) n hn
    (isMCycle_localMinima (by omega) hp hper hmin)

/-- **Claim C53**, with the least period named by `Function.minimalPeriod`. -/
theorem restrictions_minimalPeriod {n : ℕ} (hn : 2 < n) (hper : n ∈ Function.periodicPts T₁) :
    17087915 ≤ Function.minimalPeriod T₁ n ∧
      89 ≤ localMinima n (Function.minimalPeriod T₁ n) ∧
      3 ^ oddCount n (Function.minimalPeriod T₁ n) < 2 ^ Function.minimalPeriod T₁ n ∧
      2 ^ (Function.minimalPeriod T₁ n + 1) < 3 ^ (oddCount n (Function.minimalPeriod T₁ n) + 1) :=
  restrictions hn (Function.minimalPeriod_pos_of_mem_periodicPts hper)
    (Function.isPeriodicPt_minimalPeriod T₁ n)
    (fun _ hr hlt h => absurd (Function.IsPeriodicPt.minimalPeriod_le hr h) (Nat.not_le.mpr hlt))

/-! ## Claim C54 and the reduction of "no nontrivial cycles" -/

/-- **Claim C54 (open)**, with `M` local minima: no cycle of `T₁` has least period at least 17,087,915, at
least `M` strict local minima, and `3 ^ K < 2 ^ p`, `2 ^ (p + 1) < 3 ^ (K + 1)`. The map states it with
`M = 86`. The cycle `1 → 2 → 1` is covered by the statement and fails the first condition. -/
def NoSurvivor (M : ℕ) : Prop :=
  ∀ n p : ℕ, 0 < n → 0 < p → T₁^[p] n = n → (∀ q, 0 < q → q < p → T₁^[q] n ≠ n) →
    ¬ (17087915 ≤ p ∧ M ≤ localMinima n p ∧
      3 ^ oddCount n p < 2 ^ p ∧ 2 ^ (p + 1) < 3 ^ (oddCount n p + 1))

/-- `T₁` moves 2 between 1 and 2. -/
lemma iterate_two (k : ℕ) : T₁^[k] 2 = 1 ∨ T₁^[k] 2 = 2 := by
  induction k with
  | zero => exact Or.inr rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)

/-- 4 is not a periodic point of `T₁`. -/
lemma iterate_four_ne {p : ℕ} (hp : 0 < p) : T₁^[p] 4 ≠ 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  rw [Function.iterate_succ_apply, show T₁ 4 = 2 by decide]
  rcases iterate_two k with h | h <;> rw [h] <;> decide

/-- **The reduction of claim C19 to C53 and C54.** For every `M ≤ 89`, claim C54 with `M` local minima is
equivalent to `NoNontrivialCycles`. From left to right this uses `restrictions`; from right to left the
conditions of C54 are not used, except that the least period is more than 2. -/
theorem noSurvivor_iff {M : ℕ} (hM : M ≤ 89) : NoSurvivor M ↔ NoNontrivialCycles := by
  constructor
  · intro h n k hn0 hk hper
    by_contra hnt
    obtain ⟨m, p, hm, hp, -, hper₁⟩ :=
      WindowCeilingRefined.extract_T₁_cycle_of_T_cycle hn0 hk hper hnt
    obtain ⟨q, hq, -, hperq, hmin⟩ := exists_minimal hp hper₁
    obtain ⟨h1, h2, h3, h4⟩ := restrictions hm hq hperq hmin
    exact h m q (by omega) hq hperq hmin ⟨h1, by omega, h3, h4⟩
  · intro h n p hn0 hp hper hmin hres
    obtain ⟨hlen, -, -, -⟩ := hres
    obtain ⟨j, hj, hTj⟩ := exists_iterate_T_eq_iterate_T₁ p n
    rcases h n j hn0 (by omega) (by rw [hTj, hper]) with rfl | rfl | rfl
    · exact hmin 2 (by norm_num) (by omega) (by decide)
    · exact hmin 2 (by norm_num) (by omega) (by decide)
    · exact iterate_four_ne hp hper

/-- Claim C54 as the map states it, with 86 local minima, is equivalent to `NoNontrivialCycles`. -/
theorem noSurvivor_86_iff : NoSurvivor 86 ↔ NoNontrivialCycles :=
  noSurvivor_iff (by norm_num)

/-! ## Claim C65 -/

/-- `T` halves an even number. -/
lemma T_two_mul (m : ℕ) : T (2 * m) = m := by
  unfold T
  rw [if_pos (Nat.mul_mod_right 2 m), Nat.mul_div_cancel_left m (by norm_num)]

/-- `2 ^ k` reaches 1 in `k` steps of `T`. -/
lemma iterate_two_pow (k : ℕ) : T^[k] (2 ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, pow_succ', T_two_mul, ih]

/-- **Claim C65.** Every positive integer up to `2 ^ 40` reaches 1: below `2 ^ 40` by
`Collatz.Floor40.verifiedBelow_2pow40`, and `2 ^ 40` itself by halving. -/
theorem reachesOne_of_le_two_pow_40 {x : ℕ} (hx : 0 < x) (hle : x ≤ 2 ^ 40) : ReachesOne x := by
  rcases Nat.lt_or_eq_of_le hle with h | rfl
  · exact Floor40.verifiedBelow_2pow40 x hx h
  · exact ⟨40, iterate_two_pow 40⟩

/-- **Claim C65** as a verified range: the range of `Collatz.Floor40` with its endpoint. -/
theorem verifiedBelow_two_pow_40_succ : VerifiedBelow (2 ^ 40 + 1) :=
  fun _ hx h => reachesOne_of_le_two_pow_40 hx (Nat.lt_succ_iff.mp h)

end CycleRestrictions
end Collatz
