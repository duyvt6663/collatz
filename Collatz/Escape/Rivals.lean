import Collatz.Escape.Witness

/-!
# Selection among all arrivals through twice the current date

Use the least maximizing start at a fixed date and compare its score
with every rival duration. A later winner has won at every earlier date.
If the selected score is at least the reciprocal of a positive cutoff,
only starts through that cutoff need be checked.
-/

namespace Collatz.Escape
open Cycles Real

/-- The canonical winner at date n also wins against every other duration
through 2n, including the zero-step competitor when n is positive. -/
def competes (x n : ℕ) : Prop :=
  canon x n ∧ ∀ y m : ℕ, 0 < y → m ≤ 2*n → m ≠ n → T₁^[m] y = T₁^[n] x →
    score y m < score x n

/-- Continuing any rival by one step multiplies the two scores by the same
positive factor at the common destination. -/
theorem competes_anti {x n m : ℕ} (h : n ≤ m) (hc : competes x m) : competes x n := by
  induction m, h using Nat.le_induction with
  | base => exact hc
  | succ k _ ih =>
    apply ih
    refine ⟨canon_anti (Nat.le_succ k) hc.1, ?_⟩
    intro y j hy hj hn he
    have hs := hc.2 y (j+1) hy (by omega) (by omega)
      (by simp only [Function.iterate_succ_apply', he])
    rw [score, score, corr_succ, corr_succ, he, neg_add, neg_add, exp_add, exp_add,
      mul_div_right_comm, mul_div_right_comm, mul_lt_mul_iff_left₀ (exp_pos _)] at hs
    exact hs

/-- At a common endpoint the comparison can be made entirely with integers. -/
theorem rival_lt_iff {x y n m : ℕ} (hx : 0 < x) (hy : 0 < y)
    (e : T₁^[m] y = T₁^[n] x) :
    score y m < score x n ↔ 3^oddCount y m * 2^n < 3^oddCount x n * 2^m := by
  have hp : (0:ℝ) < T₁^[n] x := by exact_mod_cast iterate_T₁_pos hx n
  rw [score_eq hy, score_eq hx, e, div_lt_div_iff₀ (by positivity) (by positivity),
    ← mul_assoc, ← mul_assoc, mul_lt_mul_iff_left₀ hp]
  norm_cast

/-- The empty rival forces strict multiplier growth. -/
theorem competes_fast {x n : ℕ} (hx : 0 < x) (hc : competes x n) (hn : 0 < n) :
    2^n < 3^oddCount x n := by
  have hp := iterate_T₁_pos hx n
  simpa [oddCount] using (rival_lt_iff (n := n) (m := 0) hx hp rfl).mp
    (hc.2 _ 0 hp (Nat.zero_le _) hn.ne rfl)

/-- A canonical maximizer of the limiting score passes every finite comparison. -/
theorem strongest_competes {x n : ℕ} (hx : strongest x) (hc : canon x n) :
    competes x n :=
  ⟨hc, fun _ _ hy _ hn e => (rival_lt_iff hx.1 hy e).mpr (strongest_strict hx hy e hn)⟩

/-- A single comparison including both the date and the tie break. -/
theorem competes_iff {x n : ℕ} : competes x n ↔
    ∀ y m : ℕ, 0 < y → m ≤ 2*n → T₁^[m] y = T₁^[n] x →
      score y m < score x n ∨ (m = n ∧ score y m = score x n ∧ x ≤ y) := by
  constructor
  · intro hc y m hy hm he
    by_cases h : m = n
    · subst m
      exact (hc.1 y hy he).imp_right fun e => ⟨rfl,e⟩
    · exact Or.inl (hc.2 y m hy hm h he)
  · intro hc
    refine ⟨fun y hy he => ?_, fun y m hy hm hn he => ?_⟩
    · exact (hc y n hy (by omega) he).imp_right fun e => e.2
    · exact (hc y m hy hm he).resolve_right fun h => hn h.1

/-- Checking starts through B suffices whenever the candidate score reaches 1/B. -/
theorem competes_iff_bounded {x n B : ℕ} (hB : 0 < B)
    (hs : 1 / (B:ℝ) ≤ score x n) :
    competes x n ↔ ∀ y m : ℕ, 0 < y → y ≤ B → m ≤ 2*n → T₁^[m] y = T₁^[n] x →
      score y m < score x n ∨ (m = n ∧ score y m = score x n ∧ x ≤ y) := by
  rw [competes_iff]
  constructor
  · exact fun h y m hy _ => h y m hy
  · intro h y m hy hm he
    rcases le_or_gt y B with hle | hgt
    · exact h y m hy hle hm he
    · exact Or.inl ((score_bound y m).trans_lt
        ((one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast hgt)).trans_le hs))

end Collatz.Escape
