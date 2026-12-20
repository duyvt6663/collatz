import Collatz.Escape.Atoms

/-!
# Exact total variation of all weights

Each start enters the growing box once. From then on its weight can
only decrease. The sum of the entry weights therefore determines the
total variation, including changes that cancel in the scalar row sum.
-/

noncomputable section
namespace Collatz.Escape
open Cycles Finset Filter
open scoped Topology Classical

/-- The first date at which the image lies below the upper cutoff. -/
def entry (x : ℕ) : ℕ := Nat.find (eventually_in_box x).exists

theorem entry_le_iff {n x : ℕ} : entry x ≤ n ↔ T₁^[n] x ≤ 3^n := by
  constructor
  · intro h
    induction n, h using Nat.le_induction with
    | base => exact Nat.find_spec (eventually_in_box x).exists
    | succ n _ ih =>
      rw [Function.iterate_succ_apply', pow_succ', T₁]
      split <;> omega
  · exact Nat.find_min' (eventually_in_box x).exists

theorem weight_before {n x : ℕ} (h : n < entry x) : weight n x = 0 :=
  if_neg (show ¬active x n from fun a =>
    h.not_ge (entry_le_iff.mpr (mem_Icc.mp a.2.1).2))

theorem weight_after {n m x : ℕ} (h : entry x ≤ n) (hn : n ≤ m) :
    weight m x ≤ weight n x := by
  by_cases a : active x m
  · have b : active x n :=
      ⟨a.1, mem_Icc.mpr ⟨iterate_T₁_pos a.1 n, entry_le_iff.mp h⟩, canon_anti hn a.2.2⟩
    rw [weight, if_pos a, weight, if_pos b]
    exact score_anti x hn
  · rw [weight, if_neg a]
    exact weight_nonneg n x

/-- The maximum weight of a start over all dates, zero if never chosen. -/
def peak (x : ℕ) : ℝ := weight (entry x) x

theorem weight_le_peak (n x : ℕ) : weight n x ≤ peak x := by
  rcases le_or_gt (entry x) n with h | h
  · exact weight_after le_rfl h
  · rw [weight_before h]
    exact weight_nonneg _ _

theorem peak_summable : Summable peak :=
  Summable.of_nonneg_of_le (fun x => weight_nonneg _ x) (fun x => weight_le _ x)
    envelope_summable

/-- Total absolute change from date n to n+1, measured start by start. -/
def turnover (n : ℕ) : ℝ := ∑' x, |weight (n+1) x - weight n x|

-- Before entry, count both the increase at entry and the later decrease.
private def reserve (n x : ℕ) : ℝ :=
  if entry x ≤ n then weight n x else 2 * peak x

private theorem reserve_nonneg (n x : ℕ) : 0 ≤ reserve n x := by
  unfold reserve
  split
  · exact weight_nonneg n x
  · exact mul_nonneg (by norm_num) (weight_nonneg _ _)

private theorem reserve_le (n x : ℕ) : reserve n x ≤ 2 * peak x := by
  unfold reserve
  split
  · have h : 0 ≤ peak x := weight_nonneg _ _
    linarith [weight_le_peak n x]
  · exact le_rfl

private theorem reserve_summable (n : ℕ) : Summable (reserve n) :=
  Summable.of_nonneg_of_le (reserve_nonneg n) (reserve_le n) (peak_summable.mul_left 2)

private theorem reserve_step (n x : ℕ) :
    |weight (n+1) x - weight n x| = reserve n x - reserve (n+1) x := by
  unfold reserve
  by_cases h : entry x ≤ n
  · rw [if_pos h, if_pos (h.trans (Nat.le_succ n)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (weight_after h (Nat.le_succ n)))]
  rw [if_neg h, weight_before (lt_of_not_ge h), sub_zero, abs_of_nonneg (weight_nonneg _ _)]
  split
  · rename_i h'
    have e : n+1 = entry x := by omega
    rw [e, peak]
    ring
  · rename_i h'
    rw [weight_before (lt_of_not_ge h'), sub_self]

theorem turnover_step_summable (n : ℕ) :
    Summable (fun x => |weight (n+1) x - weight n x|) :=
  ((reserve_summable n).sub (reserve_summable (n+1))).congr
    fun x => (reserve_step n x).symm

private theorem reserve_zero :
    ∑' x, reserve 0 x = 2 * (∑' x, peak x) - Q 0 := by
  have hw : Summable (weight 0) :=
    Summable.of_nonneg_of_le (weight_nonneg 0) (weight_le 0) envelope_summable
  have e : Q 0 = ∑' x, weight 0 x := by
    rw [Q, ← sum_weight 0 _ (Subset.refl _)]
    apply tsum_congr
    intro x
    split
    · rfl
    · rename_i h
      exact (if_neg (show ¬active x 0 from fun a => h a.2.1)).symm
  rw [e, ← peak_summable.tsum_mul_left 2, ← (peak_summable.mul_left 2).tsum_sub hw]
  apply tsum_congr
  intro x
  unfold reserve
  split
  · rename_i h
    rw [peak, Nat.eq_zero_of_le_zero h]
    ring
  · rename_i h
    rw [weight_before (lt_of_not_ge h), sub_zero]

/-- Exact variation, retaining both the initial row and the mass surviving at infinity. -/
theorem turnover_hasSum :
    HasSum turnover (2 * (∑' x, peak x) - Q 0 - ∑' x, atom x) := by
  have ht : Tendsto (fun n => ∑' x, reserve n x) atTop (𝓝 (∑' x, atom x)) := by
    refine tendsto_tsum_of_dominated_convergence (f := reserve) (peak_summable.mul_left 2)
      (fun x => (weight_limit x).congr' ?_) (Eventually.of_forall fun n x => ?_)
    · filter_upwards [eventually_ge_atTop (entry x)] with n hn
      exact (if_pos hn).symm
    · rw [Real.norm_eq_abs, abs_of_nonneg (reserve_nonneg n x)]
      exact reserve_le n x
  rw [← reserve_zero]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => tsum_nonneg fun _ => abs_nonneg _) _).mpr
  refine (tendsto_const_nhds.sub ht).congr' (Eventually.of_forall fun n => ?_)
  rw [← sum_range_sub' (fun i => ∑' x, reserve i x)]
  apply sum_congr rfl
  intro i _
  rw [← (reserve_summable i).tsum_sub (reserve_summable (i+1))]
  exact tsum_congr fun x => (reserve_step i x).symm

theorem turnover_summable : Summable turnover := turnover_hasSum.summable

theorem turnover_bound : (∑' n, turnover n) ≤ 2 * ∑' x, envelope x := by
  rw [turnover_hasSum.tsum_eq]
  have h : (∑' x, peak x) ≤ ∑' x, envelope x :=
    peak_summable.tsum_le_tsum (fun x => weight_le _ x) envelope_summable
  have hq : 0 ≤ Q 0 := row_nonneg _ _
  linarith [show (0 : ℝ) ≤ ∑' x, atom x from tsum_nonneg atom_nonneg]

end Collatz.Escape
