import Collatz.Escape.Height

/-!
# A single limit for increasing corrected-height cutoffs

At height at most 2^n every retained start is an active winner of the full
inverse row. Its weight is therefore bounded by the same summable envelope.
The cutoff may vary nonmonotonically as long as it tends to infinity.
-/

noncomputable section
namespace Collatz.Escape
open Cycles Filter Finset
open scoped Classical Topology

/-- Only permanent winners of the comparisons across dates carry mass. -/
def bestScore (x : ℕ) : ℝ :=
  if 0 < x ∧ ∀ m, competes x m then limitScore x else 0

theorem bestScore_nonneg (x : ℕ) : 0 ≤ bestScore x := by
  unfold bestScore
  split
  · exact ge_of_tendsto' (score_limit x) (score_nonneg x)
  · exact le_rfl

theorem bestScore_le (x : ℕ) : bestScore x ≤ atom x := by
  unfold bestScore
  split
  · rename_i h
    rw [atom, if_pos ⟨h.1,fun m => (h.2 m).1⟩]
  · exact atom_nonneg x

theorem bestScore_summable : Summable bestScore :=
  Summable.of_nonneg_of_le bestScore_nonneg bestScore_le atom_summable

/-- Every unbounded component contributes at least the score of any one
of its starts, through the component's permanent winner. -/
theorem bestScore_lower {x : ℕ} (hx : 0 < x) (hu : ¬BoundedPath x) :
    limitScore x ≤ ∑' z, bestScore z := by
  obtain ⟨z,hz,_,hc,hs⟩ := best_exists hx hu
  have h := bestScore_summable.le_tsum z (fun i _ => bestScore_nonneg i)
  rw [bestScore, if_pos ⟨hz,hc⟩] at h
  exact hs.trans h

theorem bestScore_zero_iff :
    (∑' x, bestScore x) = 0 ↔ NoDivergentOrbits := by
  rw [bounded_iff]
  constructor
  · intro h x hx
    by_contra hu
    exact ((limitScore_pos hx).mpr hu).not_ge ((bestScore_lower hx hu).trans h.le)
  · intro h
    have e : bestScore = fun _ => 0 := by
      funext x
      unfold bestScore
      split
      · rename_i hp
        exact tendsto_nhds_unique (score_limit x) (score_zero_of_bounded hp.1 (h x hp.1))
      · rfl
    rw [e,tsum_zero]

/-- The binary corrected-height cutoff keeps the full destination in its box. -/
theorem retained_active {B n x : ℕ} (hb : B ≤ 2^n) (h : x ∈ retained B n) :
    active x n := by
  obtain ⟨hx,hq⟩ := mem_filter.mp h
  have hp : 0 < x := (mem_Icc.mp hx).1
  refine ⟨hp, mem_Icc.mpr ⟨iterate_T₁_pos hp n, ?_⟩, hq.1.1⟩
  have ho : oddCount x n ≤ n := by
    unfold oddCount
    simpa using (sum_le_card_nsmul (range n) (fun i => T₁^[i] x % 2) 1
      (fun _ _ => by omega))
  rw [retained_eq_checked] at h
  have e := (mem_filter.mp h).2.1
  have le := e.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ho) hb)
  rw [Nat.mul_comm (3^n)] at le
  exact Nat.le_of_mul_le_mul_left le (by positivity)

private def selected (B n x : ℕ) : ℝ :=
  if x ∈ retained B n then score x n else 0

private theorem selected_limit {B : ℕ → ℕ} (hb : Tendsto B atTop atTop) (x : ℕ) :
    Tendsto (fun n => selected (B n) n x) atTop (𝓝 (bestScore x)) := by
  unfold bestScore
  split
  · rename_i h
    have hu := unbounded_of_fast h.1 (fun n hn => competes_fast h.1 (h.2 n) hn)
    have hp := (limitScore_pos h.1).mpr hu
    obtain ⟨k,hk⟩ := exists_nat_gt (1 / limitScore x)
    refine (score_limit x).congr' ?_
    filter_upwards [hb.eventually (eventually_ge_atTop (x+k))] with n hn
    have hB : 0 < B n := h.1.trans_le (by omega)
    have hk' : 1 / limitScore x ≤ (B n:ℝ) :=
      hk.le.trans (by exact_mod_cast (show k ≤ B n by omega))
    have hs : 1 / (B n:ℝ) ≤ limitScore x := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact (div_le_iff₀ hp).mp hk'
    exact (if_pos (show x ∈ retained (B n) n from
      mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1,by omega⟩,qualified_all_iff.mpr ⟨h.2,hs⟩ n⟩)).symm
  · rename_i h
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : 0 < x
    · obtain ⟨k,hk⟩ := not_forall.mp (show ¬∀ m, competes x m from fun a => h ⟨hx,a⟩)
      filter_upwards [eventually_ge_atTop k] with n hn
      exact (if_neg (show x ∉ retained (B n) n from fun a =>
        hk (competes_anti hn (mem_filter.mp a).2.1))).symm
    exact Eventually.of_forall fun n =>
      (if_neg (show x ∉ retained (B n) n from fun a =>
        hx (mem_Icc.mp (mem_filter.mp a).1).1)).symm

/-- Every cutoff schedule tending to infinity through the binary scale
gives the same sum of permanent component scores. -/
theorem diagonal_limit {B : ℕ → ℕ} (hb : Tendsto B atTop atTop) (hB : ∀ n, B n ≤ 2^n) :
    Tendsto (fun n => retainedMass (B n) n) atTop (𝓝 (∑' x, bestScore x)) := by
  have ht := tendsto_tsum_of_dominated_convergence (f := fun n => selected (B n) n)
    envelope_summable (selected_limit hb) (Eventually.of_forall fun n x => by
      unfold selected
      split
      · rename_i h
        rw [Real.norm_eq_abs, abs_of_nonneg (score_nonneg x n)]
        have hw := weight_le n x
        rwa [weight, if_pos (retained_active (hB n) h)] at hw
      · rw [norm_zero]
        exact envelope_nonneg x)
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [tsum_eq_sum (f := selected (B n) n) (s := retained (B n) n) (fun _ h => if_neg h)]
  exact sum_congr rfl fun _ h => if_pos h

theorem diagonal_zero_iff {B : ℕ → ℕ} (hb : Tendsto B atTop atTop) (hB : ∀ n, B n ≤ 2^n) :
    Tendsto (fun n => retainedMass (B n) n) atTop (𝓝 0) ↔ NoDivergentOrbits := by
  rw [← bestScore_zero_iff]
  exact ⟨fun h => tendsto_nhds_unique (diagonal_limit hb hB) h,
    fun h => h ▸ diagonal_limit hb hB⟩

theorem binary_limit :
    Tendsto (fun n => retainedMass (2^n) n) atTop (𝓝 (∑' x, bestScore x)) :=
  diagonal_limit (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))) (fun _ => le_rfl)

theorem binary_zero_iff :
    Tendsto (fun n => retainedMass (2^n) n) atTop (𝓝 0) ↔ NoDivergentOrbits :=
  diagonal_zero_iff (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))) (fun _ => le_rfl)

theorem linear_limit :
    Tendsto (fun n => retainedMass n n) atTop (𝓝 (∑' x, bestScore x)) :=
  diagonal_limit tendsto_id (fun _ => Nat.lt_two_pow_self.le)

theorem linear_zero_iff :
    Tendsto (fun n => retainedMass n n) atTop (𝓝 0) ↔ NoDivergentOrbits :=
  diagonal_zero_iff tendsto_id (fun _ => Nat.lt_two_pow_self.le)

end Collatz.Escape
