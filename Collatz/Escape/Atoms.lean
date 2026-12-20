import Collatz.Escape.Lifetime
import Collatz.Escape.Persistent
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Resolving the escape limit into individual contributions

At a fixed date we put each destination's weight on its canonical start.
In the limit each unbounded equal-date meeting class contributes exactly
one positive term. This does not decide whether any such class exists.
-/

noncomputable section
namespace Collatz.Escape
open Cycles Finset Filter Real
open scoped Topology Classical

/-- At date n only the selected start carries the weight of its destination. -/
def weight (n x : ℕ) : ℝ := if active x n then score x n else 0

theorem weight_nonneg (n x : ℕ) : 0 ≤ weight n x := by
  unfold weight
  split
  · exact score_nonneg x n
  · exact le_rfl

theorem weight_le (n x : ℕ) : weight n x ≤ envelope x := by
  unfold weight
  split
  · rename_i h
    rw [envelope, if_pos (show ever x from ⟨n,h⟩)]
    exact score_bound x n
  · exact envelope_nonneg x

/-- The reciprocal limiting corrected height, with value zero on bounded paths. -/
def limitScore (x : ℕ) : ℝ := ⨅ n, score x n

theorem score_limit (x : ℕ) : Tendsto (score x) atTop (𝓝 (limitScore x)) :=
  tendsto_atTop_ciInf (score_anti x) ⟨0, by
    rintro _ ⟨n,rfl⟩
    exact score_nonneg x n⟩

theorem limitScore_pos {x : ℕ} (hx : 0 < x) : 0 < limitScore x ↔ ¬ BoundedPath x := by
  constructor
  · intro h hu
    exact (ne_of_gt h) (tendsto_nhds_unique (score_limit x) (score_zero_of_bounded hx hu))
  · intro hu
    exact lt_of_lt_of_le (by positivity : 0 < exp (-184) / (x:ℝ))
      (ge_of_tendsto (score_limit x) (Eventually.of_forall (score_floor hx hu)))

/-- The mass on a permanent winner. Tied alternatives carry zero mass. -/
def atom (x : ℕ) : ℝ := if 0 < x ∧ ∀ n, canon x n then limitScore x else 0

theorem weight_limit (x : ℕ) : Tendsto (fun n => weight n x) atTop (𝓝 (atom x)) := by
  unfold atom
  split
  · rename_i h
    refine (score_limit x).congr' ?_
    filter_upwards [eventually_in_box x] with n hn
    exact (if_pos (show active x n from
      ⟨h.1, mem_Icc.mpr ⟨iterate_T₁_pos h.1 n,hn⟩, h.2 n⟩)).symm
  · rename_i h
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : 0 < x
    · obtain ⟨m,hm⟩ := not_forall.mp (fun hw => h ⟨hx,hw⟩ : ¬∀ n, canon x n)
      filter_upwards [eventually_ge_atTop m] with n hn
      exact (if_neg (show ¬active x n from fun a => hm (canon_anti hn a.2.2))).symm
    · exact Eventually.of_forall fun n =>
        (if_neg (show ¬active x n from fun a => hx a.1)).symm

theorem atom_nonneg (x : ℕ) : 0 ≤ atom x :=
  ge_of_tendsto (weight_limit x) (Eventually.of_forall fun n => weight_nonneg n x)

theorem atom_le (x : ℕ) : atom x ≤ envelope x :=
  le_of_tendsto (weight_limit x) (Eventually.of_forall fun n => weight_le n x)

theorem atom_summable : Summable atom :=
  Summable.of_nonneg_of_le atom_nonneg atom_le envelope_summable

theorem atom_pos {x : ℕ} :
    0 < atom x ↔ 0 < x ∧ (∀ n, canon x n) ∧ ¬BoundedPath x := by
  unfold atom
  split
  · rename_i h
    exact (limitScore_pos h.1).trans ⟨fun hu => ⟨h.1,h.2,hu⟩,fun a => a.2.2⟩
  · rename_i h
    exact ⟨fun e => (lt_irrefl _ e).elim, fun a => (h ⟨a.1,a.2.1⟩).elim⟩

/-- Each unbounded class has exactly one start carrying positive mass. -/
theorem class_unique {x : ℕ} (hx : 0 < x) (hu : ¬BoundedPath x) :
    ∃! z : ℕ, 0 < atom z ∧ ∃ k : ℕ, T₁^[k] z = T₁^[k] x := by
  obtain ⟨z,hz,⟨k,hk⟩,hw,hzu⟩ := persistent_exists hx hu
  refine ⟨z,⟨atom_pos.mpr ⟨hz,hw,hzu⟩,k,hk⟩,?_⟩
  rintro y ⟨hy,m,hm⟩
  obtain ⟨hy',hw',_⟩ := atom_pos.mp hy
  exact unique_canon hy' hz (hw' (max k m)) (hw _)
    ((meet_later hm (le_max_right k m)).trans (meet_later hk (le_max_left k m)).symm)

/-- Its mass is the maximum limiting score in the entire class. -/
theorem class_max {x : ℕ} (h : 0 < atom x) :
    IsGreatest {a : ℝ | ∃ y : ℕ, 0 < y ∧ (∃ k : ℕ, T₁^[k] x = T₁^[k] y) ∧
      a = limitScore y} (atom x) := by
  obtain ⟨hx,hw,_⟩ := atom_pos.mp h
  rw [atom, if_pos ⟨hx,hw⟩]
  refine ⟨⟨x,hx,⟨0,rfl⟩,rfl⟩,?_⟩
  rintro _ ⟨y,hy,he,rfl⟩
  exact le_of_tendsto_of_tendsto (score_limit y) (score_limit x) (persistent_ge hy he hw)

/-- Sum over starts whose current destination belongs to a prescribed subrow. -/
theorem sum_weight (n : ℕ) (B : Finset ℕ) (hb : B ⊆ targets n) :
    (∑' x, if T₁^[n] x ∈ B then weight n x else 0) = row n B := by
  let s := (inputs n).filter (fun x => active x n ∧ T₁^[n] x ∈ B)
  rw [tsum_eq_sum (s := s) (by
    intro x hx
    by_cases he : T₁^[n] x ∈ B
    · have ha : ¬active x n := fun a =>
        hx (mem_filter.mpr ⟨input_of_target a.1 a.2.1, a, he⟩)
      rw [if_pos he, weight, if_neg ha]
    · rw [if_neg he])]
  refine sum_bij (fun x _ => T₁^[n] x) (fun _ hx => (mem_filter.mp hx).2.2) ?_ ?_ ?_
  · intro x hx z hz he
    have a := (mem_filter.mp hx).2.1
    have b := (mem_filter.mp hz).2.1
    exact unique_canon a.1 b.1 a.2.2 b.2.2 he
  · intro y hy
    obtain ⟨x,hx,rfl,hc,_⟩ := canon_exists (hb hy)
    exact ⟨x,mem_filter.mpr ⟨input_of_target hx (hb hy),⟨hx,hb hy,hc⟩,hy⟩,rfl⟩
  · intro x hx
    obtain ⟨ha,hy⟩ := (mem_filter.mp hx).2
    obtain ⟨z,hz,he,hc,hv⟩ := canon_exists (hb hy)
    obtain rfl := unique_canon hz ha.1 hc ha.2.2 he
    rw [if_pos hy, weight, if_pos ha, hv]

/-- The full limit is the sum of the maximal limiting scores from unbounded classes. -/
theorem class_formula : Tendsto Q atTop (𝓝 (∑' x, atom x)) := by
  have h := tendsto_tsum_of_dominated_convergence (f := weight) envelope_summable
    weight_limit (Eventually.of_forall fun n x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg n x)]
      exact weight_le n x)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  rw [Q, ← sum_weight n _ (Subset.refl _)]
  apply tsum_congr
  intro x
  split
  · rfl
  · rename_i h
    exact if_neg (show ¬active x n from fun a => h a.2.1)

/-- Total error indexed by start. -/
def drift (n : ℕ) := ∑' x, |weight n x - atom x|

private theorem diff_le (n x : ℕ) : |weight n x - atom x| ≤ envelope x := by
  rw [abs_le]
  constructor <;> linarith [weight_nonneg n x, atom_nonneg x, weight_le n x, atom_le x]

/-- Convergence in ℓ¹, allowing the test set of starts to change with the date. -/
theorem drift_zero : Tendsto drift atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun n x => |weight n x - atom x|) (g := fun _ => (0 : ℝ))
    envelope_summable (fun x => by simpa using ((weight_limit x).sub_const (atom x)).abs)
    (Eventually.of_forall fun n x => by rw [Real.norm_eq_abs, abs_abs]; exact diff_le n x)
  simpa only [tsum_zero] using! h

/-- A single error going to zero works simultaneously for every destination set. -/
theorem row_approx (n : ℕ) (B : Finset ℕ) (hb : B ⊆ targets n) :
    |row n B - ∑' x, if T₁^[n] x ∈ B then atom x else 0| ≤ drift n := by
  let f := fun x => if T₁^[n] x ∈ B then weight n x else 0
  let g := fun x => if T₁^[n] x ∈ B then atom x else 0
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun x => by dsimp [f]; split; exact weight_nonneg n x; exact le_rfl)
    (fun x => by dsimp [f]; split; exact weight_le n x; exact envelope_nonneg x)
    envelope_summable
  have hg : Summable g := Summable.of_nonneg_of_le
    (fun x => by dsimp [g]; split; exact atom_nonneg x; exact le_rfl)
    (fun x => by dsimp [g]; split; exact atom_le x; exact envelope_nonneg x)
    envelope_summable
  rw [← sum_weight n B hb]
  change |(∑' x, f x) - ∑' x, g x| ≤ _
  rw [← hf.tsum_sub hg, ← Real.norm_eq_abs]
  have le : ∀ x, ‖f x - g x‖ ≤ |weight n x - atom x| := by
    intro x
    dsimp [f,g]
    split
    · exact (Real.norm_eq_abs _).le
    · simp
  have hs := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (diff_le n) envelope_summable
  have ht := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) le hs
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum le hs)

end Collatz.Escape
