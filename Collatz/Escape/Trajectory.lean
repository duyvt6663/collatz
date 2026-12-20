import Collatz.Escape.Atoms

/-!
# Distinct equal-date classes along an escaping path

Different dates on a nonrepeating path cannot have the same permanent
winner. Their limiting scores can therefore be charged to distinct terms
of the full escape mass, even when the path states are not winners.
-/

namespace Collatz.Escape
open Cycles Finset Filter
open scoped Topology

private theorem iterate_unbounded {x : ℕ} (hu : ¬BoundedPath x) (i : ℕ) :
    ¬BoundedPath (T₁^[i] x) := by
  rintro ⟨B, hB⟩
  apply hu
  refine ⟨max B (2^i * x), fun k => ?_⟩
  rcases le_or_gt i k with h | h
  · apply le_max_of_le_left
    simpa only [← Function.iterate_add_apply, Nat.sub_add_cancel h] using hB (k-i)
  · exact le_max_of_le_right ((upper_endpoint x k).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h.le)))

/-- Choose the permanent representative of each date's class.
The choices are injective, and each chosen mass dominates the state's score. -/
theorem trajectory_classes {x : ℕ} (hx : 0 < x) (hu : ¬BoundedPath x) :
    ∃ z : ℕ → ℕ, Function.Injective z ∧ ∀ i,
      0 < atom (z i) ∧ (∃ k : ℕ, T₁^[k] (z i) = T₁^[k] (T₁^[i] x)) ∧
        limitScore (T₁^[i] x) ≤ atom (z i) := by
  choose z hz using fun i => (class_unique (iterate_T₁_pos hx i) (iterate_unbounded hu i)).exists
  refine ⟨z, ?_, fun i => ⟨(hz i).1, (hz i).2, (class_max (hz i).1).2
    ⟨_, iterate_T₁_pos hx i, (hz i).2, rfl⟩⟩⟩
  intro i j he
  obtain ⟨k, hk⟩ := (hz i).2
  obtain ⟨l, hl⟩ := (hz j).2
  have a := meet_later hk (le_max_left k l)
  have b := meet_later hl (le_max_right k l)
  rw [he] at a
  exact Nat.add_left_cancel (path_inj hu (show T₁^[max k l + i] x = T₁^[max k l + j] x by
    rw [Function.iterate_add_apply, Function.iterate_add_apply]
    exact a.symm.trans b))

/-- The escape mass bounds the scores of any finite selection of dates. -/
theorem trajectory_finset_le {x : ℕ} (hx : 0 < x) (hu : ¬BoundedPath x) (s : Finset ℕ) :
    ∑ i ∈ s, limitScore (T₁^[i] x) ≤ ∑' x, atom x := by
  obtain ⟨z, inj, hz⟩ := trajectory_classes hx hu
  calc
    _ ≤ ∑ i ∈ s, atom (z i) := sum_le_sum fun i _ => (hz i).2.2
    _ = ∑ y ∈ s.image z, atom y := (sum_image inj.injOn).symm
    _ ≤ _ := atom_summable.sum_le_tsum _ (fun _ _ => atom_nonneg _)

theorem trajectory_le {x : ℕ} (hx : 0 < x) (hu : ¬BoundedPath x) (n : ℕ) :
    ∑ i ∈ Finset.range n, limitScore (T₁^[i] x) ≤ ∑' x, atom x :=
  trajectory_finset_le hx hu _

theorem trajectory_summable {x : ℕ} (hx : 0 < x) (hu : ¬BoundedPath x) :
    Summable (fun i : ℕ => limitScore (T₁^[i] x)) :=
  summable_of_sum_le
    (fun i => ((limitScore_pos (iterate_T₁_pos hx i)).mpr (iterate_unbounded hu i)).le)
    (trajectory_finset_le hx hu)

theorem trajectory_tsum_le {x : ℕ} (hx : 0 < x) (hu : ¬BoundedPath x) :
    (∑' i : ℕ, limitScore (T₁^[i] x)) ≤ ∑' x, atom x :=
  le_of_tendsto (trajectory_summable hx hu).hasSum
    (Eventually.of_forall (trajectory_finset_le hx hu))

theorem trajectory_zero {x : ℕ} (hx : 0 < x) (hu : ¬BoundedPath x) :
    Tendsto (fun i : ℕ => limitScore (T₁^[i] x)) atTop (𝓝 0) :=
  (trajectory_summable hx hu).tendsto_atTop_zero

end Collatz.Escape
