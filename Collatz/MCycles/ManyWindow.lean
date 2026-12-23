import Collatz.MCycles.ManyBounds
import Collatz.MCycles.SinglePath

/-! Even a single repeat on a trajectory that misses one must obey
    the constraints, without assuming distinct states between returns. -/
namespace ManyRise
open Collatz TwoRise

/-- Number of strict local minima at dates q+1 with i ≤ q < j. -/
def window (x i j : ℕ) : ℕ :=
  ((Finset.Ico i j).filter fun q =>
    T₁^[q+1] x < T₁^[q] x ∧ T₁^[q+1] x < T₁^[q+2] x).card

theorem window_shift (x i j : ℕ) :
    ((Finset.range (j-i)).filter fun q =>
      T₁^[q+1] (T₁^[i] x) < T₁^[q] (T₁^[i] x) ∧
      T₁^[q+1] (T₁^[i] x) < T₁^[q+2] (T₁^[i] x)).card = window x i j := by
  have shift (q : ℕ) : Valley (T₁^[i] x) q ↔ Valley x (q+i) := by
    unfold Valley
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply, show q+1+i=q+i+1 by omega, show q+2+i=q+i+2 by omega]
  unfold window
  apply Finset.card_bij (fun q _ => q+i)
  · intro q hq
    obtain ⟨hq,hv⟩ := Finset.mem_filter.mp hq
    have := Finset.mem_range.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,(shift q).mp hv⟩
  · exact fun _ _ _ _ he => Nat.add_right_cancel he
  · intro r hr
    obtain ⟨hr,hv⟩ := Finset.mem_filter.mp hr
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hr
    have he := Nat.sub_add_cancel hlo
    have hv' : Valley (T₁^[i] x) (r-i) := (shift _).mpr (by rw [he]; exact hv)
    exact ⟨r-i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv'⟩,he⟩

/-- Any repeated shortcut state, with no assumption that it is a minimum.
    Its entire return interval supplies the duration and local-minimum count. -/
theorem repeat_bounds {x i j : ℕ} (hx : 0 < x) (miss : ¬ ReachesOne x)
    (hij : i < j) (he : T₁^[i] x = T₁^[j] x) :
    ∃ m K : ℕ, Constraints (window x i j) m K (j-i) := by
  have pos (n : ℕ) : 0 < T₁^[n] x := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      generalize T₁^[n] x = v at ih ⊢
      unfold T₁
      split_ifs <;> omega
  have ret : T₁^[j-i] (T₁^[i] x) = T₁^[i] x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, he]
  obtain ⟨a,K,c,ht⟩ := decompose_walk (window x i j) (T₁^[i] x) (j-i) (pos i)
    (by omega) ret (window_shift x i j)
  refine ⟨_,K,constrain c ht ?_⟩
  intro hone
  rw [← Function.iterate_add_apply] at hone
  obtain ⟨u,hu⟩ := lift_date x (a+i)
  exact miss ⟨u,hu.trans hone⟩

private theorem pred_twice {x i : ℕ} (h : Valley x i) :
    T₁^[i] x = 2 * T₁^[i+1] x := by
  have he := ((valley_iff x i).mp h).1
  rw [Function.iterate_succ_apply']
  generalize T₁^[i] x = v at he ⊢
  unfold T₁
  rw [if_pos he]
  omega

/-- Two equal strict minima have equal even predecessors, so their
    return obeys the bounds with the left minimum counted exactly once. -/
theorem window_bounds {x i j : ℕ} (hx : 0 < x) (miss : ¬ ReachesOne x)
    (hij : i < j) (hi : Valley x i) (hj : Valley x j)
    (he : T₁^[i+1] x = T₁^[j+1] x) :
    ∃ m K : ℕ, Constraints (window x i j) m K (j-i) := by
  apply repeat_bounds hx miss hij
  rw [pred_twice hi, pred_twice hj, he]

end ManyRise
