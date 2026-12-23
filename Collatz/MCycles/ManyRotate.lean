import Collatz.MCycles.ManyChain

/-!
The period certificate is unchanged by rotating the starting state.
The proof tracks both primitive states and the cyclic count of strict minima.
-/
namespace ManyRise
open Collatz

def Period (t x d : ℕ) : Prop :=
  T₁^[d] x = x ∧ ((List.range d).map (T₁^[·] x)).Nodup ∧
    ((Finset.range d).filter fun i =>
      T₁^[i+1] x < T₁^[i] x ∧ T₁^[i+1] x < T₁^[i+2] x).card = t

instance (t x d : ℕ) : Decidable (Period t x d) := by
  unfold Period
  infer_instance

/-- Move forward by a single step. The last date maps to the first date. -/
private theorem rotate_one {t x d : ℕ} (h : Period t x d) (hd : 0 < d) :
    Period t (T₁ x) d := by
  obtain ⟨hr,hnd,hc⟩ := h
  let f (i : ℕ) := if i+1 = d then 0 else i+1
  have small (i : ℕ) (hi : i < d) : f i < d := by
    unfold f
    split <;> omega
  have inj (i j : ℕ) (he : f i = f j) : i = j := by
    unfold f at he
    split_ifs at he <;> omega
  have onto (j : ℕ) (hj : j < d) : ∃ i < d, f i = j := by
    cases j with
    | zero => exact ⟨d-1,by omega,if_pos (by omega)⟩
    | succ j => exact ⟨j,by omega,if_neg (by omega)⟩
  have at_step (i : ℕ) : T₁^[i] (T₁ x) = T₁^[f i] x := by
    rw [← Function.iterate_succ_apply]
    unfold f
    split
    · rename_i h
      rw [show i.succ = d from h]
      exact hr
    · rfl
  have valley (i : ℕ) : TwoRise.Valley (T₁ x) i ↔ TwoRise.Valley x (f i) := by
    unfold TwoRise.Valley
    rw [Function.iterate_succ_apply' T₁ (i+1), Function.iterate_succ_apply' T₁ i,
        Function.iterate_succ_apply' T₁ (f i+1), Function.iterate_succ_apply' T₁ (f i),
        at_step]
  refine ⟨?_,?_,?_⟩
  · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hr]
  · apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj he
    change T₁^[i] (T₁ x) = T₁^[j] (T₁ x) at he
    rw [at_step, at_step] at he
    have uniq := (List.nodup_map_iff_inj_on List.nodup_range).mp hnd
    exact inj i j (uniq (f i) (List.mem_range.mpr (small i (List.mem_range.mp hi)))
      (f j) (List.mem_range.mpr (small j (List.mem_range.mp hj))) he)
  · rw [← hc]
    apply Finset.card_bij (fun i _ => f i)
    · intro i hi
      obtain ⟨hi,hv⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (small i (Finset.mem_range.mp hi)),
        (valley i).mp hv⟩
    · exact fun i _ j _ => inj i j
    · intro j hj
      obtain ⟨hj,hv⟩ := Finset.mem_filter.mp hj
      obtain ⟨i,hi,rfl⟩ := onto j (Finset.mem_range.mp hj)
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,(valley i).mpr hv⟩,rfl⟩

/-- The exact same period length and valley count are valid at every iterate. -/
theorem rotate {t x d : ℕ} (h : Period t x d) (hd : 0 < d) (i : ℕ) :
    Period t (T₁^[i] x) d := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact rotate_one ih hd

end ManyRise
