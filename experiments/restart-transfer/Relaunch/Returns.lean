import Relaunch.Separate
import Relaunch.Bits
import Relaunch.Few
import Relaunch.Visits

namespace Collatz.RestartStudy
open Finset
open scoped Classical

theorem Jumps.reduce {p : Path} {k m D : ℕ} (h : Jumps p k D)
    (le : m≤k) : Jumps p m D := by
  induction k generalizing D with
  | zero => rw [show m=0 by omega];trivial
  | succ k ih =>
    rcases lt_or_eq_of_le le with l|e
    · obtain ⟨j,b,c,_⟩ := h
      exact (ih c (by omega)).widen b.le
    · rwa [e]

def Consecutive (u : ℕ) (r : ℕ → ℕ) : Prop :=
  r 0=0 ∧ StrictMono r ∧ (∀ i, nextU^[r i] u%18=9) ∧
    ∀ i j, r i < j → nextU^[j] u%18=9 → r (i+1)≤j

def Tracks (u : ℕ) (r : ℕ → ℕ) (f : ℕ → Path) : Prop :=
  ∀ i n, (f i).kind n=decide (nextU^[n+1] (nextU^[r i] u)%2=1)

def Frequent (f : ℕ → Path) : Prop :=
  ∀ k L : ℕ, 0<L → ∃ D B : ℕ, 0<D ∧ 0<B ∧ ∀ a n : ℕ, B≤n →
    L*((Ico a (a+n)).filter (fun i => ¬Jumps (f i) k D)).card≤n

theorem actual_series {u : ℕ} (s : Survives u) (hu : u%18=9) :
    ∃ r f, Consecutive u r ∧ Tracks u r f ∧ Series f r ∧ Frequent f ∧
      ∀ i M, ¬Jumps (f i) (4*(pop (nextU^[r i] u/18)+1)) M := by
  obtain ⟨r,z,mono,vis,steps⟩ := visits s hu
  have exist (i : ℕ) := lift_pop (vis i) (s.later (r i))
  choose f track cap using exist
  have series := series_of_dates mono steps track
  refine ⟨r,f,⟨z,mono,vis,?_⟩,track,series,few_restarts f series.separate,cap⟩
  intro i j gt y
  obtain ⟨k,rfl⟩ : ∃ k, j=k+1 := ⟨j-1,by omega⟩
  have a := (visit_iff s k).mp y
  have ne : r i≠k := by
    intro e
    have h := vis i
    rw [e] at h
    omega
  exact steps i k (by omega) a.1 a.2

end Collatz.RestartStudy
