import Relaunch.Returns

namespace Collatz.RestartStudy
open Finset
open scoped Classical

/-- Quantifier order matters: after K,L are fixed, the same low-bit width
    and the same lower bound on interval length work at every offset. -/
def RareLow (u : ℕ) (r : ℕ → ℕ) : Prop :=
  ∀ K L : ℕ, 0<L → ∃ D B : ℕ, 0<D ∧ 0<B ∧ ∀ a n : ℕ, B≤n →
    L*((Ico a (a+n)).filter (fun i => pop ((nextU^[r i] u/18)%2^(3*D))≤K)).card≤n

theorem Frequent.low {u : ℕ} {r : ℕ → ℕ} {f : ℕ → Path}
    (many : Frequent f) (s : Survives u) (v : Consecutive u r) (w : Tracks u r f) :
    RareLow u r := by
  intro K L pos
  obtain ⟨D,B,hd,b,h⟩ := many (4*(K+1)) L pos
  refine ⟨D,B,hd,b,fun a n l => le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (h a n l)⟩
  intro i hi
  obtain ⟨t,small⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨t,fun j => ?_⟩
  have cap := (f i).pop_low (v.2.2.1 i) (s.later (r i)) (w i) D
  exact cap (j.reduce (by omega))

theorem rare_low {u : ℕ} (s : Survives u) (hu : u%18=9) :
    ∃ r, Consecutive u r ∧ RareLow u r := by
  obtain ⟨r,f,v,w,_,many,_⟩ := actual_series s hu
  exact ⟨r,v,many.low s v w⟩

end Collatz.RestartStudy
