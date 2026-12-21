import Relaunch.JumpCount

namespace Collatz.RestartStudy

theorem visit_iff {u : ℕ} (s : Survives u) (j : ℕ) :
    nextU^[j+1] u%18=9 ↔ nextU^[j] u%2=0 ∧ nextU^[j+1] u%2=1 := by
  have h := s j
  unfold Allowed at h
  rw [Function.iterate_succ_apply',nextU]
  split <;> omega

theorem visits {u : ℕ} (s : Survives u) (h : u%18=9) :
    ∃ r : ℕ → ℕ, r 0=0 ∧ StrictMono r ∧
      (∀ i, nextU^[r i] u%18=9) ∧
      (∀ i j, r i+1≤j → nextU^[j] u%2=0 → nextU^[j+1] u%2=1 → r (i+1)≤j+1) := by
  classical
  have p : 2≤u := by omega
  let go := fun b => Nat.find (s.returns p b)
  let r : ℕ → ℕ := Nat.rec 0 (fun _ b => go b)
  have adv (i : ℕ) : r (i+1)=go (r i) := rfl
  have step (i : ℕ) : r i < r (i+1) ∧ nextU^[r (i+1)] u%18=9 := by
    rw [adv]
    have a (j : ℕ) : j < go j ∧ nextU^[go j] u%18=9 := Nat.find_spec (s.returns p j)
    exact a (r i)
  refine ⟨r,rfl,strictMono_nat_of_lt_succ (fun i => (step i).1),?_,?_⟩
  · rintro (_|i)
    · exact h
    · exact (step i).2
  · intro i j ij x y
    rw [adv]
    have a (b : ℕ) (l : b < j+1) : go b ≤ j+1 :=
      Nat.find_min' (s.returns p b) ⟨l,(visit_iff s j).mpr ⟨x,y⟩⟩
    exact a (r i) (by omega)

end Collatz.RestartStudy
