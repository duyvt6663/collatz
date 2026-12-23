import Collatz.FourRise.Size333.Boundary

/-!
# The early cutoffs below 2^532

Only inverse powers occur in the prefix checks. Generate these entries
separately from the final-two-rise directory and verify them in Lean.
-/
namespace Collatz.FourRise.Dyadic.Run532

set_option exponentiation.threshold 1100
open Lean Elab Term

elab "powers532%" : term => do
  let modulus : Nat := 1 <<< 1088
  let step := (2 * (1+2*modulus)) / 3
  let mut inv : Nat := 0
  let mut u : Nat := 1
  for i in [0:556] do
    inv := inv + (u <<< (1088*i))
    u := (u*step)%modulus
  return mkRawNatLit inv

noncomputable def top : Data := ⟨powers532%, 0, 0, 0, 0⟩

def early (t : Data) (i : ℕ) : Bool :=
  let a := i+1
  let A := t.get 1088 a
  replay 3 548 (one 1088 A % 2^532) &&
    every (fun j => replay 3 548 (low 1088 A (j+1) % 2^532)) (532-(a+1))

theorem early_sound {t : Data} (h : Slice.Done (early t) 0 532) :
    Front 532 548 1088 (t.get 1088) := by
  intro a ha ha'
  have hh := h (a-1) (Nat.zero_le _) (by omega)
  simp only [early, Nat.sub_add_cancel ha, Bool.and_eq_true] at hh
  refine ⟨hh.1, ?_⟩
  intro l hl hl'
  have hz := every_at hh.2 (i := l-1) (by omega)
  rw [Nat.sub_add_cancel hl] at hz
  exact hz

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

theorem inverse : checkInv top 1088 556 = true := by decide +kernel

def firstWinner : ℕ :=
  3936743121448827439185083909987516717422928178187918558518432675961135343724431256826174416788714231519443134002148566527883670471397219971879441658481733533695

/-- It already has 541 odd steps in its first two rises alone. -/
theorem winner : firstWinner % 2 = 1 ∧ firstWinner < 2^532 ∧
    LongPrefix 532 firstWinner ∧ steps 4 firstWinner = 548 := by
  have ho : firstWinner % 2 = 1 := by decide +kernel
  obtain ⟨l,h,_⟩ := block ho
  have hh : steps 2 firstWinner = 541 :=
    exactSteps_sound (by decide +kernel)
  simp only [steps, Nat.add_zero] at hh
  exact ⟨ho, by decide +kernel, ⟨l,h,by omega⟩, exactSteps_sound (by decide +kernel)⟩

theorem shifted {f : Nat → Bool} {lo hi : Nat}
    (h : Slice.Done (fun j => f (lo+j)) 0 (hi-lo)) : Slice.Done f lo hi := by
  intro i hl hh
  have ht := h (i-lo) (Nat.zero_le _) (by omega)
  change f (lo+(i-lo)) = true at ht
  rwa [Nat.add_sub_of_le hl] at ht

end Collatz.FourRise.Dyadic.Run532
