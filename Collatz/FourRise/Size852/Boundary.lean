import Collatz.FourRise.Size532.Builder

/-!
# The early cutoffs below 2^852

Only inverse powers occur in the prefix checks. Generate these entries
separately from the final-two-rise directory and verify them in Lean.
-/
namespace Collatz.FourRise.Dyadic.Run852

set_option exponentiation.threshold 2000
open Lean Elab Term

elab "powers852%" : term => do
  let modulus : Nat := 1 <<< 1733
  let inv3 := (1 + (if 1733 % 2 == 0 then 2 else 1) * modulus) / 3
  let step := (2 * inv3) % modulus
  let mut inv : Nat := 0
  let mut u : Nat := 1
  for i in [0:881] do
    inv := inv + (u <<< (1733 * i))
    u := (u * step) % modulus
  return mkRawNatLit inv

noncomputable def top : Data := ⟨powers852%, 0, 0, 0, 0⟩

def early (t : Data) (i : ℕ) : Bool :=
  let a := i + 1
  let A := t.get 1733 a
  replay 3 870 (one 1733 A % 2 ^ 852) &&
    every (fun j => replay 3 870 (low 1733 A (j + 1) % 2 ^ 852)) (852 - (a + 1))

theorem early_sound {t : Data} (h : Slice.Done (early t) 0 852) :
    Front 852 870 1733 (t.get 1733) := by
  intro a ha ha'
  have hh := h (a - 1) (Nat.zero_le _) (by omega)
  simp only [early, Nat.sub_add_cancel ha, Bool.and_eq_true] at hh
  refine ⟨hh.1, ?_⟩
  intro l hl hl'
  have hz := every_at hh.2 (i := l - 1) (by omega)
  rw [Nat.sub_add_cancel hl] at hz
  exact hz

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

theorem inverse : checkInv top 1733 881 = true := by decide +kernel

def firstWinner : ℕ :=
  17351886029608134795308541241429144462301686432901530099577793578988992687148257355682945423884325463081039026101149444778740813288652075323288637646464323092278685751898865419033351339500632317293934008252370417847043643901039413634980598473975866148782079

theorem winner : firstWinner % 2 = 1 ∧ firstWinner < 2 ^ 852 ∧
    LongPrefix 852 firstWinner ∧ steps 4 firstWinner = 870 := by
  have ho : firstWinner % 2 = 1 := by decide +kernel
  obtain ⟨l, h, _⟩ := block ho
  have hl := h.down
  have hh : steps 2 firstWinner = 851 :=
    exactSteps_sound (by decide +kernel)
  simp only [steps, Nat.add_zero] at hh
  exact ⟨ho, by decide +kernel, ⟨l, h, by omega⟩, exactSteps_sound (by decide +kernel)⟩

theorem shifted {f : Nat → Bool} {lo hi : Nat}
    (h : Slice.Done (fun j => f (lo + j)) 0 (hi - lo)) : Slice.Done f lo hi := by
  intro i hl hh
  have ht := h (i - lo) (Nat.zero_le _) (by omega)
  change f (lo + (i - lo)) = true at ht
  rwa [Nat.add_sub_of_le hl] at ht

end Collatz.FourRise.Dyadic.Run852
