import Collatz.FourRise.Size35
import Collatz.FourRise.Verify
import Collatz.FourRise.Attained
import Collatz.FourRise.SliceBatch

/-!
# Small inputs for the cycle certificate

A first rise of at most 13 odd steps from below 2^28 leaves an input
below 2^35 after at least one even step. For a longer rise, the starting
value plus one must be a multiple of 2^14. This leaves 16,384 inputs.
-/
namespace Collatz.FourRise

theorem cap35 : Cap 35 48 :=
  search_sound (t := Size35.table) (r := 35)
    ⟨by decide, by decide, by decide, Size35.inv, Size35.keys⟩ Size35.square

theorem sharp35 : Cap 35 48 ∧ Attained 35 48 :=
  ⟨cap35, attained_of_check (x := 29892804607) (by decide) (by decide) (by decide +kernel)⟩

private theorem shortFirst {x y a l : ℕ} (hx : x < 2^28) (b : Block x y a l)
    (short : a ≤ 13) : y < 2^35 := by
  have hb : ∀ i : Fin 14, 3^i.val * 2^28 < 2^i.val * 2^36 := by decide +kernel
  have hu : 3^a * (x+1) < 2^a * 2^36 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hx) (hb ⟨a,by omega⟩)
  rw [b.link] at hu
  have ht := Nat.lt_of_mul_lt_mul_left hu
  have hl : 2 ≤ 2^l := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ l from b.down)
  have hy := Nat.mul_le_mul_right y hl
  omega

namespace LargeFirst

def test (i : ℕ) := replay 4 61 (2^14 * (i+1) - 1)

open Slice

set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option Elab.async false

sliceCheck test count 16384 batchSize 256 as checked

end LargeFirst

theorem five28 (x : ℕ) (ho : x%2 = 1) (hx : x < 2^28) : steps 5 x ≤ 61 := by
  obtain ⟨l,b,hy⟩ := block ho
  by_cases ha : rise x ≤ 13
  · have ht := cap35 _ hy (shortFirst hx b ha)
    rw [steps]
    omega
  have hd : 2^14 ∣ x+1 := dvd_trans (Nat.pow_dvd_pow 2 (show 14 ≤ rise x by omega)) b.div
  obtain ⟨j,hj⟩ := hd
  have h := LargeFirst.checked (j-1) (Nat.zero_le _) (by omega)
  change replay 4 61 (2^14 * (j-1+1) - 1) = true at h
  rw [Nat.sub_add_cancel (show 1 ≤ j by omega), ← hj, Nat.add_sub_cancel] at h
  exact replay_sound h

end Collatz.FourRise
