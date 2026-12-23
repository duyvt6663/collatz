import Collatz.FourRise.Size38
import Collatz.FourRise.Verify
import Collatz.FourRise.Attained
import Collatz.FourRise.SliceBatch

/-!
# Six rises below 2^29

If the first two rises have sum at most 18, the next odd input is below
2^38, where four more rises contribute at most 51. Otherwise either the
first rise is already long, or the first rise and fall determine the
start modulo at least 2^20. Replay every lift below the original cutoff.
-/

namespace Collatz.FourRise

theorem cap38 : Cap 38 51 :=
  search_sound (t := Size38.table) (r := 38)
    ⟨by decide, by decide, by decide, Size38.inv, Size38.keys⟩ Size38.square

theorem sharp38 : Cap 38 51 ∧ Attained 38 51 :=
  ⟨cap38, attained_of_check (x := 245444180127) (by decide) (by decide) (by decide +kernel)⟩

namespace Six

private theorem fall {x y a l : ℕ} (b : Block x y a l) :
    2^a * (2*y+1) ≤ 3^a * (x+1) := by
  rw [b.link, Nat.add_comm 1]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul_right y (Nat.pow_le_pow_right (n := 2) (by decide) b.down)) le_rfl)

private theorem afterTwo {x y z a c l d : ℕ} (hx : x < 2^29)
    (b : Block x y a l) (b' : Block y z c d) (hs : a+c ≤ 18) : z < 2^38 := by
  have h₁ : 2^a * (2*(y+1)) ≤ 3^a * (x+2) := by
    rw [show 2*(y+1) = 2*y+1+1 by omega, show x+2 = x+1+1 by omega,
      Nat.mul_add (2^a) _ 1, Nat.mul_add (3^a) _ 1, Nat.mul_one, Nat.mul_one]
    exact Nat.add_le_add (fall b) (Nat.pow_le_pow_left (by decide) a)
  have h₂ : 2^c * (2*z) ≤ 3^c * (y+1) :=
    le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) (fall b')
  have ht : ∀ i : Fin 19, 3^i.val * (2^29+1) < 2^i.val * 4 * 2^38 := by decide +kernel
  suffices hu : 2^(a+c)*4*z < 2^(a+c)*4*2^38 from Nat.lt_of_mul_lt_mul_left hu
  calc
    2^(a+c)*4*z = 2^a * (2 * (2^c * (2*z))) := by rw [pow_add]; ring
    _ ≤ 2^a * (2 * (3^c * (y+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₂)
    _ = 3^c * (2^a * (2*(y+1))) := by ring
    _ ≤ 3^c * (3^a * (x+2)) := Nat.mul_le_mul_left _ h₁
    _ = 3^(a+c) * (x+2) := by rw [pow_add]; ring
    _ ≤ 3^(a+c) * (2^29+1) := Nat.mul_le_mul_left _ (by omega)
    _ < 2^(a+c)*4*2^38 := ht ⟨a+c,by omega⟩

noncomputable def lifts (a l : ℕ) : Bool :=
  let m := min 29 (19+l)
  let r := low 91 (Size38.table.get 91 a) l % 2^m
  every (fun j => replay 5 69 (r + 2^m*j)) (2^(29-m))

noncomputable def row (i : ℕ) : Bool :=
  let a := i+1
  replay 5 69 (one 91 (Size38.table.get 91 a) % 2^29) &&
    every (fun j => lifts a (j+1)) (29-(a+1))

def longFirst (j : ℕ) := replay 5 69 (2^19*(j+1)-1)

open Slice

set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option Elab.async false

sliceCheck longFirst count 1024 batchSize 128 as checkedFirst
sliceCheck row count 18 batchSize 1 as checkedRows

private theorem large {x y z a c l d : ℕ} (hx : x < 2^29)
    (b : Block x y a l) (b' : Block y z c d) (hs : 19 ≤ a+c) :
    steps 6 x ≤ 69 := by
  by_cases ha : 19 ≤ a
  · obtain ⟨j,hj⟩ := dvd_trans (Nat.pow_dvd_pow 2 ha) b.div
    have h := checkedFirst (j-1) (Nat.zero_le _) (by omega)
    change replay 5 69 (2^19 * (j-1+1) - 1) = true at h
    rw [Nat.sub_add_cancel (show 1 ≤ j by omega), ← hj, Nat.add_sub_cancel] at h
    exact replay_sound h
  have hr := checkedRows (a-1) (Nat.zero_le _) (by have := b.up; omega)
  simp only [row, Nat.sub_add_cancel b.up, Bool.and_eq_true] at hr
  have tab := checkInv_sound Size38.inv
  by_cases hl : 29 ≤ a+l
  · rw [tab.endOne (by decide) (by decide) hx b (by omega) hl]
    exact replay_sound hr.1
  have hh := every_at hr.2 (i := l-1) (by have := b.down; omega)
  rw [Nat.sub_add_cancel b.down] at hh
  let m := min 29 (19+l)
  have hm : m ≤ 29 := Nat.min_le_left _ _
  have hv : 2^l * (Size38.table.get 91 a * (y+1)) ≡ 0 [MOD 2^m] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    apply dvd_trans (Nat.pow_dvd_pow 2 (show m ≤ l+(a+c) by unfold m; omega))
    rw [pow_add, pow_add]
    exact Nat.mul_dvd_mul (dvd_refl _) (Nat.mul_dvd_mul (tab.div (by decide) (by omega)) b'.div)
  have ht := ((tab.firstLow b (by omega)).of_dvd
    (Nat.pow_dvd_pow 2 (show m ≤ 91 by omega))).trans (hv.add_left _)
  rw [Nat.add_zero] at ht
  have hj : x / 2^m < 2^(29-m) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mpr
    rwa [← pow_add, Nat.sub_add_cancel hm]
  unfold lifts at hh
  have h := every_at hh hj
  change x % 2^m = low 91 (Size38.table.get 91 a) l % 2^m at ht
  change replay 5 69 (low 91 (Size38.table.get 91 a) l % 2^m + 2^m*(x/2^m)) = true at h
  rw [← ht, Nat.mod_add_div] at h
  exact replay_sound h

theorem bound (x : ℕ) (ho : x%2 = 1) (hx : x < 2^29) : steps 6 x ≤ 69 := by
  obtain ⟨l,b,hy⟩ := block ho
  obtain ⟨d,b',hz⟩ := block hy
  by_cases hs : rise x + rise (next x) ≤ 18
  · have h := cap38 _ hz (afterTwo hx b b' hs)
    rw [steps, steps]
    omega
  exact large hx b b' (by omega)

end Six

theorem six29 (x : ℕ) (ho : x%2 = 1) (hx : x < 2^29) : steps 6 x ≤ 69 :=
  Six.bound x ho hx

end Collatz.FourRise
