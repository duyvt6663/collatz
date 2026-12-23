import Collatz.FourRise.DyadicSearch
import Collatz.FourRise.Generate
import Collatz.FourRise.SliceBatch

/-!
# Reassembling independent checks for a dyadic band

Each piece is a proof on a half-open interval. Joining them requires
matching endpoints. The final result still uses the ordinary soundness
theorem. No manifest or batch size is part of the trust assumptions.
-/
namespace Collatz.FourRise.Dyadic.Pieces

open Slice
variable {N B W P m k r : Nat} {t : Data}

theorem fromEvery {f : Nat → Bool} {n : Nat}
    (h : Done f 0 n) : every f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [every, h n (by omega) (by omega), Bool.true_and]
    exact ih (fun i hl hh => h i hl (by omega))

theorem fromInterval {f : Nat → Bool} {lo hi : Nat}
    (h : Done f lo hi) : Dyadic.interval lo hi f = true := by
  apply fromEvery
  intro i _ hh
  simp only [valB_eq]
  exact h _ (by omega) (by omega)

/-- Row 0 covers zero. The next rows use b=3,...,m-1. -/
def keys (t : Data) (P m r j : Nat) : Bool :=
  let D := Nat.shiftLeft 1 (Nat.sub m r)
  bif Nat.beq j 0 then checkKey t m r D 0 else
    valB (Nat.add j 2) fun b =>
      let u := t.get P b
      every (fun i =>
        checkKey t m r D (Nat.mod (Nat.mul u (Nat.sub (Nat.shiftLeft 1 (Nat.add i 1)) 1))
          (Nat.shiftLeft 1 m))) (Nat.sub m b)

theorem directory (hm : 3 ≤ m) (h : Done (keys t P m r) 0 (m-2)) :
    checkKeys t P m r = true := by
  rw [checkKeys, valB_eq, Bool.and_eq_true]
  refine ⟨h 0 (by omega) (by omega), fromEvery ?_⟩
  intro j _ hj
  change j < m-3 at hj
  have he : Nat.beq (j+1) 0 = false := by
    exact Bool.eq_false_iff.mpr fun hp => (Nat.succ_ne_zero j) (Nat.eq_of_beq_eq_true hp)
  have hh := h (j+1) (by omega) (by omega)
  simp only [keys, he, cond_false] at hh
  exact hh

def volume (N W : Nat) := Dyadic.count N W * N * (4*W-1)

/-- Decode a tuple by first recovering the fall, then the two rise indices.
The two Boolean guards discard padding outside the required triangle. -/
def atCell (t : Data) (N B P k r W j : Nat) : Bool :=
  let h := 4*W-1
  valB (j/h) fun q =>
  valB (q%N) fun s =>
  valB (1+W*(q/N)) fun a =>
  !(Nat.ble (a+1) s && Nat.ble s (N-2*W)) ||
    valB (j%h+1) fun l =>
      Nat.ble (N-s) l || cell t N B P k r W a s l

private theorem coords {x y n : Nat} (h : y < n) :
    (x*n+y)/n = x ∧ (x*n+y)%n = y := by
  have hn : 0 < n := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt h, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

theorem rows (h : Done (atCell t N B P k r W) 0 (volume N W)) :
    Done (row t N B P k r W) 0 (Dyadic.count N W) := by
  intro i _ hi
  apply fromInterval
  intro s h₁ h₂
  apply fromInterval
  intro l h₃ h₄
  have hs : s < N := by omega
  have hl : l-1 < 4*W-1 := by omega
  let q := i*N+s
  have bound {x y n z : Nat} (hx : x < z) (hy : y < n) : x*n+y < z*n := by
    have := Nat.mul_le_mul_right n hx
    rw [Nat.succ_mul] at this
    omega
  have hq : q < Dyadic.count N W*N := bound hi hs
  have ok := h (q*(4*W-1)+(l-1)) (Nat.zero_le _) (bound hq hl)
  obtain ⟨e₁,e₂⟩ := coords (x := q) hl
  obtain ⟨e₃,e₄⟩ := coords (x := i) hs
  have ef : Nat.ble (N-s) l = false :=
    Bool.eq_false_iff.mpr fun he => by have := Nat.le_of_ble_eq_true he; omega
  simp only [atCell, valB_eq] at ok
  rw [e₁, e₂] at ok
  unfold q at ok
  rw [e₃, e₄, Nat.sub_add_cancel h₃, Nat.ble_eq.mpr h₁, Nat.ble_eq.mpr (show s ≤ N-2*W by omega),
      Bool.true_and, Bool.not_true, Bool.false_or, ef, Bool.false_or] at ok
  exact ok

theorem finish (hw : 0 < W) (hm : 3 ≤ k-(W-1)) (hr : r ≤ k-(W-1))
    (hn : N+(W-1) ≤ r+2*W)
    (dir : Done (keys t P (k-(W-1)) r) 0 (k-(W-1)-2))
    (body : Done (atCell t N B P k r W) 0 (volume N W)) :
    Band N B P k (t.get P) W :=
  band_of_rows hw hr hn (directory hm dir) (rows body)

end Collatz.FourRise.Dyadic.Pieces
