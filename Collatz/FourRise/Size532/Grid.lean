import Collatz.FourRise.Size532.Codes
import Collatz.FourRise.Size532.Windows

/-!
# Check compressed directories and the normalized windows

A code is checked twice, once for each possible high bin. The scan
reconstructs the full key before testing a candidate. The grid below
has one entry per representative, second rise total and first fall.
-/
namespace Collatz.FourRise.Dyadic.Windows

open Slice
set_option maxHeartbeats 1200000

variable {t : Data} {N B m P k G L T U r a s l f W Z S C : ℕ}

def codes (t : Data) (P k r j : Nat) :=
  let test := checkCode t P (2^k) r (2^(k-r))
  bif Nat.beq j 0 then test 0 0 else
    let b := j+2
    let u := t.get P b
    every (fun i =>
      let e := i+1
      test (b+1024*e) ((u*(2^e-1))%2^k)) (k-b)

private theorem atKey (ok : Done (codes t P k r) 0 (k-2))
    (hk : 3 ≤ k) (hc : Key k (t.get P) C) :
    ∃ tag, checkCode t P (2^k) r (2^(k-r)) tag C = true := by
  rcases hc with rfl | ⟨b,e,hb,hk',he,hle,rfl⟩
  · exact ⟨0, ok 0 (by omega) (by omega)⟩
  have ht := ok (b-2) (by omega) (by omega)
  have hne : Nat.beq (b-2) 0 = false := Bool.eq_false_iff.mpr fun h => by
    have := Nat.eq_of_beq_eq_true h
    omega
  simp only [codes, hne, cond_false, Nat.sub_add_cancel (show 2 ≤ b by omega)] at ht
  have hi := every_at ht (i := e-1) (by omega)
  rw [Nat.sub_add_cancel he] at hi
  exact ⟨_,hi⟩

def probe (t : Data) (N B P m r T bound Z W f : Nat) :=
  valB (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight Z f) W) r) (2^(m-r)-1)) fun i =>
    !t.active i || t.run 20 i (fun code =>
      let C := decode t P (2^m) code
      let z := Nat.mod (Nat.add Z (Nat.shiftLeft (Nat.add W (Nat.sub (2^m) C)) f))
        (Nat.shiftLeft (2^m) f)
      Nat.ble bound z || restore N B T z)

private theorem residue (hc : C < 2^k) :
    candidate P k Z S f C + 2^f*C ≡ Z+2^f*(2^P-S) [MOD 2^f*2^k] := by
  unfold candidate
  rw [Nat.mul_comm (2^k)]
  apply ((Nat.mod_modEq _ _).add_right _).trans
  rw [show Z+(2^P-S+(2^k-C))*2^f + 2^f*C =
      Z+2^f*(2^P-S) + 2^f*((2^k-C)+C) by ring, Nat.sub_add_cancel hc.le]
  exact Nat.add_mod_right _ _

private theorem hit (ok : Done (codes t P m r) 0 (m-2))
    (hm : 3 ≤ m) (hr : r ≤ m) {M : Nat} (hs : M ≤ r+f)
    (hp : probe t N B P m r T (2^M) Z (2^P-S) f = true)
    (hc : Key m (t.get P) C) (hx : candidate P m Z S f C < 2^M) :
    restore N B T (candidate P m Z S f C) = true := by
  obtain ⟨tag,htag⟩ := atKey ok hm hc
  have hh := packed htag hc hr hx hs (residue hc.bound)
  have act := hh
  simp only [Data.contains, Bool.and_eq_true] at act
  have eq := Nat.eq_of_beq_eq_true ((Bool.and_eq_true _ _).mp htag).1
  have ia : t.active (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight Z f) (2^P-S)) r)
      (2^(m-r)-1)) = true := act.1
  rw [probe, valB_eq, ia, Bool.not_true, Bool.false_or] at hp
  have h := Data.run_sound hh hp
  change (Nat.ble (2^M)
      ((Z+((2^P-S+(2^m-decode t P (2^m) tag)) <<< f)) % ((2^m) <<< f)) ||
    restore N B T ((Z+((2^P-S+(2^m-decode t P (2^m) tag)) <<< f)) % ((2^m) <<< f))) = true at h
  rw [eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq] at h
  rcases (Bool.or_eq_true _ _).mp h with bad | good
  · exact False.elim (hx.not_ge (Nat.le_of_ble_eq_true bad))
  · exact good

def cell (t : Data) (N B P k L U T G r a s l : Nat) :=
  let S := t.get P s
  let Z := base P (t.get P a) S l
  let M := width N G s l
  (Nat.ble U (M-s) || restore N B T (Z % 2^M)) &&
    Slice.interval (probe t N B P (k-T) r T (2^M) Z (2^P-S)) (max (l+1) L) (min U (M-s))

def representatives (N T : Nat) := (N-2+T)/(T+1)
def volume (N T U : Nat) := representatives N T * N * (min U N - 1)

def grid (t : Data) (N B P k L U T G r j : Nat) :=
  let h := min U N-1
  valB (j/h) fun q =>
  valB (q%N) fun s =>
  valB (1+(T+1)*(q/N)) fun a =>
  !(Nat.ble (a+1) s) ||
    valB (j%h+1) fun l =>
      Nat.ble (N-s) l || cell t N B P k L U T G r a s l

private theorem coords {x y n : Nat} (h : y < n) :
    (x*n+y)/n = x ∧ (x*n+y)%n = y := by
  have hn : 0 < n := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt h, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

theorem finish (hk : 3 ≤ k-T) (hr : r ≤ k-T) (hn : N+G ≤ r+L)
    (dir : Done (codes t P (k-T) r) 0 (k-T-2))
    (body : Done (grid t N B P k L U T G r) 0 (volume N T U)) :
    Band N B P k L U T G (t.get P) := by
  intro a s l ha ha' hs hl hl' hsl
  let i := (a-1)/(T+1)
  have he : (T+1)*i = a-1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha')
  have hi : i < representatives N T := by
    unfold representatives
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos T)).mpr
    rw [Nat.succ_mul, Nat.mul_comm i, show T.succ*i = a-1 from he]
    omega
  let h := min U N - 1
  let q := i*N+s
  have hsn : s < N := by omega
  have hll : l-1 < h := by unfold h; omega
  have bound {x y n z : Nat} (hx : x < z) (hy : y < n) : x*n+y < z*n := by
    have := Nat.mul_le_mul_right n hx
    rw [Nat.succ_mul] at this
    omega
  have hq : q < representatives N T*N := bound hi hsn
  have ok := body (q*h+(l-1)) (Nat.zero_le _) (bound hq hll)
  obtain ⟨e₁,e₂⟩ := coords (x := q) hll
  obtain ⟨e₃,e₄⟩ := coords (x := i) hsn
  have ef : Nat.ble (N-s) l = false :=
    Bool.eq_false_iff.mpr fun h => by have := Nat.le_of_ble_eq_true h; omega
  simp only [grid, valB_eq] at ok
  unfold h at e₁ e₂ ok
  rw [e₁, e₂] at ok
  unfold q at ok
  rw [e₃, e₄, he, Nat.add_sub_of_le ha, Nat.sub_add_cancel hl,
      Nat.ble_eq.mpr hs, Bool.not_true, Bool.false_or, ef, Bool.false_or] at ok
  simp only [cell, Bool.and_eq_true] at ok
  have hm : width N G s l ≤ N+G := by unfold width; omega
  constructor
  · intro hh
    rcases (Bool.or_eq_true _ _).mp ok.1 with bad|good
    · exact False.elim (hh.not_ge (Nat.le_of_ble_eq_true bad))
    · exact good
  intro f hl' hf hf' hm' C hc z hz
  have hp := of_interval ok.2 f (by omega) (by omega)
  exact hit dir hk hr (by omega) hp hc hz

end Collatz.FourRise.Dyadic.Windows
