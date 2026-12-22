import Collatz.FourRise.Dyadic
import Collatz.FourRise.Slice

/-!
# Executable checks for the reduced four-rise certificate

The same inverse table supplies every scale. Only the directory of
possible final two rises needs to change with the scale. Its validation
includes the two bins that can occur when the unknown start is added.
-/
namespace Collatz.FourRise.Dyadic

variable {N B P k M W f r a l s Z S C : ℕ} {t : Data}

def interval (lo hi : ℕ) (p : ℕ → Bool) := every (fun j => valB (lo+j) p) (hi-lo)

private theorem atPoint {lo hi i : ℕ} {p : ℕ → Bool}
    (h : interval lo hi p = true) (hl : lo ≤ i) (hh : i < hi) : p i = true := by
  have hi' := every_at h (i := i-lo) (by omega)
  rwa [valB_eq, Nat.add_sub_of_le hl] at hi'

def query (t : Data) (N B P m r W Z S f : ℕ) :=
  valB ((((Z >>> f) + (2^P-S)) >>> r) &&& (2^(m-r)-1)) fun i =>
    !t.active i || t.run m i (fun C =>
      let z := candidate P m Z S f C
      Nat.ble (2^(N+(W-1))) z || restore N B (W-1) z)

private theorem residue (hc : C < 2^k) :
    candidate P k Z S f C + 2^f*C ≡ Z+2^f*(2^P-S) [MOD 2^f*2^k] := by
  unfold candidate
  rw [Nat.mul_comm (2^k)]
  apply ((Nat.mod_modEq _ _).add_right _).trans
  rw [show Z+(2^P-S+(2^k-C))*2^f + 2^f*C =
      Z+2^f*(2^P-S) + 2^f*((2^k-C)+C) by ring, Nat.sub_add_cancel hc.le]
  exact Nat.add_mod_right _ _

private theorem query_sound (h : checkKeys t P k r = true)
    (hr : r ≤ k) (hw : N+(W-1) ≤ r+f)
    (ok : query t N B P k r W Z S f = true)
    (hc : Key k (t.get P) C) (hz : candidate P k Z S f C < 2^(N+(W-1))) :
    restore N B (W-1) (candidate P k Z S f C) = true := by
  have hl := lookup h hc hr hz hw (residue hc.bound)
  have ht := hl
  simp only [Data.contains, Bool.and_eq_true] at ht
  rw [query, valB_eq, ht.1, Bool.not_true, Bool.false_or] at ok
  have hh := Data.run_sound hl ok
  rcases (Bool.or_eq_true _ _).mp hh with bad | good
  · exact False.elim (hz.not_ge (Nat.le_of_ble_eq_true bad))
  · exact good

def cell (t : Data) (N B P k r W a s l : ℕ) : Bool :=
  let S := t.get P s
  let Z := base P (t.get P a) S l
  let T := W-1
  let M := N+T
  let near := decide (N-s < 4*W+T)
  (!near || restore N B T (Z % 2^M)) &&
    interval (max (l+1) (2*W)) (bif near then M-s else 4*W)
      (query t N B P (k-T) r W Z S)

def row (t : Data) (N B P k r W i : ℕ) : Bool :=
  let a := 1+W*i
  interval (a+1) (N-2*W+1) fun s =>
    interval 1 (min (4*W) (N-s)) (cell t N B P k r W a s)

def count (N W : ℕ) := (N-2*W-1+(W-1))/W

def checked (t : Data) (N B P k r W : ℕ) :=
  decide (r ≤ k-(W-1)) && decide (N+(W-1) ≤ r+2*W) &&
  checkKeys t P (k-(W-1)) r && every (row t N B P k r W) (count N W)

theorem band_of_rows (hw : 0 < W) (hr : r ≤ k-(W-1)) (hn : N+(W-1) ≤ r+2*W)
    (keys : checkKeys t P (k-(W-1)) r = true)
    (ok : Slice.Done (row t N B P k r W) 0 (count N W)) :
    Band N B P k (t.get P) W := by
  intro a s l ha hi hs hN hl hl' hsl
  let i := (a-1)/W
  have he : W*i = a-1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hi)
  have hlim : i < count N W := by
    unfold count
    apply (Nat.le_div_iff_mul_le hw).mpr
    rw [Nat.succ_mul, Nat.mul_comm i]
    omega
  have h := ok i (Nat.zero_le _) hlim
  simp only [row, he, show 1+(a-1) = a by omega] at h
  have h' := atPoint h (i := s) hs (by omega)
  have h'' := atPoint h' (i := l) hl (by omega)
  simp only [cell, Bool.and_eq_true] at h''
  have guard : strip N W s → decide (N-s < 4*W+(W-1)) = true := by
    intro hstrip
    unfold strip at hstrip
    exact decide_eq_true hstrip
  constructor
  · intro hstrip
    have test := h''.1
    rw [guard hstrip, Bool.not_true, Bool.false_or] at test
    exact test
  intro f hfl hfw hfs hhi C hc z hC
  have hupper : f < (bif decide (N-s < 4*W+(W-1)) then N+(W-1)-s else 4*W) := by
    cases he' : decide (N-s < 4*W+(W-1))
    · have hsmall : f < 4*W := hhi.resolve_right (fun hz => by rw [guard hz] at he'; contradiction)
      exact hsmall
    · change f < N+(W-1)-s
      omega
  exact query_sound keys hr (by omega) (atPoint h''.2 (by omega) hupper) hc hC

theorem checked_sound (hw : 0 < W) (ok : checked t N B P k r W = true) :
    Band N B P k (t.get P) W := by
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact band_of_rows hw ok.1.1.1 ok.1.1.2 ok.1.2 (fun _ _ hi => every_at ok.2 hi)

theorem front_sound (ok : Slice.Done (Slice.front t N B) 0 N) :
    Front N B (N+(B+2)) (t.get (N+(B+2))) := by
  intro a ha ha'
  have hh := ok (a-1) (Nat.zero_le _) (by omega)
  simp only [Slice.front, Nat.sub_add_cancel ha, Bool.and_eq_true] at hh
  refine ⟨hh.1, ?_⟩
  intro l hl hl'
  have h := every_at hh.2 (i := l-1) (by omega)
  rw [Nat.sub_add_cancel hl] at h
  exact h

end Collatz.FourRise.Dyadic
