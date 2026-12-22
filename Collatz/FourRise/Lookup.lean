import Collatz.FourRise.Compute

/-!
# Finite tables for the four-rise search

Each data field may be supplied by an untrusted generator. The checks
validate all inverses and prove containment of all required tail keys.
Extra entries only increase the amount of work to be checked.
-/
namespace Collatz.FourRise

structure Data where
  inv : Nat
  present : Nat
  offsets : Nat
  values : Nat
  drop : Nat

/-- Test a predicate on the half-open interval [0,n). -/
def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => f i && every f i

theorem every_at {n i : Nat} {f : Nat → Bool} (h : every f n = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [every, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

def Data.get (t : Data) (P i : Nat) :=
  Nat.mod (Nat.shiftRight t.inv (Nat.mul P i)) (Nat.shiftLeft 1 P)

/-- Cut rows from aligned pages. -/
def slab (z i : Nat) :=
  match Nat.add 1 (Nat.shiftRight i 13) with
  | 0 => 0
  | j+1 =>
    Nat.shiftRight
      (Nat.land (Nat.shiftRight z (Nat.shiftLeft j 13))
        (Nat.sub (Nat.shiftLeft 1 16384) 1)) (Nat.land i 8191)

/-- Each directory slot encodes a bit offset and a ten-bit count. -/
def Data.slot (t : Data) (i : Nat) :=
  Nat.land (slab t.offsets (Nat.mul 40 (Nat.shiftRight i t.drop))) 1099511627775

def Data.active (t : Data) (i : Nat) :=
  Nat.beq (Nat.land (slab t.present i) 1) 1

def scan (k mask : Nat) (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | j+1, z =>
    f (Nat.land z mask) &&
      scan k mask f j (Nat.shiftRight z k)

def Data.run (t : Data) (k i : Nat) (f : Nat → Bool) :=
  valB (t.slot i) fun slot =>
    scan k (Nat.sub (Nat.shiftLeft 1 k) 1) f (Nat.land slot 1023)
      (slab t.values (Nat.shiftRight slot 10))

def Data.contains (t : Data) (k i c : Nat) :=
  t.active i && !(t.run k i fun a => !Nat.beq a c)

def checkKey (t : Data) (k r m c : Nat) :=
  valB (Nat.shiftRight c r) fun i =>
  t.contains k i c && t.contains k (Nat.mod (Nat.add i 1) m) c

/-- Here P is the inverse precision, k the tail precision and r the
number of bits omitted in the directory index. -/
def checkKeys (t : Data) (P k r : Nat) :=
  valB (Nat.shiftLeft 1 (Nat.sub k r)) fun m =>
  checkKey t k r m 0 &&
  every (fun j =>
    valB (Nat.add j 3) fun b =>
    let u := (t.get P b)
    every (fun i =>
      checkKey t k r m (Nat.mod (Nat.mul u (Nat.sub (Nat.shiftLeft 1 (Nat.add i 1)) 1))
        (Nat.shiftLeft 1 k))) (Nat.sub k b)) (Nat.sub k 3)

def checkInv (t : Data) (P k : Nat) :=
  every (fun i =>
    Nat.beq (Nat.mod (Nat.mul (Nat.pow 3 i) (t.get P i)) (Nat.shiftLeft 1 P))
      (Nat.shiftLeft 1 i)) k

theorem scan_sound {k mask c n z : Nat} {f : Nat → Bool}
    (ha : scan k mask (fun a => !Nat.beq a c) n z = false)
    (hb : scan k mask f n z = true) : f c = true := by
  induction n generalizing z with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at ha hb
    simp only [Bool.and_eq_true] at hb
    by_cases he : Nat.beq (Nat.land z mask) c = true
    · rw [← Nat.eq_of_beq_eq_true he]
      exact hb.1
    · rw [Bool.eq_false_iff.mpr he] at ha
      exact ih ha hb.2

theorem Data.run_sound {t : Data} {k i c : Nat} {f : Nat → Bool}
    (ha : t.contains k i c = true)
    (hb : t.run k i f = true) : f c = true := by
  simp only [contains, Bool.and_eq_true, Bool.not_eq_true', run, valB_eq] at ha
  rw [run, valB_eq] at hb
  exact scan_sound ha.2 hb

end Collatz.FourRise
