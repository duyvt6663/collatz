import Collatz.FourRise.Lookup

/-!
# A search over just the first two rises

The left side X is the lifted residue after the second fall,
represented as Z + (W shifted left by f), where f is the combined
length of the two falls. The candidate input for a tail C is the
least residue of X - (C shifted left by f) modulo 2^(k+f).
-/
namespace Collatz.FourRise

def visit (B bound M Z W f C : Nat) :=
  let x := (Nat.mod (Nat.add Z (Nat.shiftLeft (Nat.add W (Nat.sub M C)) f))
    (Nat.shiftLeft M f))
  Nat.ble bound x || replay 3 B x

def probe (t : Data) (B k r mask bound M Z W f : Nat) :=
  valB (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight Z f) W) r) mask) fun i =>
    !t.active i || t.run k i (visit B bound M Z W f)

/-- Query the bitmap for one total fall length. -/
def possible (t : Data) (r mask Z W f : Nat) :=
  Nat.land (slab t.present
    (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight Z f) W) r) mask)) 1

/-- Test eight consecutive positions before reading any full directory rows. -/
def allClear (g : Nat → Nat) (i : Nat) :=
  Nat.beq (Nat.add
    (Nat.add (Nat.add (g (Nat.add i 0)) (g (Nat.add i 1)))
      (Nat.add (g (Nat.add i 2)) (g (Nat.add i 3))))
    (Nat.add (Nat.add (g (Nat.add i 4)) (g (Nat.add i 5)))
      (Nat.add (g (Nat.add i 6)) (g (Nat.add i 7))))) 0

/-- Round up to a multiple of eight. Extra tests cannot invalidate coverage. -/
def testRange (t : Data) (B k r mask bound M Z W start n : Nat) :=
  every (fun u =>
    valB (Nat.add start (Nat.mul 8 u)) fun i =>
      allClear (possible t r mask Z W) i ||
        every (fun v => valB (Nat.add i v)
          (probe t B k r mask bound M Z W)) 8) (Nat.div (Nat.add n 7) 8)

def withSecond (t : Data) (N B k r mask bound M P R A l a c : Nat) :=
  valB (Nat.add a c) fun s =>
  let S := (t.get P s)
  let W := (Nat.sub R S)
  let Z := (Nat.add (Nat.add A (Nat.sub R 1))
    (Nat.shiftLeft (Nat.add (Nat.sub R A) S) l))
  replay 3 B (Nat.mod Z bound) &&
  testRange t B k r mask bound M Z W (Nat.add l 1) (Nat.sub (Nat.sub N s) (Nat.add l 1))

def withFall (t : Data) (N B k r mask bound M P R A a l : Nat) :=
  replay 3 B (Nat.mod (Nat.add (Nat.add A (Nat.sub R 1))
    (Nat.shiftLeft (Nat.sub R A) l)) bound) &&
  every (fun j => withSecond t N B k r mask bound M P R A l a (j+1))
    (Nat.sub N (Nat.add (Nat.add a l) 1))

/-- In row a, column zero checks the first cutoff. The positive columns
are the possible first falls l, restricted to a+l < N. -/
def cell (t : Data) (N B k r mask bound M P R j : Nat) :=
  valB (Nat.add (Nat.div j N) 1) fun a =>
  valB (Nat.mod j N) fun l =>
    let A := t.get P a
    bif Nat.beq l 0 then
      replay 3 B (Nat.mod (Nat.add A (Nat.sub R 1)) bound)
    else Nat.ble N (Nat.add a l) || withFall t N B k r mask bound M P R A a l

def atIndex (t : Data) (N B r j : Nat) :=
  valB (Nat.add B 2) fun k =>
  valB (Nat.add N k) fun P =>
  valB (Nat.shiftLeft 1 P) fun R =>
  valB (Nat.shiftLeft 1 N) fun bound =>
  valB (Nat.shiftLeft 1 k) fun M =>
  valB (Nat.sub (Nat.shiftLeft 1 (Nat.sub k r)) 1) fun mask =>
    cell t N B k r mask bound M P R j

/-- Restrict to a half-open interval of the N×N square. -/
def search (t : Data) (N B r lo hi : Nat) :=
  every (fun j => valB (Nat.add lo j) (atIndex t N B r)) (Nat.sub hi lo)

def Region (t : Data) (N B r lo hi : Nat) : Prop :=
  ∀ j : Nat, lo ≤ j → j < hi → atIndex t N B r j = true

theorem region_of_search {t : Data} {N B r lo hi : Nat}
    (ok : search t N B r lo hi = true) : Region t N B r lo hi := by
  intro j hl hh
  unfold search at ok
  have res := every_at ok (i := j-lo) (by change j-lo < hi-lo; omega)
  rw [valB_eq, show Nat.add lo (j-lo) = j from Nat.add_sub_of_le hl] at res
  exact res

theorem Region.append {t : Data} {N B r lo mid hi : Nat}
    (a : Region t N B r lo mid) (b : Region t N B r mid hi) :
    Region t N B r lo hi := by
  intro i hl hh
  rcases Nat.lt_or_ge i mid with h | h
  · exact a i hl h
  · exact b i h hh

end Collatz.FourRise
