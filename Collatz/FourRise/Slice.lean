import Collatz.FourRise.Search

/-!
# Filter three groups of possible second falls at a time

Fix the total s of the first two rises. For each offset i, a projection
of the tail keys can be shifted by the corresponding bits of the known
inverse S. The union handles all offsets at once. Each remaining candidate
goes through the exact congruence and then through direct evaluation.
-/
namespace Collatz.FourRise.Slice

/-- A packed directory of short (b,e) codes. The zero code represents C=0. -/
def decode (t : Data) (P M code : Nat) :=
  Nat.mod (Nat.mul (t.get P (Nat.land code 1023))
    (Nat.sub (Nat.shiftLeft 1 (Nat.shiftRight code 10)) 1)) M

def checkCode (t : Data) (P M r m code C : Nat) :=
  Nat.beq (decode t P M code) C &&
    valB (Nat.shiftRight C r) fun i =>
      t.contains 20 i code && t.contains 20 (Nat.mod (Nat.add i 1) m) code

/-- Index zero denotes the zero tail. The other rows start with b=14. The size condition on 3^13 rules out all smaller values. -/
def byKey (t : Data) (P k : Nat) (test : Nat → Nat → Bool) (j : Nat) :=
  bif Nat.beq j 0 then test 0 0 else
    let b := j+13
    let u := t.get P b
    every (fun i =>
      let e := i+1
      test (b+1024*e) ((u*(2^e-1))%2^k)) (k-b)

def codeRow (t : Data) (P k r : Nat) :=
  byKey t P k (checkCode t P (2^k) r (2^(k-r)))

def probeCode (t : Data) (N B P r mask Z W f : Nat) :=
  valB (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight Z f) W) r) mask) fun i =>
    !t.active i || t.run 20 i (fun code =>
      visit B (Nat.shiftLeft 1 N) (Nat.shiftLeft 1 (Nat.add B 2)) Z W f
        (decode t P (Nat.shiftLeft 1 (Nat.add B 2)) code))

def bindNat (x : Nat) (k : Nat → Nat) : Nat :=
  match Nat.add 1 x with
  | 0 => 0
  | j+1 => k j

def page (p z i : Nat) :=
  Nat.land (Nat.shiftRight z (Nat.shiftLeft i p))
    (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 p)) 1)

def smaller (p : Nat) (get : Nat → Nat) (i : Nat) :=
  bindNat (Nat.shiftRight i 5) fun h => page p (get h) (Nat.land i 31)

/-- Read bit i from the large bitmap in aligned pages. -/
def flag (z i : Nat) :=
  bindNat (Nat.shiftRight i 11) fun j =>
    Nat.land (Nat.shiftRight (smaller 11 (smaller 16 (page 21 z)) j)
      (Nat.land i 2047)) 1

/-- Validate a projection of every required key at bit position g. -/
def projection (t : Data) (P k g w z : Nat) :=
  byKey t P k (fun _ c =>
    Nat.beq (flag z (Nat.land (Nat.shiftRight c g) (2^w-1))) 1)

/-- Align the projected keys by adding the known high part of S. -/
def overlay (S mask : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | r, z::zs =>
    Nat.lor (Nat.shiftLeft z (Nat.land (Nat.shiftRight S r) mask))
      (overlay S mask (Nat.sub r 1) zs)

/-- Accommodate both carries and fold the high bits back into the ring. -/
def bitmap (S m r : Nat) (zs : List Nat) :=
  let z := overlay S (Nat.sub m 1) r zs
  let b := Nat.lor z (Nat.lor (Nat.shiftLeft z 1) (Nat.shiftLeft z 2))
  Nat.land (Nat.lor b (Nat.lor (Nat.shiftRight b m) (Nat.shiftRight b (Nat.add m m))))
    (Nat.sub (Nat.shiftLeft 1 m) 1)

def noBit (Z g H Q start : Nat) :=
  Nat.beq (flag Q (Nat.land (Nat.shiftRight Z (Nat.add start g)) H)) 0

def back (Z g H Q start dist : Nat) :=
  Nat.ble (Nat.add dist 2) start && valB (Nat.sub start dist) (noBit Z g H Q)

def forward (Z g H Q start dist : Nat) :=
  valB (Nat.add start dist) (noBit Z g H Q)

def scanFrom (t : Data) (N B P r mask Z W D start : Nat) :=
  every (fun j => valB (Nat.add start j) (probeCode t N B P r mask Z W)) D

/-- Three subintervals of length D. A true candidate in any subinterval
requires the aligned window and both overlapping windows, whenever the
earlier windows start at a valid fall length. -/
def atGroup (t : Data) (N B P r mask Z W D g H Q start : Nat) :=
  noBit Z g H Q start ||
    let twice := Nat.mul D 2
    let bm := back Z g H Q start D
    let bp := forward Z g H Q start D
    (bm || back Z g H Q start twice || scanFrom t N B P r mask Z W D start) &&
    (bm || bp || scanFrom t N B P r mask Z W D (Nat.add start D)) &&
    (bp || forward Z g H Q start twice ||
      scanFrom t N B P r mask Z W D (Nat.add start twice))

/-- Compute the second peak from the prescribed pair of rises and
replay only the last two blocks. -/
def edge (B s a l x : Nat) :=
  let E := Nat.sub
    (Nat.add (Nat.mul (Nat.pow 3 s) (Nat.add x 1))
      (Nat.shiftLeft (Nat.mul (Nat.pow 3 (Nat.sub s a))
        (Nat.sub (Nat.shiftLeft 1 l) 1)) a))
    (Nat.shiftLeft 1 (Nat.add s l))
  splitChecked E fun _ z => replay 1 (Nat.sub B s) z

def core (t : Data) (N B P r mask D g H Q s S R a l : Nat) :=
  let A := t.get P a
  let W := Nat.sub R S
  let Z := Nat.add (Nat.add A (Nat.sub R 1))
    (Nat.shiftLeft (Nat.add (Nat.sub R A) S) l)
  edge B s a l (Nat.mod Z (Nat.shiftLeft 1 N)) &&
    every (fun j => valB (Nat.add (Nat.add l 1) (Nat.mul (Nat.mul 3 D) j))
      (atGroup t N B P r mask Z W D g H Q))
        ((N-s-(l+1)+3*D-1)/(3*D))

/-- At fixed s=a+c, index the positive a,l with a<s and l<N-s. -/
def point (t : Data) (N B r D g : Nat) (zs : List Nat) (s j : Nat) :=
  let k := B+2
  let P := N+k
  let S := t.get P s
  let m := 2^(k-g)
  let Q := bitmap S m g zs
  valB (Nat.add (Nat.div j (N-s-1)) 1) fun a =>
  valB (Nat.add (Nat.mod j (N-s-1)) 1) fun l =>
    core t N B P r (2^(k-r)-1) D g (m-1) Q s S (2^P) a l

/-- The two cutoff cases before the second peak. -/
def front (t : Data) (N B i : Nat) :=
  let P := N+(B+2)
  let R := 2^P
  let a := i+1
  let A := t.get P a
  replay 3 B ((A+(R-1)) % 2^N) &&
      every (fun j =>
        replay 3 B ((A+(R-1) + 2^(j+1)*(R-A)) % 2^N)) (N-(a+1))

def Span (p : Nat → Prop) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → p i

def interval (f : Nat → Bool) (lo hi : Nat) :=
  every (fun j => valB (Nat.add lo j) f) (hi-lo)

def Done (f : Nat → Bool) := Span (fun i => f i = true)

theorem Span.append {p : Nat → Prop} {lo mid hi : Nat}
    (a : Span p lo mid) (b : Span p mid hi) : Span p lo hi := by
  intro i hl hh
  rcases Nat.lt_or_ge i mid with h|h
  · exact a i hl h
  · exact b i h hh

theorem Span.single {p : Nat → Prop} {a : Nat} (ok : p a) : Span p a (a+1) := by
  intro i hl hh
  rwa [show i = a by omega]

theorem of_interval {f : Nat → Bool} {lo hi : Nat}
    (ok : interval f lo hi = true) : Done f lo hi := by
  intro i hl hh
  have h := every_at ok (i := i-lo) (by omega)
  rw [valB_eq, show Nat.add lo (i-lo) = i from Nat.add_sub_of_le hl] at h
  exact h

theorem Done.append {f : Nat → Bool} {lo mid hi : Nat}
    (a : Done f lo mid) (b : Done f mid hi) : Done f lo hi := Span.append a b

def Line (t : Data) (N B r D g : Nat) (zs : List Nat) (s : Nat) :=
  Done (point t N B r D g zs s) 0 ((s-1)*(N-s-1))

def Layer (t : Data) (P k g : Nat) (zs : List Nat) (i : Nat) :=
  ∃ z, zs[i]? = some z ∧ Done (projection t P k (g-i) (k-g) z) 0 (k-13)

end Collatz.FourRise.Slice
