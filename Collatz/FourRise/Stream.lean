import Collatz.FourRise.Search

/-!
# A second evaluator for the four-rise conditions

This version reads short consecutive windows of the lifted residue at
once. Its table is carried in arrays. The proof that a successful run
implies the upper bound is in StreamSound. Executing the evaluator does
not itself add any theorem to the environment.
-/
namespace Collatz.FourRise.Stream

structure Table where
  inverses : Array Nat
  flags : ByteArray
  bins : Array (List Nat)
  drop : Nat

@[inline] def Table.get (t : Table) (i : Nat) := t.inverses[i]?.getD 0

@[inline] def Table.active (t : Table) (i : Nat) :=
  let index := i >>> 3
  if h : index < t.flags.size then
    Nat.beq ((t.flags[index].toNat >>> (i &&& 7)) &&& 1) 1
  else false

def Table.bin (t : Table) (i : Nat) := t.bins[i >>> t.drop]?.getD []

def Table.has (t : Table) (i c : Nat) :=
  t.active i && (t.bin i).any (fun a => a == c)

/-- The two separately truncated summands cost one additional carry.
Store c at i, i+1 and i+2, with wraparound. -/
def indexed (t : Table) (r m c : Nat) :=
  let i := c >>> r
  t.has i c && t.has ((i+1)%m) c && t.has ((i+2)%m) c

def keys (t : Table) (k r : Nat) :=
  let m := 2^(k-r)
  indexed t r m 0 &&
  every (fun j =>
    let b := j+3
    let u := t.get b
    every (fun i =>
      indexed t r m ((u * (2^(i+1)-1)) % 2^k)) (k-b)) (k-3)

def inverses (t : Table) (P k : Nat) :=
  every (fun i => decide (t.get i < 2^P) &&
    ((3^i * t.get i) % 2^P == 2^i)) k

/-- A piece of a short word, with at most 62 bits including the key.
The second argument of test is a full fall length. -/
@[specialize] def sweep (test : Nat → Nat → Bool) (v mask : Nat) :
    Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, word, f =>
    test ((word + v) &&& mask) f && sweep test v mask n (word >>> 1) (f+1)

/-- Slide the query over consecutive pieces. The mask keeps the low w bits. -/
@[inline] def pieces (test : Nat → Nat → Bool) (r w Z W start n : Nat) :=
  let m := 2^w
  let v := ((W >>> r) + 1) % m
  let span := 62-w
  every (fun j =>
    let i := j*span
    let f := start+i
    let word := (Z >>> (f+r)) % (2^62)
    sweep test v (m-1) (min span (n-i)) word f) ((n+span-1)/span)

@[inline] def testSlot (t : Table) (B bound M Z W i f : Nat) :=
  !t.active i || (t.bin i).all (visit B bound M Z W f)

def second (t : Table) (N B r w bound M R A a l c : Nat) :=
  let s := a+c
  let S := t.get s
  let W := R-S
  let Z := A + (R-1) + ((R-A+S) <<< l)
  replay 3 B (Z % bound) &&
    pieces (testSlot t B bound M Z W) r w Z W (l+1) (N-s-(l+1))

def fall (t : Table) (N B r w bound M R A a l : Nat) :=
  replay 3 B ((A + (R-1) + ((R-A) <<< l)) % bound) &&
  every (fun j => second t N B r w bound M R A a l (j+1)) (N-(a+l+1))

def first (t : Table) (N B r w bound M R a : Nat) :=
  let A := t.get a
  replay 3 B ((A+(R-1))%bound) &&
  every (fun j => fall t N B r w bound M R A a (j+1)) (N-(a+1))

def rows (t : Table) (N B r : Nat) :=
  let k := B+2
  every (fun j => first t N B r (k-r) (2^N) (2^k) (2^(N+k)) (j+1)) N

def check (t : Table) (N B r : Nat) :=
  let k := B+2
  decide (N < k ∧ r ≤ k ∧ N ≤ r+2 ∧ k-r < 62) &&
  inverses t (N+k) k && keys t k r && rows t N B r

end Collatz.FourRise.Stream
