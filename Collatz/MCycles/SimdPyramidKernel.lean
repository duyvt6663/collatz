/-!
# Zero-Mathlib Pure-Init `Nat.rec`-Only Parity-Tree & 96-Bit SIMD Kernel Engine

Every recursive definition (`repMask`, `buildCyl96`, `simd96Loop`, `prunedByPacked`,
`walkParityTree`) uses **strict top-level `0` / `n + 1` structural recursion on `Nat`**
(`Nat.rec` in Lean's C++ kernel — zero `WellFounded.fix`, zero `List`, zero `Prod`).
-/

namespace Collatz.MCycles.SimdPyramidKernel

def forceB (x : Nat) (k : Nat → Bool) : Bool :=
  match Nat.add 1 x with
  | 0 => false
  | y + 1 => k y

def forceN (x : Nat) (k : Nat → Nat) : Nat :=
  match Nat.add 1 x with
  | 0 => 0
  | y + 1 => k y

/-- Replicate `val` (initially of width `w` bits) `2^d` times. -/
def repMask : Nat → Nat → Nat → Nat
  | 0, val, _ => val
  | d + 1, val, w =>
    forceN (Nat.lor val (Nat.shiftLeft val w)) fun val2 =>
    forceN (Nat.shiftLeft w 1) fun w2 =>
    repMask d val2 w2

/-- Build a `2^d`-lane 96-bit cylinder block from `lane0` (`v + metaBits`) and `stepOdd = 3^j`:
lane `t` (`0 ≤ t < 2^d`) holds `(v + stepOdd * t) + metaBits`. -/
def buildCyl96 : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, lo, _, _, _ => lo
  | d + 1, lo, rep1, stepOdd, w =>
    forceN (Nat.lor lo (Nat.shiftLeft (Nat.add lo (Nat.mul stepOdd rep1)) w)) fun lo2 =>
    forceN (Nat.lor rep1 (Nat.shiftLeft rep1 w)) fun rep2 =>
    forceN (Nat.shiftLeft stepOdd 1) fun step2 =>
    forceN (Nat.shiftLeft w 1) fun w2 =>
    buildCyl96 d lo2 rep2 step2 w2

/-- Parallel 96-bit-lane `T₁` shortcut replay loop (`Nat.rec` only). -/
def simd96Loop (m1 mHalf mGuard mJK mJOver : Nat) : Nat → Nat → Bool
  | 0, S =>
    Nat.beq (Nat.land (Nat.shiftRight S 95) m1) m1 &&
    Nat.beq (Nat.land S mJOver) 0
  | fuel + 1, S =>
    if !(Nat.beq (Nat.land S mGuard) 0) then false
    else
      let done := Nat.land (Nat.shiftRight S 95) m1
      if Nat.beq done m1 then
        Nat.beq (Nat.land S mJOver) 0
      else
        let active := Nat.sub m1 done
        forceB (Nat.land (Nat.land S m1) active) fun actOdd =>
        forceB (Nat.add
          (Nat.add (Nat.land (Nat.shiftRight S 1) mHalf)
                   (Nat.land (Nat.add S actOdd)
                             (Nat.sub (Nat.shiftLeft actOdd 77) actOdd)))
          (Nat.add (Nat.land S mJK)
                   (Nat.add (Nat.mul 3 (Nat.shiftLeft actOdd 78))
                            (Nat.shiftLeft (Nat.land (Nat.shiftRight S 78)
                                                     (Nat.sub active actOdd)) 88)))) fun S' =>
        simd96Loop m1 mHalf mGuard mJK mJOver fuel S'

/-- Packed caps integer: `numCaps` 32-bit records `rc + (nc <<< 10) + (bc <<< 20)`
(10 bits each for `rc, nc, bc < 1024`), scanned strictly via `Nat.rec` with zero `List`/`Prod`! -/
def prunedByPacked (L vmax j B : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | cnt + 1, packed =>
    if Nat.beq packed 0 then false
    else
      let rc := Nat.land packed 1023
      let nc := Nat.land (Nat.shiftRight packed 10) 1023
      let bc := Nat.land (Nat.shiftRight packed 20) 1023
      if Nat.ble L rc &&
         Nat.ble (Nat.add j bc) (Nat.add B (Nat.sub rc L)) &&
         Nat.blt vmax (Nat.shiftLeft 1 nc) then
        true
      else
        forceB (Nat.shiftRight packed 30) fun rest =>
        prunedByPacked L vmax j B cnt rest

def isNodePruned (Q B vmax j k numCaps packedCaps : Nat) : Bool :=
  if Nat.ble Q k then
    Nat.ble j B
  else
    let L := Nat.sub Q k
    if Nat.beq L 1 && Nat.ble j B && Nat.blt vmax (Nat.shiftLeft 1 (Nat.sub B j)) then
      true
    else
      prunedByPacked L vmax j B numCaps packedCaps

/-- Top-level `Nat.rec` parity-tree walk (zero `WellFounded.fix`, zero `List`, zero `Prod`!). -/
def walkParityTree (bBits Q B fuel qLo qHi twoPow76 : Nat)
    (m1 mHalf mGuard mJK mJOver numCaps packedCaps : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, cLo, twoPowNi, v, p3j, j, k, p =>
    if Nat.ble qHi cLo || Nat.ble (Nat.add cLo 1) qLo then
      true
    else
      forceB (Nat.add v (Nat.mul p3j (Nat.sub twoPowNi 1))) fun vmax =>
      if isNodePruned Q B vmax j k numCaps packedCaps then
        true
      else if Nat.blt k Q && Nat.ble j B && Nat.ble fuel 255 &&
              Nat.blt vmax twoPow76 then
        forceB
          (Nat.add v
            (Nat.add (Nat.shiftLeft p 78)
              (Nat.add (Nat.shiftLeft (Nat.sub (Nat.add 255 j) B) 79)
                       (Nat.shiftLeft (Nat.sub (Nat.add 128 k) Q) 88)))) fun lane0 =>
        forceB (buildCyl96 bBits lane0 1 p3j 96) fun cylBlk =>
        simd96Loop m1 mHalf mGuard mJK mJOver fuel cylBlk
      else
        false
  | rem' + 1, cLo, twoPowNi, v, p3j, j, k, p =>
    forceB (Nat.add cLo (Nat.shiftLeft 1 (Nat.add rem' 1))) fun cHi =>
    if Nat.ble qHi cLo || Nat.ble cHi qLo then
      true
    else
      forceB (Nat.add v (Nat.mul p3j (Nat.sub twoPowNi 1))) fun vmax =>
      if isNodePruned Q B vmax j k numCaps packedCaps then
        true
      else
        forceB (Nat.add cLo (Nat.shiftLeft 1 rem')) fun cMid =>
        forceB (Nat.shiftRight twoPowNi 1) fun nextTwoPow =>
        (if Nat.beq (Nat.land v 1) 1 then
          forceB (Nat.shiftRight (Nat.add (Nat.mul 3 v) 1) 1) fun v0 =>
          forceB (Nat.mul 3 p3j) fun p3j0 =>
          forceB (Nat.add j 1) fun j0 =>
          walkParityTree bBits Q B fuel qLo qHi twoPow76
            m1 mHalf mGuard mJK mJOver numCaps packedCaps
            rem' cLo nextTwoPow v0 p3j0 j0 k 1
        else
          forceB (Nat.shiftRight v 1) fun v0 =>
          forceB (Nat.add k p) fun k0 =>
          walkParityTree bBits Q B fuel qLo qHi twoPow76
            m1 mHalf mGuard mJK mJOver numCaps packedCaps
            rem' cLo nextTwoPow v0 p3j j k0 0) &&
        (forceB (Nat.add v p3j) fun z1 =>
          if Nat.beq (Nat.land z1 1) 1 then
            forceB (Nat.shiftRight (Nat.add (Nat.mul 3 z1) 1) 1) fun v1 =>
            forceB (Nat.mul 3 p3j) fun p3j1 =>
            forceB (Nat.add j 1) fun j1 =>
            walkParityTree bBits Q B fuel qLo qHi twoPow76
              m1 mHalf mGuard mJK mJOver numCaps packedCaps
              rem' cMid nextTwoPow v1 p3j1 j1 k 1
          else
            forceB (Nat.shiftRight z1 1) fun v1 =>
            forceB (Nat.add k p) fun k1 =>
            walkParityTree bBits Q B fuel qLo qHi twoPow76
              m1 mHalf mGuard mJK mJOver numCaps packedCaps
              rem' cMid nextTwoPow v1 p3j j k1 0)

/-- Certify sub-interval `[qLo, qHi)` of `[0, 2^(N - 1 - bBits))` for `RiseCap (Q, N, B)`. -/
def checkTreeRange (N bBits Q B fuel qLo qHi numCaps packedCaps : Nat) : Bool :=
  if Nat.ble 1 Q && Nat.ble (Nat.add 1 bBits) N &&
     Nat.ble Q 64 && Nat.ble B 255 && Nat.ble fuel 255 then
    forceB (Nat.sub N (Nat.add 1 bBits)) fun remDepth =>
    forceB (repMask bBits 1 96) fun m1 =>
    forceB (Nat.mul m1 (Nat.sub (Nat.shiftLeft 1 75) 1)) fun mHalf =>
    forceB (Nat.mul 3 (Nat.shiftLeft m1 76)) fun mGuard =>
    forceB (Nat.mul m1 (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 17) 1) 79)) fun mJK =>
    forceB (Nat.shiftLeft m1 87) fun mJOver =>
    forceB (Nat.shiftLeft 1 (Nat.sub N 1)) fun twoPowN1 =>
    forceB (Nat.shiftLeft 1 76) fun twoPow76 =>
    walkParityTree bBits Q B fuel qLo qHi twoPow76
      m1 mHalf mGuard mJK mJOver numCaps packedCaps
      remDepth 0 twoPowN1 2 3 1 0 1
  else
    false

/-- Binary composition tree of certified sub-intervals `[lo, hi)`. -/
inductive CertTreeRange (N bBits Q B fuel numCaps packedCaps : Nat) : Nat → Nat → Prop where
  | leaf {lo hi : Nat} :
      checkTreeRange N bBits Q B fuel lo hi numCaps packedCaps = true →
      CertTreeRange N bBits Q B fuel numCaps packedCaps lo hi
  | join {lo mid hi : Nat} :
      CertTreeRange N bBits Q B fuel numCaps packedCaps lo mid →
      CertTreeRange N bBits Q B fuel numCaps packedCaps mid hi →
      CertTreeRange N bBits Q B fuel numCaps packedCaps lo hi

end Collatz.MCycles.SimdPyramidKernel
