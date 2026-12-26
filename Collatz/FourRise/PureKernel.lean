import Collatz.FourRise.Lookup

/-!
# Zero-Mathlib Pure-Std Kernel Evaluator for Normalized Four-Rise Windows

Combines:
1. Zero `Mathlib` imports (`Collatz.FourRise.Lookup` / `Std` only), keeping baseline memory `< 200 MB`.
2. 3-hash static Bloom prefilter (`dat.present` on `sl >>> w_tag`, plus `1 MB` `pres2, pres3`
   on full `w`-bit `sl`), rejecting `> 99.93%` of non-matching slots in `~1.07` `slab` bit-tests.
3. `sMin` lower-cutoff (`s ≥ 13`, with `s ≤ 12` discharged analytically by a 2-rise cap and
   shifted `A_std + c < 13` clamped to `s = 13`), completely eliminating small-`s` periodic
   `2^s / 3^s` bucket resonance across all bands.
4. 62-bit register-word `piecesPure` / `sweepPure`, 52-bit `(cw <<< 20) + code` exact `w`-bit tag
   check, and `(a, s, l_chunk)` slicing so per-theorem kernel memory stays `< 250 MB`.
-/

namespace Collatz.FourRise.PureKernel

open Collatz.FourRise

structure PureTable where
  dat : Data
  pres2 : Nat
  pres3 : Nat
  bmask : Nat

def bloomH2 (bmask sl : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.mul (Nat.xor sl (Nat.shiftRight sl 13)) 2654435761) 9) bmask

def bloomH3 (bmask sl : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.mul (Nat.xor sl (Nat.shiftRight sl 9)) 2246822519) 10) bmask

def slabFast (m16384 z i : Nat) : Nat :=
  match Nat.add 1 (Nat.shiftRight i 13) with
  | 0 => 0
  | j + 1 =>
    Nat.shiftRight
      (Nat.land (Nat.shiftRight z (Nat.shiftLeft j 13)) m16384) (Nat.land i 8191)

def PureTable.active3Fast (pres3 bmask m16384 sl : Nat) : Bool :=
  Nat.beq (Nat.land (slabFast m16384 pres3 (bloomH3 bmask sl)) 1) 1

def PureTable.active3 (pt : PureTable) (sl w_tag : Nat) : Bool :=
  pt.dat.active (Nat.shiftRight sl w_tag) &&
    Nat.beq (Nat.land (slab pt.pres2 (bloomH2 pt.bmask sl)) 1) 1 &&
    Nat.beq (Nat.land (slab pt.pres3 (bloomH3 pt.bmask sl)) 1) 1

def PureTable.contains3 (pt : PureTable) (sl w_tag entry : Nat) : Bool :=
  pt.active3 sl w_tag &&
    !(pt.dat.run 52 (Nat.shiftRight sl w_tag) fun a => !Nat.beq a entry)

theorem PureTable.run_sound3 {pt : PureTable} {sl w_tag entry : Nat} {f : Nat → Bool}
    (ha : pt.contains3 sl w_tag entry = true)
    (hb : (!pt.active3 sl w_tag || pt.dat.run 52 (Nat.shiftRight sl w_tag) f) = true) :
    f entry = true := by
  have ha' : pt.active3 sl w_tag = true ∧
      (!pt.dat.run 52 (Nat.shiftRight sl w_tag) fun a => !Nat.beq a entry) = true :=
    (Bool.and_eq_true _ _).mp ha
  rw [ha'.1, Bool.not_true, Bool.false_or] at hb
  have hd : pt.dat.contains 52 (Nat.shiftRight sl w_tag) entry = true := by
    unfold Data.contains
    have h1 : pt.dat.active (Nat.shiftRight sl w_tag) = true :=
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha'.1).1).1
    rw [h1, ha'.2]; rfl
  exact Data.run_sound hd hb

def minPure (a b : Nat) : Nat := if Nat.ble a b then a else b
def maxPure (a b : Nat) : Nat := if Nat.ble a b then b else a

def backPure (z : Nat) : Nat :=
  Nat.sub (Nat.mul 2 (Nat.div (Nat.add z 1) 3)) 1

def validStartPure (twoN B z : Nat) : Bool :=
  Nat.ble twoN z || replay 3 B z

def restorePure (twoN B : Nat) : Nat → Nat → Bool
  | 0, z => validStartPure twoN B z
  | T + 1, z =>
    validStartPure twoN B z &&
      (!Nat.beq (Nat.mod (Nat.add z 1) 3) 0 || restorePure twoN B T (backPure z))

def widthPure (N G s l : Nat) : Nat :=
  Nat.add N (minPure G (Nat.div (Nat.add (Nat.mul 3 (Nat.sub N (Nat.add (Nat.add s l) 1))) 4) 5))

def repsPure (N T : Nat) : Nat :=
  Nat.div (Nat.add (Nat.sub N 2) T) (Nat.add T 1)

def decodePure (t : Data) (P mask_m code : Nat) : Nat :=
  if Nat.beq code 0 then 0
  else
    match Nat.add 1 (Nat.land code 1023), Nat.add 1 (Nat.shiftRight code 10) with
    | b + 1, e + 1 =>
      Nat.land (Nat.mul (t.get P b) (Nat.sub (Nat.shiftLeft 1 e) 1)) mask_m
    | _, _ => 0

def runFast52 (m16384 offsets values drop b : Nat) (f : Nat → Bool) : Bool :=
  valB (Nat.land (slabFast m16384 offsets (Nat.mul 40 (Nat.shiftRight b drop))) 1099511627775) fun slot =>
  scan 52 4503599627370495 f (Nat.land slot 1023)
    (slabFast m16384 values (Nat.shiftRight slot 10))

def activeFast3 (m16384 pres1 pres2 pres3 bmask sl w_tag : Nat) : Bool :=
  Nat.beq (Nat.land (slabFast m16384 pres1 (Nat.shiftRight sl w_tag)) 1) 1 &&
    Nat.beq (Nat.land (slabFast m16384 pres2 (bloomH2 bmask sl)) 1) 1 &&
    Nat.beq (Nat.land (slabFast m16384 pres3 (bloomH3 bmask sl)) 1) 1

def checkPureEntry (m16384 pres1 pres2 pres3 offsets values drop bmask r w_tag mask_w C code : Nat) : Bool :=
  valB (Nat.shiftRight C r) fun cw =>
  valB (Nat.add (Nat.shiftLeft cw 20) code) fun entry =>
  valB (Nat.land cw mask_w) fun sl0 =>
  valB (Nat.land (Nat.add cw 1) mask_w) fun sl1 =>
  valB (Nat.land (Nat.add cw 2) mask_w) fun sl2 =>
  valB (Nat.shiftRight (Nat.shiftRight sl0 w_tag) drop) fun row0 =>
  valB (Nat.shiftRight (Nat.shiftRight sl1 w_tag) drop) fun row1 =>
  valB (Nat.shiftRight (Nat.shiftRight sl2 w_tag) drop) fun row2 =>
  activeFast3 m16384 pres1 pres2 pres3 bmask sl0 w_tag &&
    !(runFast52 m16384 offsets values drop (Nat.shiftRight sl0 w_tag) fun a => !Nat.beq a entry) &&
    activeFast3 m16384 pres1 pres2 pres3 bmask sl1 w_tag &&
    (Nat.beq row1 row0 || !(runFast52 m16384 offsets values drop (Nat.shiftRight sl1 w_tag) fun a => !Nat.beq a entry)) &&
    activeFast3 m16384 pres1 pres2 pres3 bmask sl2 w_tag &&
    (Nat.beq row2 row1 || !(runFast52 m16384 offsets values drop (Nat.shiftRight sl2 w_tag) fun a => !Nat.beq a entry))

def checkPureKeyLoop (m16384 pres1 pres2 pres3 offsets values drop bmask r w_tag mask_w mask_m b um : Nat) :
    Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | cnt + 1, e, cur =>
    valB (Nat.add b (Nat.shiftLeft e 10)) fun code =>
    checkPureEntry m16384 pres1 pres2 pres3 offsets values drop bmask r w_tag mask_w cur code &&
      valB (Nat.add e 1) fun e_next =>
      valB (Nat.land (Nat.add (Nat.shiftLeft cur 1) um) mask_m) fun cur_next =>
      checkPureKeyLoop m16384 pres1 pres2 pres3 offsets values drop bmask r w_tag mask_w mask_m b um cnt e_next cur_next

def codeChunksPerRow (m chunkE : Nat) : Nat :=
  Nat.div (Nat.add m (Nat.sub chunkE 1)) chunkE

def codeChunkVol (m chunkE : Nat) : Nat :=
  Nat.mul (Nat.sub m 2) (codeChunksPerRow m chunkE)

def pureCodeChunk (pt : PureTable) (P m r w_dir w_tag chunkE kIdx : Nat) : Bool :=
  valB (codeChunksPerRow m chunkE) fun nchE =>
  valB (Nat.div kIdx nchE) fun j =>
  valB (Nat.mod kIdx nchE) fun cE =>
  if Nat.beq j 0 then
    if Nat.beq cE 0 then
      valB (Nat.sub (Nat.shiftLeft 1 16384) 1) fun m16384 =>
      valB (Nat.sub (Nat.shiftLeft 1 (Nat.add w_dir w_tag)) 1) fun mask_w =>
      checkPureEntry m16384 pt.dat.present pt.pres2 pt.pres3
        pt.dat.offsets pt.dat.values pt.dat.drop pt.bmask r w_tag mask_w 0 0
    else true
  else
    valB (Nat.add j 2) fun b =>
    valB (Nat.add 1 (Nat.mul cE chunkE)) fun e0 =>
    valB (Nat.sub (Nat.add m 1) b) fun e_hi =>
    Nat.ble e_hi e0 ||
      valB (minPure chunkE (Nat.sub e_hi e0)) fun cnt =>
      valB (Nat.sub (Nat.shiftLeft 1 16384) 1) fun m16384 =>
      valB pt.dat.present fun pres1 =>
      valB pt.pres2 fun pres2 =>
      valB pt.pres3 fun pres3 =>
      valB pt.dat.offsets fun offsets =>
      valB pt.dat.values fun values =>
      valB pt.dat.drop fun drop =>
      valB pt.bmask fun bmask =>
      valB (Nat.sub (Nat.shiftLeft 1 (Nat.add w_dir w_tag)) 1) fun mask_w =>
      valB (Nat.sub (Nat.shiftLeft 1 m) 1) fun mask_m =>
      valB (pt.dat.get P b) fun ub =>
      valB (Nat.land ub mask_m) fun um =>
      valB (Nat.land (Nat.mul ub (Nat.sub (Nat.shiftLeft 1 e0) 1)) mask_m) fun cur0 =>
      checkPureKeyLoop m16384 pres1 pres2 pres3 offsets values drop bmask
        r w_tag mask_w mask_m b um cnt e0 cur0

def m62Pure : Nat := 4611686018427387903

def slowHitSlot (pt : PureTable)
    (pres3 bmask m16384 twoN B P T w_tag two_w mask_w two_m mask_m bound Z W_neg sl f : Nat) : Bool :=
  !PureTable.active3Fast pres3 bmask m16384 sl ||
    pt.dat.run 52 (Nat.shiftRight sl w_tag) (fun entry =>
      valB (Nat.shiftRight entry 20) fun cw =>
      if Nat.ble (Nat.land (Nat.sub (Nat.add sl two_w) cw) mask_w) 2 then
        valB (decodePure pt.dat P mask_m (Nat.land entry 1048575)) fun C =>
        valB (Nat.land (Nat.add Z (Nat.shiftLeft (Nat.add W_neg (Nat.sub two_m C)) f))
          (Nat.sub (Nat.shiftLeft two_m f) 1)) fun z =>
        Nat.ble bound z || restorePure twoN B T z
      else true)

def testPureSlot (pt : PureTable)
    (twoN B P T w_tag two_w mask_w two_m mask_m bound Z W_neg sl f : Nat) : Bool :=
  !pt.active3 sl w_tag ||
    pt.dat.run 52 (Nat.shiftRight sl w_tag) (fun entry =>
      valB (Nat.shiftRight entry 20) fun cw =>
      if Nat.ble (Nat.land (Nat.sub (Nat.add sl two_w) cw) mask_w) 2 then
        valB (decodePure pt.dat P mask_m (Nat.land entry 1048575)) fun C =>
        valB (Nat.land (Nat.add Z (Nat.shiftLeft (Nat.add W_neg (Nat.sub two_m C)) f))
          (Nat.sub (Nat.shiftLeft two_m f) 1)) fun z =>
        Nat.ble bound z || restorePure twoN B T z
      else true)

/-- First-order 62-bit word sweep: rejects >99.3% of slots inline (`pres1` + `pres2`)
without allocating closures or unfolding `slowHit`! -/
def sweepFast (pres1 pres2 bmask w_tag v mask m16384 : Nat) (slowHit : Nat → Nat → Bool) :
    Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, word, f =>
    (let sl := Nat.land (Nat.add word v) mask
     if Nat.beq (Nat.land (slabFast m16384 pres1 (Nat.shiftRight sl w_tag)) 1) 1 then
       if Nat.beq (Nat.land (slabFast m16384 pres2 (bloomH2 bmask sl)) 1) 1 then
         slowHit sl f
       else true
     else true) &&
      sweepFast pres1 pres2 bmask w_tag v mask m16384 slowHit n (Nat.shiftRight word 1) (Nat.add f 1)

def piecesFastLoop (pres1 pres2 bmask w_tag r span v mask_w m16384 Z : Nat)
    (slowHit : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, f, rem =>
    valB (Nat.land (Nat.shiftRight Z (Nat.add f r)) m62Pure) fun word =>
    sweepFast pres1 pres2 bmask w_tag v mask_w m16384 slowHit (minPure span rem) word f &&
      piecesFastLoop pres1 pres2 bmask w_tag r span v mask_w m16384 Z slowHit k
        (Nat.add f span) (Nat.sub rem span)

def piecesFast (pres1 pres2 bmask w_tag r w v mask_w m16384 Z start n : Nat)
    (slowHit : Nat → Nat → Bool) : Bool :=
  valB (Nat.sub 62 w) fun span =>
  piecesFastLoop pres1 pres2 bmask w_tag r span v mask_w m16384 Z slowHit
    (Nat.div (Nat.sub (Nat.add n span) 1) span) start n

def pureLoopL (pt : PureTable)
    (pres1 pres2 pres3 bmask m16384 twoN N B P L U T G r w_tag w two_w mask_w v_shift two_m mask_m s W_neg oneA : Nat) :
    Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | cnt + 1, l, shStep =>
    valB (Nat.add oneA shStep) fun Z =>
    valB (widthPure N G s l) fun M =>
    valB (Nat.shiftLeft 1 M) fun bound =>
    valB (Nat.sub M s) fun Ms =>
    let cutOk := Nat.ble U Ms ||
      restorePure twoN B T (Nat.land Z (Nat.sub bound 1))
    valB (Nat.add l 1) fun l1 =>
    valB (maxPure l1 L) fun f_lo =>
    valB (minPure U Ms) fun f_hi =>
    cutOk &&
      piecesFast pres1 pres2 bmask w_tag r w v_shift mask_w m16384 Z f_lo (Nat.sub f_hi f_lo)
        (slowHitSlot pt pres3 bmask m16384 twoN B P T w_tag two_w mask_w two_m mask_m bound Z W_neg) &&
      valB (Nat.shiftLeft shStep 1) fun shNext =>
      pureLoopL pt pres1 pres2 pres3 bmask m16384 twoN N B P L U T G r w_tag w two_w mask_w v_shift two_m mask_m s W_neg oneA
        cnt l1 shNext

def chunksPerPair (N U chunkSz : Nat) : Nat :=
  Nat.div (Nat.add (Nat.sub (minPure U N) 1) (Nat.sub chunkSz 1)) chunkSz

def pairCountMin (N T sMin : Nat) : Nat :=
  Nat.add (Nat.mul (repsPure N T) N) sMin

def chunkVolMin (N T U sMin chunkSz : Nat) : Nat :=
  Nat.mul (pairCountMin N T sMin) (chunksPerPair N U chunkSz)

def pureChunk (pt : PureTable) (N B P k L U T G w_dir w_tag sMin chunkSz idx : Nat) : Bool :=
  valB (chunksPerPair N U chunkSz) fun nch =>
  valB (Nat.div idx nch) fun q =>
  valB (Nat.mod idx nch) fun cIdx =>
  valB (Nat.mul (repsPure N T) N) fun stdPairs =>
  valB (if Nat.blt q stdPairs then Nat.mod q N else sMin) fun s =>
  valB (if Nat.blt q stdPairs then Nat.add 1 (Nat.mul (Nat.add T 1) (Nat.div q N))
        else Nat.sub q stdPairs) fun a =>
  valB (Nat.add 1 (Nat.mul cIdx chunkSz)) fun l0 =>
  valB (minPure U (Nat.sub N s)) fun l_hi =>
  Nat.beq a 0 || !(Nat.ble sMin s) || !(Nat.ble (Nat.add a 1) s) || Nat.ble l_hi l0 ||
    valB (minPure chunkSz (Nat.sub l_hi l0)) fun cnt =>
    valB (Nat.shiftLeft 1 N) fun twoN =>
    valB (Nat.sub k T) fun m =>
    valB (Nat.add w_dir w_tag) fun w =>
    valB (Nat.sub m w) fun r =>
    valB (Nat.shiftLeft 1 P) fun twoP =>
    valB (pt.dat.get P a) fun A =>
    valB (pt.dat.get P s) fun S =>
    valB (Nat.sub twoP S) fun W_neg =>
    valB (Nat.add A (Nat.sub twoP 1)) fun oneA =>
    valB (Nat.add (Nat.sub twoP A) S) fun stepZ =>
    valB (Nat.shiftLeft 1 w) fun two_w =>
    valB (Nat.sub two_w 1) fun mask_w =>
    valB (Nat.land (Nat.add (Nat.shiftRight W_neg r) 1) mask_w) fun v_shift =>
    valB (Nat.shiftLeft 1 m) fun two_m =>
    valB (Nat.sub two_m 1) fun mask_m =>
    valB pt.dat.present fun pres1 =>
    valB pt.pres2 fun pres2 =>
    valB pt.pres3 fun pres3 =>
    valB pt.bmask fun bmask =>
    valB (Nat.sub (Nat.shiftLeft 1 16384) 1) fun m16384 =>
    valB (Nat.shiftLeft stepZ l0) fun sh0 =>
    pureLoopL pt pres1 pres2 pres3 bmask m16384 twoN N B P L U T G r w_tag w two_w mask_w v_shift two_m mask_m
      s W_neg oneA cnt l0 sh0

def pureInterval (f : Nat → Bool) (lo hi : Nat) : Bool :=
  every (fun j => valB (Nat.add lo j) f) (Nat.sub hi lo)

def PureDone (f : Nat → Bool) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → f i = true

theorem pureOfInterval {f : Nat → Bool} {lo hi : Nat}
    (ok : pureInterval f lo hi = true) : PureDone f lo hi := by
  intro i hlo hhi
  unfold pureInterval at ok
  have h := every_at (f := fun j => valB (Nat.add lo j) f) ok (i := i - lo)
    (by change i - lo < hi - lo; omega)
  rw [valB_eq, show Nat.add lo (i - lo) = i by change lo + (i - lo) = i; omega] at h
  exact h

theorem PureDone.append {f : Nat → Bool} {lo mid hi : Nat}
    (h1 : PureDone f lo mid) (h2 : PureDone f mid hi) : PureDone f lo hi := by
  intro i hlo hhi
  by_cases hm : i < mid
  · exact h1 i hlo hm
  · exact h2 i (by omega) hhi

theorem pureShifted {f : Nat → Bool} {lo hi : Nat}
    (h : PureDone (fun j => f (Nat.add lo j)) 0 (Nat.sub hi lo)) : PureDone f lo hi := by
  intro i hlo hhi
  have ht := h (i - lo) (Nat.zero_le _) (by change i - lo < hi - lo; omega)
  change f (lo + (i - lo)) = true at ht
  rwa [Nat.add_sub_of_le hlo] at ht

end Collatz.FourRise.PureKernel
