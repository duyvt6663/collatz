import Collatz.RiseCapsTurboKernel
import Collatz.FourRise.Lookup

/-!
# Zero-Mathlib Static Bloom-Handshake 3-Rise Evaluator (`Collatz.RiseCapsStaticR3Kernel`)

Pure `Std`/`Init` evaluator for high-bit three-rise caps (`r = 3`, `N ≤ 40,000`, `B + 1 - N ≥ 19`),
combining:
1. 16-bit flat Shift-And SWAR (`shiftAnd16Flat`) discharging global cutoffs `a = N`,
   `a + l ≥ N`, and `a + b + l ≥ N + 20` at local precision `P = N + 64`, with O(1) 16-step
   binary-shift trailing-zero oracle `ctz64k` + certified replay `replayR3`.
2. Decoupled forward dyadic shift `(T, G, width)` (`3^T ≤ 2^(T + G)`, `T + G + width ≤ L_lo + D_lo + t`)
   with lower cutoff `S' ≥ s_min`, upper cutoff `S' ≤ min B (N + 19 - L_lo)`, and algebraic fall
   cutoff `1000 * ((B - N) + L_lo + d) < 1585 * min (min B (N + 19 - L_lo)) (s + T)`.
3. Flat `valB`-extracted inverted bitmaps (`invDil : Nat` of `2^14..2^20` bits with 2 guard bits,
   and 3-hash `invPres : Nat` of `2^19` bits) tested 4 slots at a time via right-nested `Nat.land`
   quads, plus `2^19`-bit `survPres` and 68-bit survivor directory `surv : B16Tree12`.
4. Strict `valB`-forced 8x-unrolled 62-bit register-word sliding window sweeps on Side R
   (`q = start - d`) and Side L (`start + l`), keeping per-worker physical memory under `250 MB`.
-/

namespace Collatz.RiseCapsStaticR3Kernel

open Collatz.RiseCapsKernel Collatz.RiseCapsTurboKernel Collatz.FourRise

/-! ## Part 0: O(1) 16-Bit Binary-Shift Trailing-Zero Oracle & Certified Replay -/

/-- Byte-level O(1) trailing-zero helper (`0..7` when `x & 255 ≠ 0`). -/
def ctz8R3 (x : Nat) : Nat :=
  bif Nat.beq (Nat.land x 1) 1 then 0
  else bif Nat.beq (Nat.land x 3) 2 then 1
  else bif Nat.beq (Nat.land x 7) 4 then 2
  else bif Nat.beq (Nat.land x 15) 8 then 3
  else bif Nat.beq (Nat.land x 31) 16 then 4
  else bif Nat.beq (Nat.land x 63) 32 then 5
  else bif Nat.beq (Nat.land x 127) 64 then 6
  else 7

/-- 64-bit O(1) trailing-zero helper (`0..63` when `x & (2^64 - 1) ≠ 0`). -/
def ctz64R3 (x : Nat) : Nat :=
  bif Nat.beq (Nat.land x 255) 0 then
    bif Nat.beq (Nat.land x 65535) 0 then
      bif Nat.beq (Nat.land x 4294967295) 0 then
        bif Nat.beq (Nat.land (Nat.shiftRight x 32) 65535) 0 then
          bif Nat.beq (Nat.land (Nat.shiftRight x 48) 255) 0 then
            Nat.add 56 (ctz8R3 (Nat.shiftRight x 56))
          else Nat.add 48 (ctz8R3 (Nat.shiftRight x 48))
        else bif Nat.beq (Nat.land (Nat.shiftRight x 32) 255) 0 then
          Nat.add 40 (ctz8R3 (Nat.shiftRight x 40))
        else Nat.add 32 (ctz8R3 (Nat.shiftRight x 32))
      else
        bif Nat.beq (Nat.land (Nat.shiftRight x 16) 255) 0 then
          Nat.add 24 (ctz8R3 (Nat.shiftRight x 24))
        else Nat.add 16 (ctz8R3 (Nat.shiftRight x 16))
    else Nat.add 8 (ctz8R3 (Nat.shiftRight x 8))
  else ctz8R3 x

def ctz64kAux : Nat → Nat → Nat → Nat
  | 0, x, acc => Nat.add acc (ctz64R3 x)
  | fuel + 1, x, acc =>
    bif Nat.beq (Nat.land x 18446744073709551615) 0 then
      bindN (Nat.shiftRight x 4096) fun x4k =>
      bif Nat.beq (Nat.shiftLeft x4k 4096) x then
        ctz64kAux fuel x4k (Nat.add acc 4096)
      else
        bindN (Nat.shiftRight x 512) fun x512 =>
        bif Nat.beq (Nat.shiftLeft x512 512) x then
          ctz64kAux fuel x512 (Nat.add acc 512)
        else
          ctz64kAux fuel (Nat.shiftRight x 64) (Nat.add acc 64)
    else
      Nat.add acc (ctz64R3 (Nat.land x 18446744073709551615))

/-- Untrusted hierarchical trailing-zero oracle (exact for `0 ≤ ctz < 200,000`, O(1) for `ctz < 64`). -/
def ctz64k (x : Nat) : Nat :=
  bif Nat.beq x 0 then 0
  else bif Nat.beq (Nat.land x 1) 1 then 0
  else ctz64kAux 64 x 0

def powFastAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    bif Nat.beq e 0 then acc
    else
      bindN (bif Nat.beq (Nat.land e 1) 1 then Nat.mul acc b else acc) fun acc' =>
      bindN (Nat.mul b b) fun b' =>
      bindN (Nat.shiftRight e 1) fun e' =>
      powFastAux fuel b' e' acc'

def pow3Fast (e : Nat) : Nat := powFastAux 20 3 e 1

/-- Certified multi-rise replay using `ctz64k` and `O(log k)` `pow3Fast`. -/
def replayR3 : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | 1, remB, n =>
    valB (Nat.add n 1) fun np1 =>
    valB (ctz64k np1) fun k =>
    valB (Nat.shiftRight np1 k) fun q =>
      Nat.beq (Nat.land q 1) 1 && Nat.beq (Nat.shiftLeft q k) np1 && Nat.ble k remB
  | r' + 2, remB, n =>
    valB (Nat.add n 1) fun np1 =>
    valB (ctz64k np1) fun k =>
    valB (Nat.shiftRight np1 k) fun q =>
      Nat.blt k 1048576 &&
      Nat.beq (Nat.land q 1) 1 && Nat.beq (Nat.shiftLeft q k) np1 && Nat.ble k remB &&
      valB (Nat.sub (Nat.mul (pow3Fast k) q) 1) fun peak =>
      valB (ctz64k peak) fun d =>
      valB (Nat.shiftRight peak d) fun n' =>
        Nat.ble 1 peak && Nat.beq (Nat.land n' 1) 1 && Nat.beq (Nat.shiftLeft n' d) peak &&
        replayR3 (r' + 1) (Nat.sub remB k) n'

/-! ## Part 1: 16-Bit Flat Shift-And SWAR and Global Cutoffs (`a = N`, `a + l ≥ N`, `a + b + l ≥ N + 20`) -/

def shiftAnd16Flat (c nc p : Nat) : Nat :=
  let s := if Nat.beq (Nat.land (Nat.shiftRight p 15) 1) 1 then c else nc
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 14) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 13) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 12) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 11) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 10) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 9) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 8) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 7) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 6) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 5) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 4) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 3) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 2) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 1) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land p 1) 1 then c else nc)
  Nat.shiftRight s 4

def checkHitLargeS_R3 (_ctzFuel B twoN maskN vaN uaN l_top idx : Nat) : Bool :=
  if Nat.ble idx (Nat.sub l_top 1) then
    bindB (Nat.sub l_top idx) fun l =>
    bindB (Nat.land (Nat.sub (Nat.add vaN twoN) (Nat.land (Nat.shiftLeft uaN l) maskN)) maskN) fun cand =>
      replayR3 3 B cand
  else true

def checkCutoffsR3Loop (ctzFuel N B twoN maskN maskP : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | cnt + 1, a, c =>
    (if Nat.beq a 0 then true
     else if Nat.beq a N then
       replayR3 3 B (Nat.sub twoN 1)
     else
       bindB (Nat.land (Nat.shiftLeft c a) maskP) fun ua =>
       Nat.ble 1 ua &&
       bindB (Nat.sub ua 1) fun va =>
       bindB (Nat.land va maskN) fun vaN =>
       bindB (Nat.land ua maskN) fun uaN =>
       ((Nat.ble (Nat.add a 16) N &&
         !Nat.beq (Nat.land (Nat.shiftRight (Nat.add vaN 1) a) 65535) (Nat.land c 65535)) ||
        replayR3 3 B vaN) &&
       (if Nat.ble 13 a && Nat.ble (Nat.add a 2) N then
          bindB (Nat.sub (Nat.sub N a) 1) fun l_top =>
          bindB (Nat.sub (Nat.shiftLeft 1 l_top) 1) fun maskL =>
          bindB (Nat.shiftRight ua (Nat.add a 1)) fun u_sh =>
          bindB (Nat.xor u_sh maskP) fun nu_sh =>
          bindB (Nat.land (Nat.shiftRight va N) 1048575) fun h20 =>
          bindB (Nat.shiftRight h20 4) fun p0 =>
          bindB (Nat.land (shiftAnd16Flat u_sh nu_sh p0) maskL) fun z0 =>
          scanTurboHits ctzFuel (Nat.add l_top 1) z0
            (checkHitLargeS_R3 ctzFuel B twoN maskN vaN uaN l_top) &&
          (if Nat.beq (Nat.land h20 15) 0 then
             bindB (Nat.shiftRight (Nat.land (Nat.add h20 1048575) 1048575) 4) fun p1 =>
             bindB (Nat.land (shiftAnd16Flat u_sh nu_sh p1) maskL) fun z1 =>
             scanTurboHits ctzFuel (Nat.add l_top 1) z1
               (checkHitLargeS_R3 ctzFuel B twoN maskN vaN uaN l_top)
           else true)
        else true)) &&
    bindB (Nat.land (Nat.mul 3 c) maskP) fun c_next =>
    bindB (Nat.sub a 1) fun a_next =>
    checkCutoffsR3Loop ctzFuel N B twoN maskN maskP cnt a_next c_next

/-- Certifies `a = N`, `a + l ≥ N`, and `a + b + l ≥ N + 20` for all `a ∈ (a_lo, a_hi]`. -/
def checkCutoffsR3Range (N B a_lo a_hi : Nat) : Bool :=
  Nat.ble 8 N && Nat.ble (Nat.add N 18) B && Nat.ble a_lo a_hi && Nat.ble a_hi N &&
  bindB (Nat.add N 64) fun P =>
  bindB (Nat.add (Nat.shiftRight (Nat.add B N) 8) 64) fun ctzFuel =>
  bindB (Nat.shiftLeft 1 N) fun twoN =>
  bindB (Nat.sub twoN 1) fun maskN =>
  bindB (Nat.sub (Nat.shiftLeft 1 P) 1) fun maskP =>
  bindB (powModAux maskP 20 3 a_hi 1) fun pow3_hi =>
  bindB (invOddFast pow3_hi maskP P) fun c_init =>
    Nat.beq (Nat.land (Nat.mul pow3_hi c_init) maskP) 1 &&
    checkCutoffsR3Loop ctzFuel N B twoN maskN maskP (Nat.sub a_hi a_lo) a_hi c_init

inductive CertCutoffRange3 (N B : Nat) : Nat → Nat → Prop where
  | leaf {lo hi : Nat} (h : checkCutoffsR3Range N B lo hi = true) : CertCutoffRange3 N B lo hi
  | join {lo mid hi : Nat} (h1 : CertCutoffRange3 N B lo mid) (h2 : CertCutoffRange3 N B mid hi) :
      CertCutoffRange3 N B lo hi

/-! ## Part 2: `R3Table`, Flat Inverted Dilated & Presence Bitmaps, and Survivor Directory -/

structure B16 (α : Type) where
  f0 : α
  f1 : α
  f2 : α
  f3 : α
  f4 : α
  f5 : α
  f6 : α
  f7 : α
  f8 : α
  f9 : α
  f10 : α
  f11 : α
  f12 : α
  f13 : α
  f14 : α
  f15 : α

abbrev B16Tree12 := B16 (B16 (B16 Nat))

structure R3Table where
  invDil : Nat
  dilBits : Nat
  dilShift : Nat
  invPres : Nat
  presMask : Nat
  survPres : Nat
  surv : B16Tree12
  dirMask : Nat

def b16Get {α : Type} (b : B16 α) (i : Nat) : α :=
  bif Nat.blt i 8 then
    bif Nat.blt i 4 then
      bif Nat.blt i 2 then
        bif Nat.beq i 0 then b.f0 else b.f1
      else
        bif Nat.beq i 2 then b.f2 else b.f3
    else
      bif Nat.blt i 6 then
        bif Nat.beq i 4 then b.f4 else b.f5
      else
        bif Nat.beq i 6 then b.f6 else b.f7
  else
    bif Nat.blt i 12 then
      bif Nat.blt i 10 then
        bif Nat.beq i 8 then b.f8 else b.f9
      else
        bif Nat.beq i 10 then b.f10 else b.f11
    else
      bif Nat.blt i 14 then
        bif Nat.beq i 12 then b.f12 else b.f13
      else
        bif Nat.beq i 14 then b.f14 else b.f15

def b20Test (z h : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight z h) 1) 1

def b12Get (t : B16Tree12) (i : Nat) : Nat :=
  b16Get
    (b16Get
      (b16Get t (Nat.land (Nat.shiftRight i 8) 15))
      (Nat.land (Nat.shiftRight i 4) 15))
    (Nat.land i 15)

def mask68R3 : Nat := 295147905179352825855

def survContainsLoop (c : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, z =>
    bif Nat.beq z 0 then false
    else bif Nat.beq (Nat.land z mask68R3) c then true
    else
      valB (Nat.shiftRight z 68) fun z' =>
      survContainsLoop c fuel z'

def survRunLoop (f : Nat → Bool) : Nat → Nat → Bool
  | 0, z => Nat.beq z 0
  | fuel + 1, z =>
    bif Nat.beq z 0 then true
    else
      f (Nat.land z mask68R3) &&
      valB (Nat.shiftRight z 68) fun z' =>
      survRunLoop f fuel z'

def survContains (t : B16Tree12) (bIdx c : Nat) : Bool :=
  valB (b12Get t bIdx) fun z =>
  survContainsLoop c 1024 z

def survRun (t : B16Tree12) (bIdx : Nat) (f : Nat → Bool) : Bool :=
  valB (b12Get t bIdx) fun z =>
  survRunLoop f 1024 z

/-- Four adaptive (16..21-bit) multiplicative hashes into `invPres` (`8..256 KB`). -/
def bloomR3H1 (bin presMask : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.xor bin (Nat.shiftRight bin 11)) 4194303) 40503) 9) presMask

def bloomR3H2 (bin presMask : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.xor bin (Nat.shiftRight bin 15)) 4194303) 51407) 8) presMask

def bloomR3H3 (bin presMask : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.xor bin (Nat.shiftRight bin 9)) 8388607) 39989) 9) presMask

def bloomR3H4 (bin presMask : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.xor bin (Nat.shiftRight bin 13)) 4194303) 47989) 9) presMask

def dilBitZero (invDil idx : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight invDil idx) 1) 0

def presBitZero (invPres h : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight invPres h) 1) 0

/-- `dilTest` is `true` iff `idx` is active (`0` in `invDil`), and `false` iff `idx` is safe (`1` in `invDil`). -/
def R3Table.dilTest (pt : R3Table) (idx : Nat) : Bool :=
  dilBitZero pt.invDil idx

/-- Raw `active` test on `valB`-extracted `invDil` and `invPres` scalars (`invDil` checked first). -/
def activeRaw (invDil invPres presMask dilMask r' bin : Nat) : Bool :=
  valB (Nat.land (Nat.shiftRight bin r') dilMask) fun topBin =>
  dilBitZero invDil topBin &&
  dilBitZero invDil (Nat.land (Nat.add topBin dilMask) dilMask) &&
  presBitZero invPres (bloomR3H1 bin presMask) &&
  presBitZero invPres (bloomR3H2 bin presMask) &&
  presBitZero invPres (bloomR3H3 bin presMask) &&
  presBitZero invPres (bloomR3H4 bin presMask)

/-- Short-circuiting `!activeRaw` for Side R (`invDil` checked first before `invPres` hashes). -/
def inactiveRaw (invDil invPres presMask dilMask r' bin : Nat) : Bool :=
  valB (Nat.land (Nat.shiftRight bin r') dilMask) fun topBin =>
  bif Nat.beq (Nat.land (Nat.shiftRight invDil topBin) 1) 1 then true
  else bif Nat.beq (Nat.land (Nat.shiftRight invDil (Nat.land (Nat.add topBin dilMask) dilMask)) 1) 1 then true
  else bif Nat.beq (Nat.land (Nat.shiftRight invPres (bloomR3H1 bin presMask)) 1) 1 then true
  else bif Nat.beq (Nat.land (Nat.shiftRight invPres (bloomR3H2 bin presMask)) 1) 1 then true
  else bif Nat.beq (Nat.land (Nat.shiftRight invPres (bloomR3H3 bin presMask)) 1) 1 then true
  else Nat.beq (Nat.land (Nat.shiftRight invPres (bloomR3H4 bin presMask)) 1) 1

/-! ## Part 3: Backward Dyadic Un-shifting `restoreR3` -/

def minR3 (a b : Nat) : Nat := if Nat.ble a b then a else b
def maxR3 (a b : Nat) : Nat := if Nat.ble a b then b else a

def backR3 (z : Nat) : Nat :=
  Nat.sub (Nat.mul 2 (Nat.div (Nat.add z 1) 3)) 1

def validStartR3 (_ctzFuel twoN B z : Nat) : Bool :=
  Nat.ble twoN z || replayR3 3 B z

def restoreR3 (ctzFuel twoN B : Nat) : Nat → Nat → Bool
  | 0, z => validStartR3 ctzFuel twoN B z
  | T + 1, z =>
    validStartR3 ctzFuel twoN B z &&
      (!Nat.beq (Nat.mod (Nat.add z 1) 3) 0 ||
        restoreR3 ctzFuel twoN B T (backR3 z))

def m62R3 : Nat := 4611686018427387903

/-! ## Part 4: Pass R — Direct 8x-Unrolled Inverted-Bitmap Register Sweep -/

def packEntryR3 (d s tR : Nat) : Nat :=
  Nat.add d (Nat.add (Nat.shiftLeft s 16) (Nat.shiftLeft tR 32))

def checkEntryR (surv : B16Tree12) (invDil invPres presMask survPres dirMask dilMask r' tR s d : Nat) : Bool :=
  valB (Nat.shiftRight (Nat.sub tR 1) 2) fun b0 =>
  valB (Nat.shiftRight (Nat.add tR 2) 2) fun b1 =>
  (inactiveRaw invDil invPres presMask dilMask r' b0 ||
    (b20Test survPres (Nat.land b0 524287) &&
      survContains surv (Nat.land b0 dirMask) (packEntryR3 d s tR))) &&
  (Nat.beq b1 b0 || inactiveRaw invDil invPres presMask dilMask r' b1 ||
    (b20Test survPres (Nat.land b1 524287) &&
      survContains surv (Nat.land b1 dirMask) (packEntryR3 d s tR)))

def checkKeyR (surv : B16Tree12) (invDil invPres presMask survPres dirMask dilMask r' W kR s d : Nat) : Bool :=
  checkEntryR surv invDil invPres presMask survPres dirMask dilMask r' kR s d &&
    (!Nat.beq kR 0 || checkEntryR surv invDil invPres presMask survPres dirMask dilMask r' W s d)

/-- Remainder 1-by-1 sweep for the last `cnt % 8` slots of a 62-bit register word. -/
def sweepR3Rem (surv : B16Tree12) (invDil invPres presMask survPres dirMask dilMask r' W maskW v_sub v_top2 start s : Nat) :
    Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | n + 1, wg, wf, q =>
    (bif Nat.beq (Nat.land (Nat.shiftRight invDil (Nat.land (Nat.shiftRight (Nat.add wg v_top2) 2) dilMask)) 1) 1
     then true
     else
       checkKeyR surv invDil invPres presMask survPres dirMask dilMask r' W
         (Nat.land (Nat.add (Nat.land wf maskW) v_sub) maskW) s (Nat.sub start q)) &&
    valB (Nat.shiftRight wg 1) fun wg' =>
    valB (Nat.shiftRight wf 1) fun wf' =>
    valB (Nat.add q 1) fun q' =>
    sweepR3Rem surv invDil invPres presMask survPres dirMask dilMask r' W maskW v_sub v_top2 start s n wg' wf' q'

/-- Direct 8x-unrolled structural register sweep (zero double-shift overhead on misses). -/
def sweepR3Oct (surv : B16Tree12) (invDil invPres presMask survPres dirMask dilMask r' W maskW v_sub v_top2 start s : Nat) :
    Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | k + 1, wg, wf, q =>
    (bif Nat.beq (Nat.land (Nat.shiftRight invDil (Nat.land (Nat.shiftRight (Nat.add wg v_top2) 2) dilMask)) 1) 1 then true
     else checkKeyR surv invDil invPres presMask survPres dirMask dilMask r' W (Nat.land (Nat.add (Nat.land wf maskW) v_sub) maskW) s (Nat.sub start q)) &&
    (bif Nat.beq (Nat.land (Nat.shiftRight invDil (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight wg 1) v_top2) 2) dilMask)) 1) 1 then true
     else checkKeyR surv invDil invPres presMask survPres dirMask dilMask r' W (Nat.land (Nat.add (Nat.land (Nat.shiftRight wf 1) maskW) v_sub) maskW) s (Nat.sub start (Nat.add q 1))) &&
    (bif Nat.beq (Nat.land (Nat.shiftRight invDil (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight wg 2) v_top2) 2) dilMask)) 1) 1 then true
     else checkKeyR surv invDil invPres presMask survPres dirMask dilMask r' W (Nat.land (Nat.add (Nat.land (Nat.shiftRight wf 2) maskW) v_sub) maskW) s (Nat.sub start (Nat.add q 2))) &&
    (bif Nat.beq (Nat.land (Nat.shiftRight invDil (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight wg 3) v_top2) 2) dilMask)) 1) 1 then true
     else checkKeyR surv invDil invPres presMask survPres dirMask dilMask r' W (Nat.land (Nat.add (Nat.land (Nat.shiftRight wf 3) maskW) v_sub) maskW) s (Nat.sub start (Nat.add q 3))) &&
    (bif Nat.beq (Nat.land (Nat.shiftRight invDil (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight wg 4) v_top2) 2) dilMask)) 1) 1 then true
     else checkKeyR surv invDil invPres presMask survPres dirMask dilMask r' W (Nat.land (Nat.add (Nat.land (Nat.shiftRight wf 4) maskW) v_sub) maskW) s (Nat.sub start (Nat.add q 4))) &&
    (bif Nat.beq (Nat.land (Nat.shiftRight invDil (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight wg 5) v_top2) 2) dilMask)) 1) 1 then true
     else checkKeyR surv invDil invPres presMask survPres dirMask dilMask r' W (Nat.land (Nat.add (Nat.land (Nat.shiftRight wf 5) maskW) v_sub) maskW) s (Nat.sub start (Nat.add q 5))) &&
    (bif Nat.beq (Nat.land (Nat.shiftRight invDil (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight wg 6) v_top2) 2) dilMask)) 1) 1 then true
     else checkKeyR surv invDil invPres presMask survPres dirMask dilMask r' W (Nat.land (Nat.add (Nat.land (Nat.shiftRight wf 6) maskW) v_sub) maskW) s (Nat.sub start (Nat.add q 6))) &&
    (bif Nat.beq (Nat.land (Nat.shiftRight invDil (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight wg 7) v_top2) 2) dilMask)) 1) 1 then true
     else checkKeyR surv invDil invPres presMask survPres dirMask dilMask r' W (Nat.land (Nat.add (Nat.land (Nat.shiftRight wf 7) maskW) v_sub) maskW) s (Nat.sub start (Nat.add q 7))) &&
    valB (Nat.shiftRight wg 8) fun wg' =>
    valB (Nat.shiftRight wf 8) fun wf' =>
    valB (Nat.add q 8) fun q' =>
    sweepR3Oct surv invDil invPres presMask survPres dirMask dilMask r' W maskW v_sub v_top2 start s k wg' wf' q'

def piecesR3Loop (surv : B16Tree12) (invDil invPres presMask survPres dirMask dilMask r' W maskW span v_sub v_top2 start s : Nat) :
    Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | k + 1, us_cur, q, rem =>
    valB (Nat.land us_cur m62R3) fun wf =>
    valB (Nat.shiftRight wf r') fun wg =>
    valB (minR3 span rem) fun cnt =>
    valB (Nat.shiftRight cnt 3) fun nOct =>
    valB (Nat.shiftLeft nOct 3) fun sh8 =>
    sweepR3Oct surv invDil invPres presMask survPres dirMask dilMask r' W maskW v_sub v_top2 start s nOct wg wf q &&
    valB (Nat.shiftRight wg sh8) fun wg_rem =>
    valB (Nat.shiftRight wf sh8) fun wf_rem =>
    valB (Nat.add q sh8) fun q_rem =>
    sweepR3Rem surv invDil invPres presMask survPres dirMask dilMask r' W maskW v_sub v_top2 start s (Nat.land cnt 7) wg_rem wf_rem q_rem &&
    valB (Nat.shiftRight us_cur span) fun us_next =>
    valB (Nat.add q span) fun q_next =>
    valB (Nat.sub rem span) fun rem_next =>
    piecesR3Loop surv invDil invPres presMask survPres dirMask dilMask r' W maskW span v_sub v_top2 start s k us_next q_next rem_next

def piecesR3 (surv : B16Tree12) (invDil invPres presMask survPres dirMask dilMask r' width W maskW v_sub v_top2 start s us q_lo q_cnt : Nat) :
    Bool :=
  valB (Nat.sub 62 width) fun span =>
  valB (Nat.shiftRight us q_lo) fun us_init =>
  piecesR3Loop surv invDil invPres presMask survPres dirMask dilMask r' W maskW span v_sub v_top2 start s
    (Nat.div (Nat.sub (Nat.add q_cnt span) 1) span) us_init q_lo q_cnt

def sweepR3HighD (surv : B16Tree12) (invDil invPres presMask survPres dirMask dilMask r' start W maskW v_sub s us : Nat) :
    Nat → Nat → Bool
  | 0, _ => true
  | cnt + 1, d =>
    valB (Nat.land (Nat.add (Nat.land (Nat.shiftRight (Nat.shiftLeft us d) start) maskW) v_sub) maskW)
      fun kR =>
    checkKeyR surv invDil invPres presMask survPres dirMask dilMask r' W kR s d &&
      valB (Nat.add d 1) fun d' =>
      sweepR3HighD surv invDil invPres presMask survPres dirMask dilMask r' start W maskW v_sub s us cnt d'

def checkSideRLoop (surv : B16Tree12) (invDil invPres presMask survPres dirMask dilMask r' : Nat)
    (s_unsh_cap T base_alg D_lo D_cap : Nat) (D_many : Bool)
    (s_lo start width W maskW top_d maskSW s_step stepMulS : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | cnt + 1, s, c_s =>
    (if Nat.ble s_lo s && Nat.blt s (Nat.add start width) then
       valB (minR3 s_unsh_cap (Nat.add s T)) fun s_unsh =>
       valB (Nat.div (Nat.sub (Nat.mul 1585 s_unsh) 1) 1000) fun k_max =>
       if Nat.ble (Nat.add base_alg D_lo) k_max then
         valB (Nat.sub k_max base_alg) fun d_alg =>
         valB (maxR3 D_lo (Nat.sub top_d s)) fun d_sw =>
         valB (if D_many then d_sw else minR3 D_cap d_sw) fun d_top_raw =>
         valB (minR3 d_top_raw d_alg) fun d_hi =>
         if Nat.ble D_lo d_hi then
           valB (Nat.land (Nat.shiftLeft c_s s) maskSW) fun us =>
           valB (Nat.land (Nat.shiftRight us start) maskW) fun us_hi =>
           valB (Nat.sub W us_hi) fun v_sub =>
           valB (Nat.shiftRight (Nat.sub (Nat.add v_sub W) 1) r') fun v_top2 =>
           (if Nat.ble D_lo start then
              valB (minR3 d_hi start) fun d_top =>
              piecesR3 surv invDil invPres presMask survPres dirMask dilMask r'
                width W maskW v_sub v_top2 start s us
                (Nat.sub start d_top) (Nat.add (Nat.sub d_top D_lo) 1)
            else true) &&
           (if Nat.blt start d_hi then
              valB (maxR3 D_lo (Nat.add start 1)) fun d_lo2 =>
              sweepR3HighD surv invDil invPres presMask survPres dirMask dilMask r' start W maskW v_sub s us
                (Nat.add (Nat.sub d_hi d_lo2) 1) d_lo2
            else true)
         else true
       else true
     else true) &&
    valB (Nat.land (Nat.mul stepMulS c_s) maskSW) fun c_next =>
    valB (Nat.sub s s_step) fun s_next =>
    checkSideRLoop surv invDil invPres presMask survPres dirMask dilMask r'
      s_unsh_cap T base_alg D_lo D_cap D_many s_lo start width W maskW top_d maskSW s_step stepMulS
      cnt s_next c_next

/-- Verifies Side R on grid points `s = s_lo + j * s_step` for `j ∈ [j_lo, j_hi)`. -/
def checkSideRRange (pt : R3Table) (N B L_lo D_lo D_cap : Nat) (D_many : Bool)
    (T G width s_lo s_hi s_step j_lo j_hi : Nat) : Bool :=
  Nat.ble 8 N && Nat.ble (Nat.add N 18) B && Nat.ble 1 L_lo && Nat.ble L_lo N &&
  Nat.ble 1 D_lo && Nat.blt D_lo 65536 && Nat.ble 2 s_lo && Nat.ble s_lo s_hi && Nat.ble s_hi B &&
  Nat.blt B 65536 && Nat.ble 20 width && Nat.ble width 35 &&
  Nat.ble 1 s_step && Nat.ble j_lo j_hi &&
  valB (Nat.add (Nat.div (Nat.sub s_hi s_lo) s_step) 1) fun tot_j =>
  Nat.ble j_hi tot_j &&
  (Nat.beq j_lo j_hi ||
    valB (Nat.sub (Nat.add B 1) N) fun t =>
    Nat.ble (Nat.add (Nat.add T G) width) (Nat.add (Nat.add L_lo D_lo) t) &&
    Nat.ble 4 pt.dilBits && Nat.ble (Nat.add pt.dilBits 3) width &&
    Nat.beq pt.dilShift (Nat.sub width pt.dilBits) &&
    valB (Nat.sub (Nat.shiftLeft 1 pt.dilBits) 1) fun dilMask =>
    pt.dilTest dilMask && pt.dilTest (Nat.sub dilMask 1) &&
    valB pt.invDil fun invDil =>
    valB pt.invPres fun invPres =>
    valB pt.presMask fun presMask =>
    valB pt.survPres fun survPres =>
    valB pt.dirMask fun dirMask =>
    valB (Nat.sub pt.dilShift 2) fun r' =>
    valB (minR3 B (Nat.sub (Nat.add N 19) L_lo)) fun s_unsh_cap =>
    valB (Nat.add (Nat.sub B N) L_lo) fun base_alg =>
    valB (Nat.add N G) fun Np =>
    valB (Nat.sub Np L_lo) fun start =>
    valB (maxR3 (Nat.add start width) Np) fun SW =>
    Nat.blt SW 65536 && (D_many || Nat.blt D_cap 65536) &&
    valB (Nat.shiftLeft 1 width) fun W =>
    valB (Nat.sub W 1) fun maskW =>
    valB (Nat.sub (Nat.shiftLeft 1 SW) 1) fun maskSW =>
    valB (Nat.add s_lo (Nat.mul (Nat.sub j_hi 1) s_step)) fun s_top =>
    Nat.ble s_top s_hi &&
    valB (powModAux maskSW 20 3 s_top 1) fun pow3_hi =>
    valB (invOddFast pow3_hi maskSW SW) fun c_init =>
    valB (powModAux maskSW 20 3 s_step 1) fun stepMulS =>
      Nat.beq (Nat.land (Nat.mul pow3_hi c_init) maskSW) 1 &&
      Nat.beq (Nat.land stepMulS 1) 1 &&
      checkSideRLoop pt.surv invDil invPres presMask survPres dirMask dilMask r'
        s_unsh_cap T base_alg D_lo D_cap D_many
        s_lo start width W maskW SW maskSW s_step stepMulS (Nat.sub j_hi j_lo) s_top c_init)

/-! ## Part 5: Pass L — 62-Bit Register Sweep, Shifted `S' ≥ start + width`, & Candidate Replay -/

def checkHitShiftedLargeS (ctzFuel twoN B T twoNp maskNp vaNp uaNp l_hi idx : Nat) : Bool :=
  if Nat.ble idx l_hi then
    valB (Nat.sub l_hi idx) fun l =>
    valB (Nat.land (Nat.sub (Nat.add vaNp twoNp) (Nat.land (Nat.shiftLeft uaNp l) maskNp)) maskNp)
      fun cand =>
      restoreR3 ctzFuel twoN B T cand
  else true

def evalSurvCollision (ctzFuel twoN B T Np twoNp maskNp A l vaNp uaNp tL entry : Nat) : Bool :=
  valB (Nat.shiftRight entry 32) fun tR =>
  valB (Nat.land (Nat.shiftRight entry 16) 65535) fun s =>
  bif Nat.blt A s && Nat.ble tR (Nat.add tL 1) && Nat.ble tL (Nat.add tR 2) then
    valB (Nat.land entry 65535) fun d =>
    valB (powModAux maskNp 20 3 s 1) fun pow3_s =>
    valB (invOddFast pow3_s maskNp Np) fun c_s =>
    Nat.beq (Nat.land (Nat.mul pow3_s c_s) maskNp) 1 &&
    valB (Nat.land (Nat.shiftLeft c_s s) maskNp) fun usNp =>
    valB (Nat.land (Nat.sub (Nat.add usNp twoNp) (Nat.land (Nat.shiftLeft usNp d) maskNp)) maskNp)
      fun diffS =>
    valB (Nat.land (Nat.add vaNp (Nat.shiftLeft (Nat.sub (Nat.add diffS twoNp) uaNp) l)) maskNp)
      fun cand =>
      restoreR3 ctzFuel twoN B T cand
  else true

def testSideLKey (surv : B16Tree12)
    (invDil invPres presMask survPres dirMask dilMask r' ctzFuel twoN B T Np twoNp maskNp A l vaNp uaNp tL : Nat) : Bool :=
  valB (Nat.shiftRight tL 2) fun bin =>
  activeRaw invDil invPres presMask dilMask r' bin &&
    (!b20Test survPres (Nat.land bin 524287) ||
      survRun surv (Nat.land bin dirMask)
        (evalSurvCollision ctzFuel twoN B T Np twoNp maskNp A l vaNp uaNp tL))

def sweepL3Word (surv : B16Tree12)
    (invDil invPres presMask survPres dirMask dilMask r' ctzFuel twoN B T Np twoNp maskNp W maskW v_subL A vaNp uaNp : Nat) :
    Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, word, l =>
    (valB (Nat.land (Nat.add (Nat.land word maskW) v_subL) maskW) fun kL =>
     testSideLKey surv invDil invPres presMask survPres dirMask dilMask r' ctzFuel twoN B T Np twoNp maskNp A l vaNp uaNp kL &&
       (!Nat.ble kL 1 ||
         testSideLKey surv invDil invPres presMask survPres dirMask dilMask r' ctzFuel twoN B T Np twoNp maskNp A l vaNp uaNp (Nat.add kL W))) &&
      valB (Nat.shiftRight word 1) fun word' =>
      valB (Nat.add l 1) fun l' =>
      sweepL3Word surv invDil invPres presMask survPres dirMask dilMask r' ctzFuel twoN B T Np twoNp maskNp W maskW v_subL A vaNp uaNp
        n word' l'

def piecesL3Loop (surv : B16Tree12)
    (invDil invPres presMask survPres dirMask dilMask r' ctzFuel twoN B T Np twoNp maskNp W maskW span v_subL A vaNp uaNp : Nat) :
    Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | k + 1, va_cur, l, rem =>
    valB (Nat.land va_cur m62R3) fun word =>
    sweepL3Word surv invDil invPres presMask survPres dirMask dilMask r' ctzFuel twoN B T Np twoNp maskNp W maskW v_subL A vaNp uaNp
      (minR3 span rem) word l &&
      valB (Nat.shiftRight va_cur span) fun va_next =>
      valB (Nat.add l span) fun l_next =>
      valB (Nat.sub rem span) fun rem_next =>
      piecesL3Loop surv invDil invPres presMask survPres dirMask dilMask r' ctzFuel twoN B T Np twoNp maskNp W maskW span v_subL A vaNp uaNp
        k va_next l_next rem_next

def piecesL3 (surv : B16Tree12)
    (invDil invPres presMask survPres dirMask dilMask r' ctzFuel twoN B T Np twoNp maskNp width W maskW start v_subL A va vaNp uaNp l_lo l_cnt : Nat) :
    Bool :=
  valB (Nat.sub 62 width) fun span =>
  valB (Nat.shiftRight va (Nat.add start l_lo)) fun va_init =>
  piecesL3Loop surv invDil invPres presMask survPres dirMask dilMask r' ctzFuel twoN B T Np twoNp maskNp W maskW span v_subL A vaNp uaNp
    (Nat.div (Nat.sub (Nat.add l_cnt span) 1) span) va_init l_lo l_cnt

def checkSideLOneA (surv : B16Tree12)
    (invDil invPres presMask survPres dirMask dilMask r' ctzFuel N twoN B T Np twoNp maskNp maskP L_lo L_cap : Nat) (L_many : Bool)
    (s_hi start width W maskW A c_A : Nat) : Bool :=
  valB (Nat.land (Nat.shiftLeft c_A A) maskP) fun ua =>
  Nat.ble 1 ua &&
  valB (Nat.sub ua 1) fun va =>
  valB (Nat.land va maskNp) fun vaNp =>
  valB (Nat.land ua maskNp) fun uaNp =>
  valB (Nat.sub (Nat.sub N 1) A) fun max_l =>
  valB (if L_many then max_l else minR3 L_cap max_l) fun l_hi =>
  if Nat.ble L_lo l_hi then
    (if Nat.ble (Nat.add start width) s_hi && (Nat.ble 23 A || Nat.ble W (Nat.pow 3 A)) then
       valB (Nat.add (Nat.sub l_hi L_lo) 1) fun l_cnt =>
       valB (Nat.sub (Nat.shiftLeft 1 l_cnt) 1) fun maskLC =>
       valB (Nat.shiftRight ua (Nat.sub Np l_hi)) fun u_sh =>
       valB (Nat.xor u_sh maskP) fun nu_sh =>
       valB (Nat.land (Nat.shiftRight va Np) 1048575) fun h20 =>
       valB (Nat.shiftRight h20 4) fun p0 =>
       bindB (Nat.land (shiftAnd16Flat u_sh nu_sh p0) maskLC) fun z0 =>
       scanTurboHits ctzFuel (Nat.add l_cnt 1) z0
         (checkHitShiftedLargeS ctzFuel twoN B T twoNp maskNp vaNp uaNp l_hi) &&
       (if Nat.beq (Nat.land h20 15) 0 then
          valB (Nat.shiftRight (Nat.land (Nat.add h20 1048575) 1048575) 4) fun p1 =>
          bindB (Nat.land (shiftAnd16Flat u_sh nu_sh p1) maskLC) fun z1 =>
          scanTurboHits ctzFuel (Nat.add l_cnt 1) z1
            (checkHitShiftedLargeS ctzFuel twoN B T twoNp maskNp vaNp uaNp l_hi)
        else true)
     else true) &&
    valB (Nat.land (Nat.shiftRight ua start) maskW) fun ua_s =>
    valB (Nat.sub W ua_s) fun v_subL =>
    piecesL3 surv invDil invPres presMask survPres dirMask dilMask r' ctzFuel twoN B T Np twoNp maskNp width W maskW start v_subL
      A va vaNp uaNp L_lo (Nat.add (Nat.sub l_hi L_lo) 1)
  else true

def checkSideLCluster (surv : B16Tree12)
    (invDil invPres presMask survPres dirMask dilMask r' ctzFuel N twoN B T Np twoNp maskNp maskP L_lo L_cap : Nat) (L_many : Bool)
    (s_hi start width W maskW A_hi : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | r_cnt + 1, A, c_A =>
    (!Nat.blt A A_hi ||
      checkSideLOneA surv invDil invPres presMask survPres dirMask dilMask r'
        ctzFuel N twoN B T Np twoNp maskNp maskP L_lo L_cap L_many
        s_hi start width W maskW A c_A) &&
    valB (Nat.land (Nat.mul 3 c_A) maskP) fun c_prev =>
    valB (Nat.sub A 1) fun A_prev =>
    checkSideLCluster surv invDil invPres presMask survPres dirMask dilMask r'
      ctzFuel N twoN B T Np twoNp maskNp maskP L_lo L_cap L_many
      s_hi start width W maskW A_hi r_cnt A_prev c_prev

def checkSideLLoop (surv : B16Tree12)
    (invDil invPres presMask survPres dirMask dilMask r' ctzFuel N twoN B T Np twoNp maskNp maskP L_lo L_cap : Nat) (L_many : Bool)
    (s_hi start width W maskW A_hi A_step K_step stepMul : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | cnt + 1, A_blk_top, c_blk_top =>
    checkSideLCluster surv invDil invPres presMask survPres dirMask dilMask r'
      ctzFuel N twoN B T Np twoNp maskNp maskP L_lo L_cap L_many
      s_hi start width W maskW A_hi K_step A_blk_top c_blk_top &&
    valB (Nat.land (Nat.mul stepMul c_blk_top) maskP) fun c_prev =>
    valB (Nat.sub A_blk_top A_step) fun A_prev =>
    checkSideLLoop surv invDil invPres presMask survPres dirMask dilMask r'
      ctzFuel N twoN B T Np twoNp maskNp maskP L_lo L_cap L_many
      s_hi start width W maskW A_hi A_step K_step stepMul cnt A_prev c_prev

/-- Verifies Side L on dual-decimated clusters `A = A_lo + i * A_step + r` (`0 ≤ r < K_step`, `A < A_hi`)
for `i ∈ [i_lo, i_hi)`. -/
def checkSideLRange (pt : R3Table) (N B L_lo L_cap : Nat) (L_many : Bool)
    (D_lo T G width A_lo A_hi A_step K_step s_hi i_lo i_hi : Nat) : Bool :=
  Nat.ble 8 N && Nat.ble (Nat.add N 18) B && Nat.ble 1 L_lo && Nat.ble L_lo N &&
  Nat.ble 1 D_lo && Nat.ble 1 A_lo && Nat.ble A_lo A_hi && Nat.ble A_hi N &&
  Nat.ble 1 K_step && Nat.ble K_step A_step && Nat.ble i_lo i_hi &&
  valB (Nat.div (Nat.add (Nat.sub A_hi A_lo) (Nat.sub A_step 1)) A_step) fun tot_i =>
  Nat.ble i_hi tot_i &&
  (Nat.beq i_lo i_hi ||
    valB (Nat.sub (Nat.add B 1) N) fun t =>
    Nat.ble (Nat.add (Nat.add T G) width) (Nat.add (Nat.add L_lo D_lo) t) &&
    Nat.ble 20 width && Nat.ble width 35 &&
    Nat.ble 4 pt.dilBits && Nat.ble (Nat.add pt.dilBits 3) width &&
    Nat.beq pt.dilShift (Nat.sub width pt.dilBits) &&
    Nat.blt T 1048576 && Nat.ble (pow3Fast T) (Nat.shiftLeft 1 (Nat.add T G)) &&
    valB (Nat.sub (Nat.shiftLeft 1 pt.dilBits) 1) fun dilMask =>
    valB pt.invDil fun invDil =>
    valB pt.invPres fun invPres =>
    valB pt.presMask fun presMask =>
    valB pt.survPres fun survPres =>
    valB pt.dirMask fun dirMask =>
    valB (Nat.sub pt.dilShift 2) fun r' =>
    valB (Nat.add N G) fun Np =>
    valB (Nat.add (Nat.add Np N) 128) fun P =>
    valB (Nat.add (Nat.shiftRight (Nat.add B Np) 8) 64) fun ctzFuel =>
    valB (Nat.sub Np L_lo) fun start =>
    valB (Nat.shiftLeft 1 N) fun twoN =>
    valB (Nat.shiftLeft 1 Np) fun twoNp =>
    valB (Nat.sub twoNp 1) fun maskNp =>
    valB (Nat.sub (Nat.shiftLeft 1 P) 1) fun maskP =>
    valB (Nat.shiftLeft 1 width) fun W =>
    valB (Nat.sub W 1) fun maskW =>
    valB (Nat.add A_lo (Nat.mul (Nat.sub i_hi 1) A_step)) fun A_base_top =>
    Nat.blt A_base_top A_hi &&
    valB (Nat.add A_base_top (Nat.sub K_step 1)) fun A_blk_top =>
    valB (powModAux maskP 20 3 A_blk_top 1) fun pow3_top =>
    valB (invOddFast pow3_top maskP P) fun c_top =>
    valB (powModAux maskP 20 3 A_step 1) fun stepMul =>
      Nat.beq (Nat.land (Nat.mul pow3_top c_top) maskP) 1 &&
      Nat.beq (Nat.land stepMul 1) 1 &&
      checkSideLLoop pt.surv invDil invPres presMask survPres dirMask dilMask r'
        ctzFuel N twoN B T Np twoNp maskNp maskP L_lo L_cap L_many
        s_hi start width W maskW A_hi A_step K_step stepMul (Nat.sub i_hi i_lo) A_blk_top c_top)

inductive CertSideR3 (pt : R3Table) (N B L_lo D_lo D_cap : Nat) (D_many : Bool)
    (T G width s_lo s_hi s_step : Nat) : Nat → Nat → Prop where
  | leaf {lo hi : Nat}
      (h : checkSideRRange pt N B L_lo D_lo D_cap D_many T G width s_lo s_hi s_step lo hi = true) :
      CertSideR3 pt N B L_lo D_lo D_cap D_many T G width s_lo s_hi s_step lo hi
  | join {lo mid hi : Nat}
      (h1 : CertSideR3 pt N B L_lo D_lo D_cap D_many T G width s_lo s_hi s_step lo mid)
      (h2 : CertSideR3 pt N B L_lo D_lo D_cap D_many T G width s_lo s_hi s_step mid hi) :
      CertSideR3 pt N B L_lo D_lo D_cap D_many T G width s_lo s_hi s_step lo hi

inductive CertSideL3 (pt : R3Table) (N B L_lo L_cap : Nat) (L_many : Bool)
    (D_lo T G width A_lo A_hi A_step K_step s_hi : Nat) : Nat → Nat → Prop where
  | leaf {lo hi : Nat}
      (h : checkSideLRange pt N B L_lo L_cap L_many D_lo T G width A_lo A_hi A_step K_step s_hi lo hi = true) :
      CertSideL3 pt N B L_lo L_cap L_many D_lo T G width A_lo A_hi A_step K_step s_hi lo hi
  | join {lo mid hi : Nat}
      (h1 : CertSideL3 pt N B L_lo L_cap L_many D_lo T G width A_lo A_hi A_step K_step s_hi lo mid)
      (h2 : CertSideL3 pt N B L_lo L_cap L_many D_lo T G width A_lo A_hi A_step K_step s_hi mid hi) :
      CertSideL3 pt N B L_lo L_cap L_many D_lo T G width A_lo A_hi A_step K_step s_hi lo hi

end Collatz.RiseCapsStaticR3Kernel
