import Collatz.RiseCapsKernel

/-!
# Zero-Mathlib Pure-Prelude High-Bit 2-Rise Kernel Evaluator (`Collatz.RiseCapsTurboKernel`)

Pure `Init`-only 30-bit flat Shift-And SWAR evaluator for high-bit two-rise caps (`t ≥ 17`,
`N ≥ 200,000`), featuring:
1. Range-local 2-adic precision `P = (N - a_lo) + 64` (halving average GMP bit-width across
   `[0, N]` and eliminating per-step `1 <<< (A + 14)` / `c_sub` big-int allocations).
2. Fast `O(M(P))` doubling-precision Hensel Newton inversion `invOddFast` applied to
   `powModAux maskP 25 3 a_hi 1`.
3. 16384-bit jump trailing-zero oracle `turboCtz` and 30-bit flat Shift-And `shiftAnd30Flat`
   (6-bit low drop so the borrow-1 pattern coincides with the borrow-0 pattern 63/64 of steps,
   and false-positive hit density is `< 2^{-30}` per bit).
4. 10-bit 32-bit-register SWAR prefilter `shiftAnd10Tiny` skipping `checkSmallL_R2` recursion on
   `> 98%` of steps, plus 6-bit modular prefilter for `checkMidL_R2`.
-/

namespace Collatz.RiseCapsTurboKernel

open Collatz.RiseCapsKernel

def turboCtzAux (m256 m2048 m16384 : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, x, acc =>
    if Nat.beq x 0 then acc
    else if Nat.beq (Nat.land x 1) 1 then acc
    else if Nat.beq (Nat.land x 18446744073709551615) 0 then
      if Nat.beq (Nat.land x m256) 0 then
        if Nat.beq (Nat.land x m2048) 0 then
          if Nat.beq (Nat.land x m16384) 0 then
            bindN (Nat.shiftRight x 16384) fun x' =>
            bindN (Nat.add acc 16384) fun acc' =>
            turboCtzAux m256 m2048 m16384 fuel x' acc'
          else
            bindN (Nat.shiftRight x 2048) fun x' =>
            bindN (Nat.add acc 2048) fun acc' =>
            turboCtzAux m256 m2048 m16384 fuel x' acc'
        else
          bindN (Nat.shiftRight x 256) fun x' =>
          bindN (Nat.add acc 256) fun acc' =>
          turboCtzAux m256 m2048 m16384 fuel x' acc'
      else
        bindN (Nat.shiftRight x 64) fun x' =>
        bindN (Nat.add acc 64) fun acc' =>
        turboCtzAux m256 m2048 m16384 fuel x' acc'
    else if Nat.beq (Nat.land x 255) 0 then
      bindN (Nat.shiftRight x 8) fun x' =>
      bindN (Nat.add acc 8) fun acc' =>
      turboCtzAux m256 m2048 m16384 fuel x' acc'
    else
      bindN (Nat.shiftRight x 1) fun x' =>
      bindN (Nat.add acc 1) fun acc' =>
      turboCtzAux m256 m2048 m16384 fuel x' acc'

def turboCtz (fuel x : Nat) : Nat :=
  if Nat.beq x 0 then 0
  else if Nat.beq (Nat.land x 1) 1 then 0
  else
    bindN (Nat.sub (Nat.shiftLeft 1 256) 1) fun m256 =>
    bindN (Nat.sub (Nat.shiftLeft 1 2048) 1) fun m2048 =>
    bindN (Nat.sub (Nat.shiftLeft 1 16384) 1) fun m16384 =>
    turboCtzAux m256 m2048 m16384 fuel x 0

def scanTurboHitsAux (ctzFuel : Nat) : Nat → Nat → (Nat → Bool) → Bool
  | 0, z, _ => Nat.beq z 0
  | fuel + 1, z, checkBit =>
    if Nat.beq z 0 then true
    else
      bindB (turboCtz ctzFuel z) fun b =>
        Nat.beq (Nat.land (Nat.shiftRight z b) 1) 1 && checkBit b &&
        bindB (Nat.xor z (Nat.shiftLeft 1 b)) fun z' =>
        scanTurboHitsAux ctzFuel fuel z' checkBit

def scanTurboHits (ctzFuel fuel z : Nat) (checkBit : Nat → Bool) : Bool :=
  if Nat.beq z 0 then true else scanTurboHitsAux ctzFuel fuel z checkBit

def invOddDoublingAux (oddVal maskP P : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => Nat.land x maskP
  | fuel + 1, bits, x =>
    if Nat.ble P bits then Nat.land x maskP
    else
      bindN (Nat.mul 2 bits) fun bits' =>
      bindN (if Nat.ble P bits' then maskP else Nat.sub (Nat.shiftLeft 1 bits') 1) fun curMask =>
      bindN (Nat.land oddVal curMask) fun a_cur =>
      bindN (Nat.land (Nat.mul a_cur x) curMask) fun prod =>
      bindN (Nat.land (Nat.mul x (Nat.sub (Nat.add curMask 3) prod)) curMask) fun x' =>
      invOddDoublingAux oddVal maskP P fuel bits' x'

def invOddFast (oddVal maskP P : Nat) : Nat :=
  let x0 := Nat.land (Nat.xor (Nat.mul 3 (Nat.land oddVal 31)) 2) 31
  invOddDoublingAux oddVal maskP P 26 5 x0

def shiftAnd10Tiny (c nc p : Nat) : Nat :=
  let s := if Nat.beq (Nat.land (Nat.shiftRight p 9) 1) 1 then c else nc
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

def shiftAnd30Flat (c nc p : Nat) : Nat :=
  let s := if Nat.beq (Nat.land (Nat.shiftRight p 29) 1) 1 then c else nc
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 28) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 27) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 26) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 25) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 24) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 23) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 22) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 21) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 20) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 19) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 18) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 17) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 16) 1) 1 then c else nc)
  let s := Nat.land (Nat.shiftRight s 1) (if Nat.beq (Nat.land (Nat.shiftRight p 15) 1) 1 then c else nc)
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
  Nat.shiftRight s 6

def fastR2LoopTurbo30 (ctzFuel N B t t1Pow mask128 maskP : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | cnt' + 1, a, c, maskLim =>
    bindB (Nat.sub N a) fun A =>
    bindB (if Nat.ble 18 A then Nat.add (Nat.shiftLeft maskLim 1) 1 else 0) fun maskLimNext =>
    (if Nat.ble a (Nat.add t 1) && Nat.blt a N && Nat.blt (Nat.pow 3 a) t1Pow then
       true
     else
       let m64 := 18446744073709551615
       bindB (Nat.land (Nat.shiftRight c A) m64) fun h64 =>
       (if Nat.beq A 0 || Nat.ble h64 1 then testCandR2 ctzFuel B a A c 0 else true) &&
       (if Nat.beq A 0 then true
        else
          bindB (if Nat.ble 18 A then 18 else A) fun lim18 =>
          bindB (Nat.land (Nat.shiftRight c (Nat.sub A lim18)) mask128) fun c_win =>
          bindB (Nat.land c m64) fun c_lo =>
          (let m32 := 4294967295
           bindB (Nat.land c_win m32) fun cw32 =>
           bindB (Nat.xor cw32 m32) fun ncw32 =>
           bindB (Nat.land h64 16383) fun h14 =>
           bindB (Nat.shiftRight h14 4) fun ps0 =>
           if Nat.beq (Nat.land (shiftAnd10Tiny cw32 ncw32 ps0) 262143) 0 &&
              (!Nat.beq (Nat.land h14 15) 0 ||
               Nat.beq (Nat.land (shiftAnd10Tiny cw32 ncw32
                 (Nat.shiftRight (Nat.land (Nat.add h14 16383) 16383) 4)) 262143) 0) then
             true
           else
             checkSmallL_R2 ctzFuel B t a A c lim18 c_win h64 lim18) &&
          (if Nat.ble (Nat.land h64 15) 1 then checkMidL_R2 ctzFuel B t a A c c_lo h64 63
           else if Nat.ble (Nat.land (Nat.sub (Nat.add h64 64) (Nat.land (Nat.shiftLeft c_lo 1) 63)) 63) 1 ||
                   Nat.ble (Nat.land (Nat.sub (Nat.add h64 64) (Nat.land (Nat.shiftLeft c_lo 2) 63)) 63) 1 ||
                   Nat.ble (Nat.land (Nat.sub (Nat.add h64 64) (Nat.land (Nat.shiftLeft c_lo 3) 63)) 63) 1 then
             checkMidL_R2 ctzFuel B t a A c c_lo h64 3
           else true)) &&
       (if Nat.ble 19 A then
          let m36 := 68719476735
          bindB (Nat.xor c maskP) fun nc =>
          bindB (Nat.land h64 m36) fun h36 =>
          bindB (Nat.shiftRight h36 6) fun p0 =>
          bindB (Nat.land (shiftAnd30Flat c nc p0) maskLim) fun z0 =>
          scanTurboHits ctzFuel 256 z0 (checkHitFast28 ctzFuel B t a A c h64) &&
          (if Nat.beq (Nat.land h36 63) 0 then
             bindB (Nat.shiftRight (Nat.land (Nat.add h36 m36) m36) 6) fun p1 =>
             bindB (Nat.land (shiftAnd30Flat c nc p1) maskLim) fun z1 =>
             scanTurboHits ctzFuel 256 z1 (checkHitFast28 ctzFuel B t a A c h64)
           else true)
        else true)) &&
    bindB (Nat.land (Nat.mul 3 c) maskP) fun c_next =>
    bindB (Nat.sub a 1) fun a_next =>
    fastR2LoopTurbo30 ctzFuel N B t t1Pow mask128 maskP cnt' a_next c_next maskLimNext

def checkR2Turbo30Range (N B a_lo a_hi : Nat) : Bool :=
  Nat.ble 1 N && Nat.ble (Nat.add N 16) B && Nat.ble a_lo a_hi && Nat.ble a_hi N &&
  bindB (Nat.sub (Nat.add B 1) N) fun t =>
  bindB (Nat.shiftLeft 1 (Nat.add t 1)) fun t1Pow =>
  bindB (Nat.sub (Nat.shiftLeft 1 128) 1) fun mask128 =>
  bindB (Nat.add (Nat.sub N a_lo) 64) fun P =>
  bindB (Nat.add (Nat.shiftRight (Nat.add B N) 10) 64) fun ctzFuel =>
  bindB (Nat.sub a_hi a_lo) fun cnt =>
  bindB (Nat.sub (Nat.shiftLeft 1 P) 1) fun maskP =>
  bindB (powModAux maskP 25 3 a_hi 1) fun pow3_hi =>
  bindB (invOddFast pow3_hi maskP P) fun c_init =>
  bindB (Nat.sub (Nat.shiftLeft 1 (Nat.sub (Nat.sub N a_hi) 18)) 1) fun maskLimInit =>
    Nat.beq (Nat.land (Nat.mul pow3_hi c_init) maskP) 1 &&
    fastR2LoopTurbo30 ctzFuel N B t t1Pow mask128 maskP cnt a_hi c_init maskLimInit

inductive CertTurboRange2 (N B : Nat) : Nat → Nat → Prop where
  | leaf {lo hi : Nat} (h : checkR2Turbo30Range N B lo hi = true) : CertTurboRange2 N B lo hi
  | join {lo mid hi : Nat} (h1 : CertTurboRange2 N B lo mid) (h2 : CertTurboRange2 N B mid hi) :
      CertTurboRange2 N B lo hi

end Collatz.RiseCapsTurboKernel
