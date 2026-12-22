/-!
# Zero-Mathlib Pure-Prelude Kernel Certificate Evaluators (`Collatz.RiseCapsKernel`)

Pure `Init`-only executable evaluators for 2-rise and 3-rise upper-bound certificates.
Having zero `Mathlib` imports keeps per-process `.olean` memory under ~390 MB (versus ~2.2 GB
with `Mathlib`) and allows certificate chains to start compiling immediately in parallel with
`Collatz.ResidueSieve` and `Mathlib`-dependent modules.
-/

namespace Collatz.RiseCapsKernel

def bindB (x : Nat) (f : Nat → Bool) : Bool :=
  match Nat.add 1 x with
  | 0 => false
  | y + 1 => f y

def bindN (x : Nat) (f : Nat → Nat) : Nat :=
  match Nat.add 1 x with
  | 0 => 0
  | y + 1 => f y

def bindStrict {α : Type} (d : α) (x : Nat) (f : Nat → α) : α :=
  match Nat.add 1 x with
  | 0 => d
  | y + 1 => f y

def fastCtzAux (m256 m1024 : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, x, acc =>
    if Nat.beq x 0 then acc
    else if Nat.beq (Nat.land x 1) 1 then acc
    else if Nat.beq (Nat.land x 15) 0 then
      if Nat.beq (Nat.land x 18446744073709551615) 0 then
        if Nat.beq (Nat.land x m256) 0 then
          if Nat.beq (Nat.land x m1024) 0 then
            bindN (Nat.shiftRight x 1024) fun x' =>
            bindN (Nat.add acc 1024) fun acc' =>
            fastCtzAux m256 m1024 fuel x' acc'
          else
            bindN (Nat.shiftRight x 256) fun x' =>
            bindN (Nat.add acc 256) fun acc' =>
            fastCtzAux m256 m1024 fuel x' acc'
        else
          bindN (Nat.shiftRight x 64) fun x' =>
          bindN (Nat.add acc 64) fun acc' =>
          fastCtzAux m256 m1024 fuel x' acc'
      else if Nat.beq (Nat.land x 65535) 0 then
        bindN (Nat.shiftRight x 16) fun x' =>
        bindN (Nat.add acc 16) fun acc' =>
        fastCtzAux m256 m1024 fuel x' acc'
      else
        bindN (Nat.shiftRight x 4) fun x' =>
        bindN (Nat.add acc 4) fun acc' =>
        fastCtzAux m256 m1024 fuel x' acc'
    else
      bindN (Nat.shiftRight x 1) fun x' =>
      bindN (Nat.add acc 1) fun acc' =>
      fastCtzAux m256 m1024 fuel x' acc'

def fastCtz (fuel x : Nat) : Nat :=
  if Nat.beq x 0 then 0
  else if Nat.beq (Nat.land x 1) 1 then 0
  else
    bindN (Nat.sub (Nat.shiftLeft 1 256) 1) fun m256 =>
    bindN (Nat.sub (Nat.shiftLeft 1 1024) 1) fun m1024 =>
    fastCtzAux m256 m1024 fuel x 0

def fastReplay (ctzFuel : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | 1, remB, n =>
    bindB (Nat.add n 1) fun np1 =>
    bindB (fastCtz ctzFuel np1) fun k =>
    bindB (Nat.shiftRight np1 k) fun q =>
      Nat.beq (Nat.land q 1) 1 && Nat.beq (Nat.shiftLeft q k) np1 && Nat.ble k remB
  | r' + 2, remB, n =>
    bindB (Nat.add n 1) fun np1 =>
    bindB (fastCtz ctzFuel np1) fun k =>
    bindB (Nat.shiftRight np1 k) fun q =>
      Nat.beq (Nat.land q 1) 1 && Nat.beq (Nat.shiftLeft q k) np1 && Nat.ble k remB &&
      bindB (Nat.sub (Nat.mul (Nat.pow 3 k) q) 1) fun peak =>
      bindB (fastCtz ctzFuel peak) fun d =>
      bindB (Nat.shiftRight peak d) fun n' =>
        Nat.ble 1 peak && Nat.beq (Nat.land n' 1) 1 && Nat.beq (Nat.shiftLeft n' d) peak &&
        fastReplay ctzFuel (r' + 1) (Nat.sub remB k) n'

def henselStep (maskP x : Nat) : Nat :=
  match Nat.add 1 x with
  | 0 => 0
  | xv + 1 =>
    match Nat.add 1 (Nat.land (Nat.mul 3 xv) maskP) with
    | 0 => 0
    | prod + 1 =>
      Nat.land (Nat.mul xv (Nat.sub (Nat.add maskP 3) prod)) maskP

def henselLoop : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | k + 1, maskP, x =>
    match Nat.add 1 (henselStep maskP x) with
    | 0 => 0
    | x' + 1 => henselLoop k maskP x'

def modPowMask : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | fuel + 1, maskP, base, exp, acc =>
    if Nat.beq exp 0 then acc
    else
      match Nat.add 1 base, Nat.add 1 acc with
      | b + 1, a + 1 =>
        let acc' := if Nat.beq (Nat.land exp 1) 1 then Nat.land (Nat.mul a b) maskP else a
        let base' := Nat.land (Nat.mul b b) maskP
        match Nat.add 1 base', Nat.add 1 acc' with
        | b' + 1, a' + 1 => modPowMask fuel maskP b' (Nat.shiftRight exp 1) a'
        | _, _ => 0
      | _, _ => 0

def invPow3Oracle (S P : Nat) : Nat :=
  match Nat.add 1 (Nat.sub (Nat.shiftLeft 1 P) 1) with
  | 0 => 0
  | maskP + 1 =>
    match Nat.add 1 (henselLoop 20 maskP 3) with
    | 0 => 0
    | inv3 + 1 => modPowMask 32 maskP inv3 S 1

def powModAux (maskP : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, exp, acc => if Nat.beq exp 0 then acc else 0
  | fuel + 1, base, exp, acc =>
    if Nat.beq exp 0 then acc
    else
      bindN (if Nat.beq (Nat.land exp 1) 1 then Nat.land (Nat.mul acc base) maskP else acc) fun acc' =>
      bindN (Nat.land (Nat.mul base base) maskP) fun base' =>
      powModAux maskP fuel base' (Nat.shiftRight exp 1) acc'

def scanSwarHitsAux (ctzFuel : Nat) : Nat → Nat → (Nat → Bool) → Bool
  | 0, z, _ => Nat.beq z 0
  | fuel + 1, z, checkBit =>
    if Nat.beq z 0 then true
    else
      bindB (fastCtz ctzFuel z) fun b =>
        Nat.testBit z b && checkBit b &&
        bindB (Nat.xor z (Nat.shiftLeft 1 b)) fun z' =>
        scanSwarHitsAux ctzFuel fuel z' checkBit

def scanSwarHits (ctzFuel fuel z : Nat) (checkBit : Nat → Bool) : Bool :=
  if Nat.beq z 0 then true else scanSwarHitsAux ctzFuel fuel z checkBit

def testCandR2 (ctzFuel B a A c l : Nat) : Bool :=
  if Nat.beq A 0 then
    fastReplay ctzFuel 2 B (Nat.sub (Nat.shiftLeft 1 a) 1)
  else
    bindB (Nat.sub (Nat.shiftLeft 1 A) 1) fun maskA =>
    bindB (if Nat.beq l 0 then Nat.land c maskA
           else Nat.land (Nat.sub (Nat.add (Nat.land c maskA) (Nat.shiftLeft 1 A))
             (Nat.land (Nat.shiftLeft c l) maskA)) maskA) fun u =>
      fastReplay ctzFuel 2 B (Nat.sub (Nat.shiftLeft u a) 1)

def checkSmallL_R2 (ctzFuel B t a A c lim0 c_win h : Nat) : Nat → Bool
  | 0 => true
  | l + 1 =>
    let lv := Nat.add l 1
    let w := if Nat.ble 64 (Nat.add t lv) then 64 else Nat.add t lv
    let mw := Nat.sub (Nat.shiftLeft 1 w) 1
    let g := Nat.land (Nat.shiftRight c_win (Nat.sub lim0 lv)) mw
    let ok :=
      if Nat.ble (Nat.land (Nat.sub (Nat.add h (Nat.shiftLeft 1 w)) g) mw) 1 then
        testCandR2 ctzFuel B a A c lv
      else true
    ok && checkSmallL_R2 ctzFuel B t a A c lim0 c_win h l

def checkMidL_R2 (ctzFuel B t a A c c_lo h : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let jv := Nat.add j 1
    let w := if Nat.ble 64 (Nat.add t (Nat.add A jv)) then 64 else Nat.add t (Nat.add A jv)
    let mw := Nat.sub (Nat.shiftLeft 1 w) 1
    let g := Nat.land (Nat.shiftLeft c_lo jv) mw
    if Nat.ble (Nat.land (Nat.sub (Nat.add h (Nat.shiftLeft 1 w)) g) mw) 1 then
      testCandR2 ctzFuel B a A c 0
    else
      checkMidL_R2 ctzFuel B t a A c c_lo h j

def shiftAnd28Flat (c nc p : Nat) : Nat :=
  let s := if Nat.beq (Nat.land (Nat.shiftRight p 27) 1) 1 then c else nc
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
  Nat.shiftRight s 4

def checkHitFast28 (ctzFuel B t a A c h64 q : Nat) : Bool :=
  if Nat.ble (Nat.add q 19) A then
    bindB (Nat.sub A q) fun l =>
    bindB (if Nat.ble 64 (Nat.add t l) then 64 else Nat.add t l) fun w =>
    bindB (Nat.sub (Nat.shiftLeft 1 w) 1) fun mw =>
    bindB (Nat.land (Nat.shiftRight c q) mw) fun g =>
    if Nat.ble (Nat.land (Nat.sub (Nat.add (Nat.land h64 mw) (Nat.shiftLeft 1 w)) g) mw) 1 then
      testCandR2 ctzFuel B a A c l
    else true
  else true

def fastR2Loop28 (ctzFuel N B t t1Pow mask128 maskP : Nat) : Nat → Nat → Nat → Nat → Bool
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
          checkSmallL_R2 ctzFuel B t a A c lim18 c_win h64 lim18 &&
          (if Nat.ble (Nat.land h64 15) 1 then checkMidL_R2 ctzFuel B t a A c c_lo h64 63
           else checkMidL_R2 ctzFuel B t a A c c_lo h64 3)) &&
       (if Nat.ble 19 A then
          bindB (Nat.sub (Nat.shiftLeft 1 (Nat.add A 14)) 1) fun maskSub =>
          bindB (Nat.land c maskSub) fun c_sub =>
          bindB (Nat.xor c_sub maskSub) fun nc_sub =>
          bindB (Nat.land h64 4294967295) fun h32 =>
          bindB (Nat.land (Nat.add h32 4294967295) 4294967295) fun hm32 =>
          bindB (Nat.shiftRight h32 4) fun p0 =>
          bindB (Nat.land (shiftAnd28Flat c_sub nc_sub p0) maskLim) fun z0 =>
          scanSwarHits ctzFuel 256 z0 (checkHitFast28 ctzFuel B t a A c h64) &&
          bindB (Nat.shiftRight hm32 4) fun p1 =>
          (if Nat.beq p1 p0 then true
           else
             bindB (Nat.land (shiftAnd28Flat c_sub nc_sub p1) maskLim) fun z1 =>
             scanSwarHits ctzFuel 256 z1 (checkHitFast28 ctzFuel B t a A c h64))
        else true)) &&
    bindB (Nat.land (Nat.mul 3 c) maskP) fun c_next =>
    bindB (Nat.sub a 1) fun a_next =>
    fastR2Loop28 ctzFuel N B t t1Pow mask128 maskP cnt' a_next c_next maskLimNext

def checkR2Fast28Range (N B a_lo a_hi : Nat) : Bool :=
  Nat.ble 1 N && Nat.ble (Nat.add N 12) B && Nat.ble a_lo a_hi && Nat.ble a_hi N &&
  bindB (Nat.sub (Nat.add B 1) N) fun t =>
  bindB (Nat.shiftLeft 1 (Nat.add t 1)) fun t1Pow =>
  bindB (Nat.sub (Nat.shiftLeft 1 128) 1) fun mask128 =>
  bindB (Nat.add N 64) fun P =>
  bindB (Nat.add (Nat.shiftRight (Nat.add B N) 8) 32) fun ctzFuel =>
  bindB (Nat.sub a_hi a_lo) fun cnt =>
  bindB (Nat.sub (Nat.shiftLeft 1 P) 1) fun maskP =>
  bindB (invPow3Oracle a_hi P) fun c_init =>
  bindB (powModAux maskP 24 3 a_hi 1) fun pow3_hi =>
  bindB (Nat.sub (Nat.shiftLeft 1 (Nat.sub (Nat.sub N a_hi) 18)) 1) fun maskLimInit =>
    Nat.beq (Nat.land (Nat.mul pow3_hi c_init) maskP) 1 &&
    fastR2Loop28 ctzFuel N B t t1Pow mask128 maskP cnt a_hi c_init maskLimInit

def checkHitLargeS28_R3 (ctzFuel N B t twoN maskN vk vaN uk k q_rel : Nat) : Bool :=
  bindB (Nat.add (Nat.add k 1) q_rel) fun q =>
  if Nat.ble (Nat.add q 19) N then
    bindB (Nat.sub N q) fun l =>
    bindB (if Nat.ble 64 (Nat.add t l) then 64 else Nat.add t l) fun wz =>
    bindB (Nat.shiftLeft 1 wz) fun two_wz =>
    bindB (Nat.sub two_wz 1) fun mwz =>
    bindB (Nat.land (Nat.shiftRight vk N) mwz) fun va_wz =>
    bindB (Nat.land (Nat.shiftRight uk q) mwz) fun ua_wz =>
    if Nat.ble (Nat.land (Nat.sub (Nat.add va_wz two_wz) ua_wz) mwz) 1 then
      fastReplay ctzFuel 3 B
        (Nat.land (Nat.sub (Nat.add vaN twoN) (Nat.land (Nat.shiftLeft uk l) maskN)) maskN)
    else true
  else true

def checkLargeS_Small18 (ctzFuel N B t twoN maskN vk vaN uk max_l : Nat) : Nat → Bool
  | 0 => true
  | l2 + 1 =>
    bindB (Nat.add l2 1) fun l =>
    (if Nat.ble l max_l then
       bindB (if Nat.ble 64 (Nat.add t l) then 64 else Nat.add t l) fun wz =>
       bindB (Nat.shiftLeft 1 wz) fun two_wz =>
       bindB (Nat.sub two_wz 1) fun mwz =>
       bindB (Nat.land (Nat.shiftRight vk N) mwz) fun va_wz =>
       bindB (Nat.shiftLeft uk l) fun ukl =>
       bindB (Nat.land (Nat.shiftRight ukl N) mwz) fun ua_wz =>
       if Nat.ble (Nat.land (Nat.sub (Nat.add va_wz two_wz) ua_wz) mwz) 1 then
         fastReplay ctzFuel 3 B (Nat.land (Nat.sub (Nat.add vaN twoN) (Nat.land ukl maskN)) maskN)
       else true
     else true) &&
    checkLargeS_Small18 ctzFuel N B t twoN maskN vk vaN uk max_l l2

def checkTablesR3Fast28RangeLoop (ctzFuel N B t t1Pow twoN maskP maskN : Nat) :
    Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | cnt + 1, k, c =>
    bindB (Nat.land (Nat.shiftLeft c k) maskP) fun uk =>
    bindB (Nat.land (Nat.mul 3 c) maskP) fun c_next =>
    bindB (Nat.sub k 1) fun k_next =>
    (if Nat.ble 1 k && Nat.ble k N then
       Nat.ble 1 uk &&
       bindB (Nat.sub uk 1) fun vk =>
       bindB (Nat.land vk maskN) fun vaN =>
       fastReplay ctzFuel 3 B vaN &&
       (if Nat.blt k N && !(Nat.ble k (Nat.add t 1) && Nat.blt (Nat.pow 3 k) t1Pow) then
          bindB (Nat.sub (Nat.sub N 1) k) fun max_l =>
          checkLargeS_Small18 ctzFuel N B t twoN maskN vk vaN uk max_l 18 &&
          (if Nat.ble 19 max_l then
             bindB (Nat.shiftRight uk (Nat.add k 1)) fun uk_sh =>
             bindB (Nat.sub (Nat.shiftLeft 1 (Nat.sub max_l 18)) 1) fun mLim =>
             bindB (Nat.sub (Nat.shiftLeft 1 (Nat.add max_l 32)) 1) fun mWin =>
             bindB (Nat.land uk_sh mWin) fun uk_win =>
             bindB (Nat.xor uk_win mWin) fun nuk_sh =>
             bindB (Nat.land (Nat.shiftRight vk N) 4294967295) fun h32 =>
             bindB (Nat.land (Nat.add h32 4294967295) 4294967295) fun hm32 =>
             bindB (Nat.shiftRight h32 4) fun p0 =>
             bindB (Nat.land (shiftAnd28Flat uk_win nuk_sh p0) mLim) fun z0 =>
             scanSwarHits ctzFuel 256 z0 (checkHitLargeS28_R3 ctzFuel N B t twoN maskN vk vaN uk k) &&
             bindB (Nat.shiftRight hm32 4) fun p1 =>
             (if Nat.beq p1 p0 then true
              else
                bindB (Nat.land (shiftAnd28Flat uk_win nuk_sh p1) mLim) fun z1 =>
                scanSwarHits ctzFuel 256 z1 (checkHitLargeS28_R3 ctzFuel N B t twoN maskN vk vaN uk k))
           else true)
        else true)
     else true) &&
    checkTablesR3Fast28RangeLoop ctzFuel N B t t1Pow twoN maskP maskN cnt k_next c_next

def checkTablesR3Fast28Range (N B k_lo k_hi : Nat) : Bool :=
  Nat.ble 8 N && Nat.ble (Nat.add N 12) B && Nat.ble k_lo k_hi && Nat.ble k_hi B &&
  bindB (Nat.sub (Nat.add B 1) N) fun t =>
  bindB (Nat.shiftLeft 1 (Nat.add t 1)) fun t1Pow =>
  bindB (Nat.add (Nat.mul 2 N) 128) fun P =>
  bindB (Nat.add B 64) fun ctzFuel =>
  bindB (Nat.sub (Nat.shiftLeft 1 P) 1) fun maskP =>
  bindB (Nat.shiftLeft 1 N) fun twoN =>
  bindB (Nat.sub twoN 1) fun maskN =>
  bindB (invPow3Oracle k_hi P) fun ck =>
  bindB (powModAux maskP 24 3 k_hi 1) fun pow3k =>
    Nat.beq (Nat.land (Nat.mul pow3k ck) maskP) 1 &&
    checkTablesR3Fast28RangeLoop ctzFuel N B t t1Pow twoN maskP maskN (Nat.sub k_hi k_lo) k_hi ck

structure RowA where
  a : Nat
  va : Nat
  ua : Nat
  vaN : Nat
  uaN : Nat

def mkRowA (a va ua vaN uaN : Nat) : RowA :=
  match Nat.add 1 a, Nat.add 1 va, Nat.add 1 ua, Nat.add 1 vaN, Nat.add 1 uaN with
  | av + 1, vav + 1, uav + 1, vaNv + 1, uaNv + 1 => ⟨av, vav, uav, vaNv, uaNv⟩
  | _, _, _, _, _ => ⟨0, 0, 0, 0, 0⟩

structure RowS where
  s : Nat
  us : Nat
  usN : Nat

def mkRowS (s us usN : Nat) : RowS :=
  match Nat.add 1 s, Nat.add 1 us, Nat.add 1 usN with
  | sv + 1, usv + 1, usNv + 1 => ⟨sv, usv, usNv⟩
  | _, _, _ => ⟨0, 0, 0⟩

structure EntryL where
  key : Nat
  a : Nat
  l : Nat
  vaN : Nat
  uaN : Nat

def mkEntryL (k a l vaN uaN : Nat) : EntryL :=
  match Nat.add 1 k, Nat.add 1 a, Nat.add 1 l, Nat.add 1 vaN, Nat.add 1 uaN with
  | kv + 1, av + 1, lv + 1, vaNv + 1, uaNv + 1 => ⟨kv, av, lv, vaNv, uaNv⟩
  | _, _, _, _, _ => ⟨0, 0, 0, 0, 0⟩

structure EntryR where
  key : Nat
  s : Nat
  diffS : Nat

def mkEntryR (k s diffS : Nat) : EntryR :=
  match Nat.add 1 k, Nat.add 1 s, Nat.add 1 diffS with
  | kv + 1, sv + 1, dv + 1 => ⟨kv, sv, dv⟩
  | _, _, _ => ⟨0, 0, 0⟩

structure B16 (α : Type) where
  b0 : List α
  b1 : List α
  b2 : List α
  b3 : List α
  b4 : List α
  b5 : List α
  b6 : List α
  b7 : List α
  b8 : List α
  b9 : List α
  b10 : List α
  b11 : List α
  b12 : List α
  b13 : List α
  b14 : List α
  b15 : List α

def emptyB16 (α : Type) : B16 α :=
  ⟨[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

def revOnto {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => revOnto xs (x :: acc)
  termination_by structural xs => xs

def pushB16 {α : Type} (d : Nat) (x : α) : B16 α → B16 α
  | ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ =>
    if Nat.blt d 8 then
      if Nat.blt d 4 then
        if Nat.blt d 2 then
          if Nat.beq d 0 then ⟨x :: b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
          else ⟨b0, x :: b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
        else
          if Nat.beq d 2 then ⟨b0, b1, x :: b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
          else ⟨b0, b1, b2, x :: b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
      else
        if Nat.blt d 6 then
          if Nat.beq d 4 then ⟨b0, b1, b2, b3, x :: b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
          else ⟨b0, b1, b2, b3, b4, x :: b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
        else
          if Nat.beq d 6 then ⟨b0, b1, b2, b3, b4, b5, x :: b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
          else ⟨b0, b1, b2, b3, b4, b5, b6, x :: b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
    else
      if Nat.blt d 12 then
        if Nat.blt d 10 then
          if Nat.beq d 8 then ⟨b0, b1, b2, b3, b4, b5, b6, b7, x :: b8, b9, b10, b11, b12, b13, b14, b15⟩
          else ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, x :: b9, b10, b11, b12, b13, b14, b15⟩
        else
          if Nat.beq d 10 then ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, x :: b10, b11, b12, b13, b14, b15⟩
          else ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, x :: b11, b12, b13, b14, b15⟩
      else
        if Nat.blt d 14 then
          if Nat.beq d 12 then ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, x :: b12, b13, b14, b15⟩
          else ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, x :: b13, b14, b15⟩
        else
          if Nat.beq d 14 then ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, x :: b14, b15⟩
          else ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, x :: b15⟩

def scatterB16 {α : Type} (getKey : α → Nat) (sh : Nat) : List α → B16 α → B16 α
  | [], b => b
  | x :: xs, b =>
    match pushB16 (Nat.land (Nat.shiftRight (getKey x) sh) 15) x b with
    | ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ =>
      scatterB16 getKey sh xs ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  termination_by structural xs => xs

def gatherB16 {α : Type} : B16 α → List α
  | ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ =>
    revOnto b0 (revOnto b1 (revOnto b2 (revOnto b3
    (revOnto b4 (revOnto b5 (revOnto b6 (revOnto b7
    (revOnto b8 (revOnto b9 (revOnto b10 (revOnto b11
    (revOnto b12 (revOnto b13 (revOnto b14 (revOnto b15 [])))))))))))))))

def isSortedL : List EntryL → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.ble a.key b.key && isSortedL (b :: rest)

def isSortedR : List EntryR → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.ble a.key b.key && isSortedR (b :: rest)

def dropSmallR (kL : Nat) : List EntryR → List EntryR
  | [] => []
  | eR :: ys' => if Nat.blt (Nat.add eR.key 2) kL then dropSmallR kL ys' else eR :: ys'

def scanRowR (ctzFuel B maskN twoN : Nat) (eL : EntryL) : List EntryR → Bool
  | [] => true
  | eR :: rest =>
    if Nat.blt (Nat.add eL.key 1) eR.key then true
    else
      (if Nat.blt eL.a eR.s then
         bindB (Nat.land (Nat.add eL.vaN
           (Nat.shiftLeft (Nat.sub (Nat.add eR.diffS twoN) eL.uaN) eL.l)) maskN) fun cand =>
           fastReplay ctzFuel 3 B cand
       else true) &&
      scanRowR ctzFuel B maskN twoN eL rest

def setBitGMP (m bit : Nat) : Nat :=
  let p := Nat.shiftLeft 1 bit
  Nat.xor m (Nat.xor p (Nat.land m p))

def hasBitGMP (m bit : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight m bit) 1) 1

def iter1 {α : Type} (step : α → α) : Nat → α → α
  | 0, s => s
  | n + 1, s => iter1 step n (step s)

def step16 {α : Type} (f : α → α) (s : α) : α :=
  let s := f (f (f (f s)))
  let s := f (f (f (f s)))
  let s := f (f (f (f s)))
  f (f (f (f s)))

def m48 : Nat := 281474976710655

def buildTablesOnlyR3 (N sMaxPow twoPowT2 maskP maskN : Nat) :
    Nat → Nat → Nat → List RowA → List RowS → (List RowA × List RowS)
  | 0, _, _, rowsA, rowsS => (rowsA, rowsS)
  | cnt + 1, k, c, rowsA, rowsS =>
    bindStrict ([], []) (Nat.land (Nat.shiftLeft c k) maskP) fun uk =>
    bindStrict ([], []) (Nat.land (Nat.mul 3 c) maskP) fun c_next =>
    bindStrict ([], []) (Nat.sub k 1) fun k_next =>
    bindStrict ([], []) (Nat.land uk maskN) fun uaN =>
      let rowsS' :=
        if Nat.ble 2 k && (Nat.blt sMaxPow k || Nat.ble twoPowT2 (Nat.pow 3 k)) then
          mkRowS k uk uaN :: rowsS
        else rowsS
      if Nat.blt k N && Nat.ble 1 uk then
        bindStrict ([], []) (Nat.sub uk 1) fun vk =>
        bindStrict ([], []) (Nat.land vk maskN) fun vaN =>
          buildTablesOnlyR3 N sMaxPow twoPowT2 maskP maskN cnt k_next c_next
            (mkRowA k vk uk vaN uaN :: rowsA) rowsS'
      else
        buildTablesOnlyR3 N sMaxPow twoPowT2 maskP maskN cnt k_next c_next rowsA rowsS'

def addMaskLKey (W p_lo p_hi bsh kL maskL : Nat) : Nat :=
  let m1 :=
    if Nat.ble p_lo kL && Nat.blt kL p_hi then
      setBitGMP maskL (Nat.shiftRight (Nat.sub kL p_lo) bsh)
    else maskL
  if Nat.ble kL 1 then
    let kL2 := Nat.add kL W
    if Nat.ble p_lo kL2 && Nat.blt kL2 p_hi then
      setBitGMP m1 (Nat.shiftRight (Nat.sub kL2 p_lo) bsh)
    else m1
  else m1

def stepMaskL (W maskW p_lo p_hi bsh ua_s : Nat) (st : Nat × Nat) : Nat × Nat :=
  match st with
  | (va_cur, maskL) =>
    let kL := Nat.land (Nat.sub (Nat.add (Nat.land va_cur maskW) W) ua_s) maskW
    (Nat.shiftRight va_cur 1, addMaskLKey W p_lo p_hi bsh kL maskL)

def iterMaskL16 (W maskW p_lo p_hi bsh ua_s : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, rem, va_cur, maskL =>
    bindN (Nat.land va_cur m48) fun w48 =>
    match iter1 (stepMaskL W maskW p_lo p_hi bsh ua_s) rem (w48, maskL) with
    | (_, m2) => m2
  | chunks + 1, rem, va_cur, maskL =>
    bindN (Nat.land va_cur m48) fun w48 =>
    bindN (Nat.shiftRight va_cur 16) fun va_next =>
    match step16 (stepMaskL W maskW p_lo p_hi bsh ua_s) (w48, maskL) with
    | (_, m2) =>
      bindN m2 fun m2f =>
      iterMaskL16 W maskW p_lo p_hi bsh ua_s chunks rem va_next m2f

def genMaskLOuter16 (N start W maskW L_lo L_cap : Nat) (L_many : Bool) (p_lo p_hi bsh : Nat) :
    List RowA → Nat → Nat
  | [], maskL => maskL
  | row :: rest, maskL =>
    let max_l := Nat.sub (Nat.sub N 1) row.a
    let l_hi := if L_many then max_l else if Nat.ble L_cap max_l then L_cap else max_l
    if Nat.blt l_hi L_lo then
      genMaskLOuter16 N start W maskW L_lo L_cap L_many p_lo p_hi bsh rest maskL
    else
      bindN (Nat.land (Nat.shiftRight row.ua start) maskW) fun ua_s =>
      bindN (Nat.shiftRight row.va (Nat.add start L_lo)) fun va_init =>
      bindN (Nat.sub (Nat.add l_hi 1) L_lo) fun cnt =>
      bindN (iterMaskL16 W maskW p_lo p_hi bsh ua_s
              (Nat.shiftRight cnt 4) (Nat.land cnt 15) va_init maskL) fun m' =>
        genMaskLOuter16 N start W maskW L_lo L_cap L_many p_lo p_hi bsh rest m'

def testRHitAndSet (p_lo p_hi bsh maskL tR maskR : Nat) : Bool × Nat :=
  if Nat.ble p_lo (Nat.add tR 2) && Nat.ble tR p_hi then
    let b1 := Nat.shiftRight (Nat.sub (Nat.sub tR 1) p_lo) bsh
    let b2 := Nat.shiftRight (Nat.sub (Nat.add tR 2) p_lo) bsh
    let hit1 := hasBitGMP maskL b1
    let hit2 := hasBitGMP maskL b2
    if hit1 || hit2 then
      let m1 := if hit1 then setBitGMP maskR b1 else maskR
      let m2 := if hit2 then setBitGMP m1 b2 else m1
      (true, m2)
    else (false, maskR)
  else (false, maskR)

structure StateR where
  d : Nat
  us_cur : Nat
  maskR : Nat
  acc : List EntryR

def stepFiltR (twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN : Nat) (st : StateR) : StateR :=
  match st with
  | ⟨d, us_cur, maskR, acc⟩ =>
    let kR := Nat.land (Nat.sub (Nat.add (Nat.land us_cur maskW) W) us_s) maskW
    let d_next := Nat.sub d 1
    let us_next := Nat.shiftRight us_cur 1
    match testRHitAndSet p_lo p_hi bsh maskL kR maskR with
    | (h1, m1) =>
      match (if Nat.beq kR 0 then testRHitAndSet p_lo p_hi bsh maskL W m1 else (false, m1)) with
      | (h2, m2) =>
        if h1 || h2 then
          let diffS := Nat.land (Nat.sub (Nat.add usN twoN) (Nat.land (Nat.shiftLeft usN d) maskN)) maskN
          let acc1 := if h1 then mkEntryR kR s diffS :: acc else acc
          let acc2 := if h2 then mkEntryR W s diffS :: acc1 else acc1
          StateR.mk d_next us_next m2 acc2
        else
          StateR.mk d_next us_next maskR acc

def iterFiltR16 (twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN : Nat) :
    Nat → Nat → Nat → Nat → Nat → List EntryR → (Nat × List EntryR)
  | 0, rem, d, us_cur, maskR, acc =>
    bindStrict (0, []) (Nat.land us_cur m48) fun w48 =>
    match iter1 (stepFiltR twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN) rem
            (StateR.mk d w48 maskR acc) with
    | ⟨_, _, m2, acc2⟩ => (m2, acc2)
  | chunks + 1, rem, d, us_cur, maskR, acc =>
    bindStrict (0, []) (Nat.land us_cur m48) fun w48 =>
    bindStrict (0, []) (Nat.shiftRight us_cur 16) fun us_next =>
    bindStrict (0, []) (Nat.sub d 16) fun d_next =>
    match step16 (stepFiltR twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN)
            (StateR.mk d w48 maskR acc) with
    | ⟨_, _, m2, acc2⟩ =>
      bindStrict (0, []) m2 fun m2f =>
      iterFiltR16 twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN chunks rem d_next us_next m2f acc2

def genFiltROuter16 (N t twoN maskN start W maskW D_lo D_cap : Nat) (D_many : Bool)
    (p_lo p_hi bsh maskL : Nat) : List RowS → Nat → List EntryR → (Nat × List EntryR)
  | [], maskR, acc => (maskR, acc)
  | row :: rest, maskR, acc =>
    let d_hi :=
      if D_many then
        let bound := Nat.sub (Nat.add (Nat.add N D_lo) t) row.s
        if Nat.ble D_lo bound then bound else D_lo
      else D_cap
    if Nat.blt d_hi D_lo then
      genFiltROuter16 N t twoN maskN start W maskW D_lo D_cap D_many p_lo p_hi bsh maskL rest maskR acc
    else
      bindStrict (0, []) (Nat.land (Nat.shiftRight row.us start) maskW) fun us_s =>
      bindStrict (0, []) (Nat.shiftRight (Nat.shiftLeft row.us d_hi) start) fun us_top =>
      bindStrict (0, []) (Nat.sub (Nat.add d_hi 1) D_lo) fun cnt =>
      match iterFiltR16 twoN maskN W maskW p_lo p_hi bsh maskL row.s us_s row.usN
              (Nat.shiftRight cnt 4) (Nat.land cnt 15) d_hi us_top maskR acc with
      | (maskR', acc') =>
        bindStrict (0, []) maskR' fun mR =>
          genFiltROuter16 N t twoN maskN start W maskW D_lo D_cap D_many p_lo p_hi bsh maskL rest mR acc'

structure StateL where
  l : Nat
  va_cur : Nat
  acc : List EntryL

def pushFiltL (W p_lo p_hi bsh maskR kL a l vaN uaN : Nat) (acc : List EntryL) : List EntryL :=
  let acc1 :=
    if Nat.ble p_lo kL && Nat.blt kL p_hi &&
        hasBitGMP maskR (Nat.shiftRight (Nat.sub kL p_lo) bsh) then
      mkEntryL kL a l vaN uaN :: acc
    else acc
  if Nat.ble kL 1 then
    let kL2 := Nat.add kL W
    if Nat.ble p_lo kL2 && Nat.blt kL2 p_hi &&
        hasBitGMP maskR (Nat.shiftRight (Nat.sub kL2 p_lo) bsh) then
      mkEntryL kL2 a l vaN uaN :: acc1
    else acc1
  else acc1

def stepFiltL (W maskW p_lo p_hi bsh maskR a ua_s vaN uaN : Nat) (st : StateL) : StateL :=
  match st with
  | ⟨l, va_cur, acc⟩ =>
    let kL := Nat.land (Nat.sub (Nat.add (Nat.land va_cur maskW) W) ua_s) maskW
    StateL.mk (Nat.add l 1) (Nat.shiftRight va_cur 1)
      (pushFiltL W p_lo p_hi bsh maskR kL a l vaN uaN acc)

def iterFiltL16 (W maskW p_lo p_hi bsh maskR a ua_s vaN uaN : Nat) :
    Nat → Nat → Nat → Nat → List EntryL → List EntryL
  | 0, rem, l, va_cur, acc =>
    bindStrict [] (Nat.land va_cur m48) fun w48 =>
    match iter1 (stepFiltL W maskW p_lo p_hi bsh maskR a ua_s vaN uaN) rem
            (StateL.mk l w48 acc) with
    | ⟨_, _, acc2⟩ => acc2
  | chunks + 1, rem, l, va_cur, acc =>
    bindStrict [] (Nat.land va_cur m48) fun w48 =>
    bindStrict [] (Nat.shiftRight va_cur 16) fun va_next =>
    bindStrict [] (Nat.add l 16) fun l_next =>
    match step16 (stepFiltL W maskW p_lo p_hi bsh maskR a ua_s vaN uaN)
            (StateL.mk l w48 acc) with
    | ⟨_, _, acc2⟩ =>
      iterFiltL16 W maskW p_lo p_hi bsh maskR a ua_s vaN uaN chunks rem l_next va_next acc2

def genFiltLOuter16 (N start W maskW L_lo L_cap : Nat) (L_many : Bool) (p_lo p_hi bsh maskR : Nat) :
    List RowA → List EntryL → List EntryL
  | [], acc => acc
  | row :: rest, acc =>
    let max_l := Nat.sub (Nat.sub N 1) row.a
    let l_hi := if L_many then max_l else if Nat.ble L_cap max_l then L_cap else max_l
    if Nat.blt l_hi L_lo then
      genFiltLOuter16 N start W maskW L_lo L_cap L_many p_lo p_hi bsh maskR rest acc
    else
      bindStrict [] (Nat.land (Nat.shiftRight row.ua start) maskW) fun ua_s =>
      bindStrict [] (Nat.shiftRight row.va (Nat.add start L_lo)) fun va_init =>
      bindStrict [] (Nat.sub (Nat.add l_hi 1) L_lo) fun cnt =>
      genFiltLOuter16 N start W maskW L_lo L_cap L_many p_lo p_hi bsh maskR rest
        (iterFiltL16 W maskW p_lo p_hi bsh maskR row.a ua_s row.vaN row.uaN
          (Nat.shiftRight cnt 4) (Nat.land cnt 15) L_lo va_init acc)

def radixPassesFast {α : Type} (getKey : α → Nat) : Nat → Nat → List α → List α
  | 0, _, xs => xs
  | p + 1, sh, xs =>
    bindStrict [] (Nat.add sh 4) fun sh2 =>
      radixPassesFast getKey p sh2 (gatherB16 (scatterB16 getKey sh xs (emptyB16 α)))
  termination_by structural p => p

def forceListL : List EntryL → List EntryL → (List EntryL → Bool) → Bool
  | [], acc, k => k acc
  | e :: es, acc, k => forceListL es (e :: acc) k

def withForcedL (xs : List EntryL) (k : List EntryL → Bool) : Bool :=
  forceListL xs [] fun rev => forceListL rev [] k

def forceListR : List EntryR → List EntryR → (List EntryR → Bool) → Bool
  | [], acc, k => k acc
  | e :: es, acc, k => forceListR es (e :: acc) k

def withForcedR (ys : List EntryR) (k : List EntryR → Bool) : Bool :=
  forceListR ys [] fun rev => forceListR rev [] k

def twoPtrScanStrict (ctzFuel B maskN twoN : Nat) : List EntryL → List EntryR → Bool
  | [], _ => true
  | eL :: xs, ys =>
    match dropSmallR eL.key ys with
    | [] => true
    | y :: ys' =>
      scanRowR ctzFuel B maskN twoN eL (y :: ys') &&
      twoPtrScanStrict ctzFuel B maskN twoN xs (y :: ys')

def checkR3BitSlice16 (N B L_lo L_cap : Nat) (L_many : Bool)
    (D_lo D_cap : Nat) (D_many : Bool) (p_lo_in p_hi_in bsh : Nat) : Bool :=
  Nat.ble 8 N && Nat.ble N B && Nat.ble 1 L_lo && Nat.ble L_lo N && Nat.ble 1 D_lo &&
  Nat.ble 2 bsh &&
  bindB p_lo_in fun p_lo =>
  bindB p_hi_in fun p_hi =>
  bindB (Nat.sub (Nat.add B 1) N) fun t =>
  bindB (Nat.add (Nat.mul 2 N) 128) fun P =>
  Nat.ble B P && Nat.ble (Nat.add t D_lo) 128 &&
  bindB (Nat.add B 64) fun ctzFuel =>
  bindB (Nat.sub N L_lo) fun start =>
  bindB (Nat.add (Nat.add L_lo D_lo) t) fun width =>
  Nat.ble width 33 &&
  bindB (Nat.shiftRight (Nat.add width 4) 2) fun numPasses =>
  Nat.ble 2 width &&
  bindB (Nat.sub (Nat.shiftLeft 1 P) 1) fun maskP =>
  bindB (Nat.shiftLeft 1 N) fun twoN =>
  bindB (Nat.sub twoN 1) fun maskN =>
  bindB (Nat.shiftLeft 1 width) fun W =>
  bindB (Nat.sub W 1) fun maskW =>
  bindB (Nat.shiftLeft 1 (Nat.add t 2)) fun twoPowT2 =>
  bindB (invPow3Oracle B P) fun cB =>
  bindB (powModAux maskP 24 3 B 1) fun pow3B =>
    Nat.beq (Nat.land (Nat.mul pow3B cB) maskP) 1 &&
    match buildTablesOnlyR3 N (Nat.add t 2) twoPowT2 maskP maskN B B cB [] [] with
    | (rowsA, rowsS) =>
      bindB (genMaskLOuter16 N start W maskW L_lo L_cap L_many p_lo p_hi bsh rowsA 0) fun maskL =>
      match genFiltROuter16 N t twoN maskN start W maskW D_lo D_cap D_many p_lo p_hi bsh maskL rowsS 0 [] with
      | (maskR, rawR) =>
        bindB maskR fun maskR_forced =>
        withForcedL (radixPassesFast EntryL.key numPasses 0
          (genFiltLOuter16 N start W maskW L_lo L_cap L_many p_lo p_hi bsh maskR_forced rowsA [])) fun sL =>
        withForcedR (radixPassesFast EntryR.key numPasses 0 rawR) fun sR =>
          isSortedL sL && isSortedR sR &&
          twoPtrScanStrict ctzFuel B maskN twoN sL sR

def checkR3Rect16 (N B L_lo L_cap : Nat) (L_many : Bool)
    (D_lo D_cap : Nat) (D_many : Bool) (a_lo a_hi s_lo s_hi bsh : Nat) : Bool :=
  Nat.ble 8 N && Nat.ble N B && Nat.ble 1 L_lo && Nat.ble L_lo N && Nat.ble 1 D_lo &&
  Nat.ble 2 bsh && Nat.ble a_lo a_hi && Nat.ble s_lo s_hi &&
  bindB (Nat.sub (Nat.add B 1) N) fun t =>
  bindB (Nat.add (Nat.mul 2 N) 128) fun P =>
  Nat.ble B P && Nat.ble (Nat.add t D_lo) 128 &&
  bindB (Nat.add B 64) fun ctzFuel =>
  bindB (Nat.sub N L_lo) fun start =>
  bindB (Nat.add (Nat.add L_lo D_lo) t) fun width =>
  Nat.ble width 33 &&
  bindB (Nat.shiftRight (Nat.add width 4) 2) fun numPasses =>
  Nat.ble 2 width &&
  bindB (Nat.sub (Nat.shiftLeft 1 P) 1) fun maskP =>
  bindB (Nat.shiftLeft 1 N) fun twoN =>
  bindB (Nat.sub twoN 1) fun maskN =>
  bindB (Nat.shiftLeft 1 width) fun W =>
  bindB (Nat.sub W 1) fun maskW =>
  bindB (Nat.add W 2) fun topW =>
  bindB (Nat.shiftLeft 1 (Nat.add t 2)) fun twoPowT2 =>
  bindB (invPow3Oracle a_hi P) fun ca =>
  bindB (powModAux maskP 24 3 a_hi 1) fun pow3A =>
  bindB (invPow3Oracle s_hi P) fun cs =>
  bindB (powModAux maskP 24 3 s_hi 1) fun pow3S =>
    Nat.beq (Nat.land (Nat.mul pow3A ca) maskP) 1 &&
    Nat.beq (Nat.land (Nat.mul pow3S cs) maskP) 1 &&
    match buildTablesOnlyR3 N (Nat.add t 2) twoPowT2 maskP maskN (Nat.sub a_hi a_lo) a_hi ca [] [] with
    | (rowsA, _) =>
    match buildTablesOnlyR3 N (Nat.add t 2) twoPowT2 maskP maskN (Nat.sub s_hi s_lo) s_hi cs [] [] with
    | (_, rowsS) =>
      bindB (genMaskLOuter16 N start W maskW L_lo L_cap L_many 0 topW bsh rowsA 0) fun maskL =>
      match genFiltROuter16 N t twoN maskN start W maskW D_lo D_cap D_many 0 topW bsh maskL rowsS 0 [] with
      | (maskR, rawR) =>
        bindB maskR fun maskR_forced =>
        withForcedL (radixPassesFast EntryL.key numPasses 0
          (genFiltLOuter16 N start W maskW L_lo L_cap L_many 0 topW bsh maskR_forced rowsA [])) fun sL =>
        withForcedR (radixPassesFast EntryR.key numPasses 0 rawR) fun sR =>
          isSortedL sL && isSortedR sR &&
          twoPtrScanStrict ctzFuel B maskN twoN sL sR

inductive CertRange2 (N B : Nat) : Nat → Nat → Prop where
  | leaf {lo hi : Nat} (h : checkR2Fast28Range N B lo hi = true) : CertRange2 N B lo hi
  | join {lo mid hi : Nat} (h1 : CertRange2 N B lo mid) (h2 : CertRange2 N B mid hi) :
      CertRange2 N B lo hi

inductive CertTables3 (N B : Nat) : Nat → Nat → Prop where
  | leaf {lo hi : Nat} (h : checkTablesR3Fast28Range N B lo hi = true) : CertTables3 N B lo hi
  | join {lo mid hi : Nat} (h1 : CertTables3 N B lo mid) (h2 : CertTables3 N B mid hi) :
      CertTables3 N B lo hi

inductive CertSlice3 (N B L_lo L_cap : Nat) (L_many : Bool)
    (D_lo D_cap : Nat) (D_many : Bool) : Nat → Nat → Prop where
  | leaf {lo hi bsh : Nat}
      (h : checkR3BitSlice16 N B L_lo L_cap L_many D_lo D_cap D_many lo hi bsh = true) :
      CertSlice3 N B L_lo L_cap L_many D_lo D_cap D_many lo hi
  | join {lo mid hi : Nat}
      (h1 : CertSlice3 N B L_lo L_cap L_many D_lo D_cap D_many lo mid)
      (h2 : CertSlice3 N B L_lo L_cap L_many D_lo D_cap D_many mid hi) :
      CertSlice3 N B L_lo L_cap L_many D_lo D_cap D_many lo hi

inductive CertRect3 (N B L_lo L_cap : Nat) (L_many : Bool)
    (D_lo D_cap : Nat) (D_many : Bool) : Nat → Nat → Nat → Nat → Prop where
  | vacuous {alo ahi slo shi : Nat} (h : Nat.ble shi (Nat.add alo 1) = true) :
      CertRect3 N B L_lo L_cap L_many D_lo D_cap D_many alo ahi slo shi
  | leaf {alo ahi slo shi bsh : Nat}
      (h : checkR3Rect16 N B L_lo L_cap L_many D_lo D_cap D_many alo ahi slo shi bsh = true) :
      CertRect3 N B L_lo L_cap L_many D_lo D_cap D_many alo ahi slo shi
  | joinS {alo ahi slo smid shi : Nat}
      (h1 : CertRect3 N B L_lo L_cap L_many D_lo D_cap D_many alo ahi slo smid)
      (h2 : CertRect3 N B L_lo L_cap L_many D_lo D_cap D_many alo ahi smid shi) :
      CertRect3 N B L_lo L_cap L_many D_lo D_cap D_many alo ahi slo shi
  | joinA {alo amid ahi slo shi : Nat}
      (h1 : CertRect3 N B L_lo L_cap L_many D_lo D_cap D_many alo amid slo shi)
      (h2 : CertRect3 N B L_lo L_cap L_many D_lo D_cap D_many amid ahi slo shi) :
      CertRect3 N B L_lo L_cap L_many D_lo D_cap D_many alo ahi slo shi

def rep32 : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.add (Nat.shiftLeft (rep32 k) 32) 1

def mask31 (k : Nat) : Nat := Nat.mul 2147483647 (rep32 k)
def carry31 (k : Nat) : Nat := Nat.mul 2147483648 (rep32 k)

def checkHitBit_R2 (ctzFuel B a A c h j bit : Nat) : Bool :=
  let m := Nat.shiftRight bit 5
  let m32 := Nat.shiftLeft m 5
  if Nat.ble j m32 then
    let q := Nat.sub m32 j
    if Nat.ble (Nat.add q 64) A then
      let m64 := 18446744073709551615
      let g := Nat.land (Nat.shiftRight c q) m64
      if Nat.ble (Nat.land (Nat.sub (Nat.add h (Nat.shiftLeft 1 64)) g) m64) 1 then
        testCandR2 ctzFuel B a A c (Nat.sub A q)
      else true
    else true
  else true

def checkSwarJ_R2 (ctzFuel B a A c h hm1 k cm rep m31 car : Nat) : Nat → Bool
  | 0 => true
  | jj + 1 =>
    bindB (Nat.land (Nat.shiftRight h jj) 2147483647) fun p0 =>
    bindB (Nat.xor car (Nat.land (Nat.add (Nat.xor cm (Nat.mul p0 rep)) m31) car)) fun z0 =>
    scanSwarHits ctzFuel (Nat.add k 1) z0 (checkHitBit_R2 ctzFuel B a A c h jj) &&
    bindB (Nat.land (Nat.shiftRight hm1 jj) 2147483647) fun p1 =>
    (if Nat.beq p1 p0 then true
     else
       bindB (Nat.xor car (Nat.land (Nat.add (Nat.xor cm (Nat.mul p1 rep)) m31) car)) fun z1 =>
       scanSwarHits ctzFuel (Nat.add k 1) z1 (checkHitBit_R2 ctzFuel B a A c h jj)) &&
    checkSwarJ_R2 ctzFuel B a A c h hm1 k cm rep m31 car jj

def checkR2Loop (ctzFuel N B t t1Pow mask128 maskP : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _ => true
  | cnt' + 1, a, c, k, rep, m31, car =>
    bindB (Nat.sub N a) fun A =>
    bindB (if Nat.ble (Nat.add (Nat.mul 32 k) 33) A then Nat.add k 1 else k) fun k' =>
    bindB (if Nat.ble (Nat.add (Nat.mul 32 k) 33) A then Nat.add (Nat.shiftLeft rep 32) 1 else rep) fun rep' =>
    bindB (if Nat.ble (Nat.add (Nat.mul 32 k) 33) A then Nat.add (Nat.shiftLeft m31 32) 2147483647 else m31) fun m31' =>
    bindB (if Nat.ble (Nat.add (Nat.mul 32 k) 33) A then Nat.add (Nat.shiftLeft car 32) 2147483648 else car) fun car' =>
    (if Nat.ble a (Nat.add t 1) && Nat.blt a N && Nat.blt (Nat.pow 3 a) t1Pow then
       true
     else
       let m64 := 18446744073709551615
       bindB (Nat.land (Nat.shiftRight c A) m64) fun h =>
       (if Nat.beq A 0 || Nat.ble h 1 then testCandR2 ctzFuel B a A c 0 else true) &&
       (if Nat.beq A 0 then true
        else
          bindB (if Nat.ble 63 A then 63 else A) fun lim1 =>
          bindB (Nat.land (Nat.shiftRight c (Nat.sub A lim1)) mask128) fun c_win =>
          bindB (Nat.land c m64) fun c_lo =>
          checkSmallL_R2 ctzFuel B t a A c lim1 c_win h lim1 &&
          checkMidL_R2 ctzFuel B t a A c c_lo h 63) &&
       (if Nat.ble 64 A then
          Nat.ble A (Nat.add (Nat.mul 32 k') 32) &&
          bindB (Nat.land c m31') fun cm =>
          bindB (Nat.land (Nat.add h m64) m64) fun hm1 =>
          checkSwarJ_R2 ctzFuel B a A c h hm1 k' cm rep' m31' car' 32
        else true)) &&
    bindB (Nat.land (Nat.mul 3 c) maskP) fun c_next =>
    bindB (Nat.sub a 1) fun a_next =>
    checkR2Loop ctzFuel N B t t1Pow mask128 maskP cnt' a_next c_next k' rep' m31' car'

def checkR2Range (N B a_lo a_hi : Nat) : Bool :=
  Nat.ble 1 N && Nat.ble N B && Nat.ble a_lo a_hi && Nat.ble a_hi N &&
  bindB (Nat.sub (Nat.add B 1) N) fun t =>
  bindB (Nat.shiftLeft 1 (Nat.add t 1)) fun t1Pow =>
  bindB (Nat.sub (Nat.shiftLeft 1 128) 1) fun mask128 =>
  bindB (Nat.add N 64) fun P =>
  bindB (Nat.add (Nat.shiftRight (Nat.add B N) 8) 32) fun ctzFuel =>
  bindB (Nat.sub a_hi a_lo) fun cnt =>
  bindB (Nat.sub (Nat.shiftLeft 1 P) 1) fun maskP =>
  bindB (invPow3Oracle a_hi P) fun c_init =>
  bindB (Nat.add (Nat.shiftRight (Nat.sub N a_hi) 5) 2) fun k_init =>
  bindB (rep32 k_init) fun rep_init =>
  bindB (mask31 k_init) fun m31_init =>
  bindB (carry31 k_init) fun car_init =>
    Nat.beq (Nat.land (Nat.mul (Nat.pow 3 a_hi) c_init) maskP) 1 &&
    checkR2Loop ctzFuel N B t t1Pow mask128 maskP cnt a_hi c_init k_init rep_init m31_init car_init

def checkR2 (N B : Nat) : Bool :=
  checkR2Range N B 0 N

def radixPasses {α : Type} (getKey : α → Nat) : Nat → Nat → List α → List α
  | 0, _, xs => xs
  | p + 1, sh, xs =>
    bindStrict xs (Nat.add sh 4) fun sh' =>
      radixPasses getKey p sh' (gatherB16 (scatterB16 getKey sh xs (emptyB16 α)))
  termination_by structural p => p

def twoPtrScan (ctzFuel B maskN twoN : Nat) : List EntryL → List EntryR → Bool
  | [], _ => true
  | eL :: xs, ys =>
    let ys1 := dropSmallR eL.key ys
    scanRowR ctzFuel B maskN twoN eL ys1 && twoPtrScan ctzFuel B maskN twoN xs ys1

def pushLIfInSlice (W p_lo p_hi kL a l vaN uaN : Nat) (acc : List EntryL) : List EntryL :=
  let acc1 :=
    if Nat.ble p_lo kL && Nat.blt kL p_hi then mkEntryL kL a l vaN uaN :: acc else acc
  if Nat.ble kL 1 then
    bindStrict acc1 (Nat.add kL W) fun kL2 =>
      if Nat.ble p_lo kL2 && Nat.blt kL2 p_hi then mkEntryL kL2 a l vaN uaN :: acc1 else acc1
  else acc1

def genLInner (W maskW p_lo p_hi a ua_s vaN uaN : Nat) :
    Nat → Nat → Nat → List EntryL → List EntryL
  | 0, _, _, acc => acc
  | cnt + 1, l, va_cur, acc =>
    bindStrict acc (Nat.land (Nat.sub (Nat.add (Nat.land va_cur maskW) W) ua_s) maskW) fun kL =>
    bindStrict acc (Nat.shiftRight va_cur 1) fun va_next =>
    bindStrict acc (Nat.add l 1) fun l_next =>
      genLInner W maskW p_lo p_hi a ua_s vaN uaN cnt l_next va_next
        (pushLIfInSlice W p_lo p_hi kL a l vaN uaN acc)

def genLOuter (N start W maskW L_lo L_cap : Nat) (L_many : Bool) (p_lo p_hi : Nat) :
    List RowA → List EntryL → List EntryL
  | [], acc => acc
  | row :: rest, acc =>
    let max_l := Nat.sub (Nat.sub N 1) row.a
    let l_hi := if L_many then max_l else if Nat.ble L_cap max_l then L_cap else max_l
    if Nat.blt l_hi L_lo then
      genLOuter N start W maskW L_lo L_cap L_many p_lo p_hi rest acc
    else
      bindStrict acc (Nat.land (Nat.shiftRight row.ua start) maskW) fun ua_s =>
      bindStrict acc (Nat.shiftRight row.va (Nat.add start L_lo)) fun va_init =>
      bindStrict acc (Nat.sub (Nat.add l_hi 1) L_lo) fun cnt =>
        genLOuter N start W maskW L_lo L_cap L_many p_lo p_hi rest
          (genLInner W maskW p_lo p_hi row.a ua_s row.vaN row.uaN cnt L_lo va_init acc)

def pushRIfInSlice (twoN maskN W p_lo p_hi kR s d usN : Nat) (acc : List EntryR) : List EntryR :=
  let in1 := Nat.ble p_lo (Nat.add kR 2) && Nat.ble kR p_hi
  let in2 := Nat.beq kR 0 && (Nat.ble p_lo (Nat.add W 2) && Nat.ble W p_hi)
  if in1 || in2 then
    bindStrict acc
      (Nat.land (Nat.sub (Nat.add usN twoN) (Nat.land (Nat.shiftLeft usN d) maskN)) maskN)
      fun diffS =>
        let acc1 := if in1 then mkEntryR kR s diffS :: acc else acc
        if in2 then mkEntryR W s diffS :: acc1 else acc1
  else acc

def genRInner (twoN maskN start W maskW maskSW p_lo p_hi s us_s usN : Nat) :
    Nat → Nat → Nat → List EntryR → List EntryR
  | 0, _, _, acc => acc
  | cnt + 1, d, us_cur, acc =>
    bindStrict acc (Nat.land (Nat.sub (Nat.add (Nat.shiftRight us_cur start) W) us_s) maskW) fun kR =>
    bindStrict acc (Nat.land (Nat.shiftLeft us_cur 1) maskSW) fun us_next =>
    bindStrict acc (Nat.add d 1) fun d_next =>
      genRInner twoN maskN start W maskW maskSW p_lo p_hi s us_s usN cnt d_next us_next
        (pushRIfInSlice twoN maskN W p_lo p_hi kR s d usN acc)

def genROuter (N t twoN maskN start W maskW maskSW D_lo D_cap : Nat) (D_many : Bool)
    (p_lo p_hi : Nat) : List RowS → List EntryR → List EntryR
  | [], acc => acc
  | row :: rest, acc =>
    let d_hi :=
      if D_many then
        let bound := Nat.sub (Nat.add (Nat.add N D_lo) t) row.s
        if Nat.ble D_lo bound then bound else D_lo
      else D_cap
    if Nat.blt d_hi D_lo then
      genROuter N t twoN maskN start W maskW maskSW D_lo D_cap D_many p_lo p_hi rest acc
    else
      bindStrict acc (Nat.land (Nat.shiftRight row.us start) maskW) fun us_s =>
      bindStrict acc (Nat.land (Nat.shiftLeft row.us D_lo) maskSW) fun us_init =>
      bindStrict acc (Nat.sub (Nat.add d_hi 1) D_lo) fun cnt =>
        genROuter N t twoN maskN start W maskW maskSW D_lo D_cap D_many p_lo p_hi rest
          (genRInner twoN maskN start W maskW maskSW p_lo p_hi row.s us_s row.usN cnt D_lo us_init acc)

def checkLargeS_R3 (ctzFuel N B t twoN maskN va vaN : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | cnt + 1, l, uk_sh, uaN_sh =>
    let wz := if Nat.ble 64 (Nat.add t l) then 64 else Nat.add t l
    bindB (Nat.shiftLeft 1 wz) fun two_wz =>
    bindB (Nat.sub two_wz 1) fun mwz =>
    bindB (Nat.land (Nat.shiftRight va N) mwz) fun va_wz =>
    bindB (Nat.land (Nat.shiftRight uk_sh N) mwz) fun ua_wz =>
    (if Nat.ble (Nat.land (Nat.sub (Nat.add va_wz two_wz) ua_wz) mwz) 1 then
       fastReplay ctzFuel 3 B (Nat.land (Nat.sub (Nat.add vaN twoN) uaN_sh) maskN)
     else true) &&
    bindB (Nat.shiftLeft uk_sh 1) fun uk_sh' =>
    bindB (Nat.land (Nat.shiftLeft uaN_sh 1) maskN) fun uaN_sh' =>
    checkLargeS_R3 ctzFuel N B t twoN maskN va vaN cnt (Nat.add l 1) uk_sh' uaN_sh'

def buildTablesR3Loop (ctzFuel N B t twoN sMaxPow twoPowT2 maskP maskN : Nat) :
    Nat → Nat → Nat → List RowA → List RowS → Option (List RowA × List RowS)
  | 0, _, _, rowsA, rowsS => some (rowsA, rowsS)
  | cnt + 1, k, c, rowsA, rowsS =>
    bindStrict none (Nat.land (Nat.shiftLeft c k) maskP) fun uk =>
    bindStrict none (Nat.land (Nat.mul 3 c) maskP) fun c_next =>
    bindStrict none (Nat.sub k 1) fun k_next =>
    bindStrict none (Nat.land uk maskN) fun uaN =>
      let rowsS' :=
        if Nat.ble 2 k && (Nat.blt sMaxPow k || Nat.ble twoPowT2 (Nat.pow 3 k)) then
          mkRowS k uk uaN :: rowsS
        else rowsS
      if Nat.ble k N then
        if Nat.ble 1 uk then
          bindStrict none (Nat.sub uk 1) fun vk =>
          bindStrict none (Nat.land vk maskN) fun vaN =>
            if fastReplay ctzFuel 3 B vaN then
              if Nat.blt k N then
                if checkLargeS_R3 ctzFuel N B t twoN maskN vk vaN
                    (Nat.sub (Nat.sub N 1) k) 1
                    (Nat.shiftLeft uk 1) (Nat.land (Nat.shiftLeft uaN 1) maskN) then
                  buildTablesR3Loop ctzFuel N B t twoN sMaxPow twoPowT2 maskP maskN
                    cnt k_next c_next (mkRowA k vk uk vaN uaN :: rowsA) rowsS'
                else none
              else
                buildTablesR3Loop ctzFuel N B t twoN sMaxPow twoPowT2 maskP maskN
                  cnt k_next c_next rowsA rowsS'
            else none
        else none
      else
        buildTablesR3Loop ctzFuel N B t twoN sMaxPow twoPowT2 maskP maskN
          cnt k_next c_next rowsA rowsS'

def checkR3BucketSlice (N B L_lo L_cap : Nat) (L_many : Bool)
    (D_lo D_cap : Nat) (D_many : Bool) (p_lo_in p_hi_in : Nat) : Bool :=
  Nat.ble 8 N && Nat.ble N B && Nat.ble 1 L_lo && Nat.ble L_lo N && Nat.ble 1 D_lo &&
  bindB p_lo_in fun p_lo =>
  bindB p_hi_in fun p_hi =>
  bindB (Nat.sub (Nat.add B 1) N) fun t =>
  bindB (Nat.add (Nat.mul 2 N) 128) fun P =>
  Nat.ble B P && Nat.ble (Nat.add t D_lo) 128 &&
  bindB (Nat.add B 64) fun ctzFuel =>
  bindB (Nat.sub N L_lo) fun start =>
  bindB (Nat.add (Nat.add L_lo D_lo) t) fun width =>
  bindB (Nat.shiftRight (Nat.add width 4) 2) fun numPasses =>
  Nat.ble 2 width &&
  bindB (Nat.sub (Nat.shiftLeft 1 P) 1) fun maskP =>
  bindB (Nat.shiftLeft 1 N) fun twoN =>
  bindB (Nat.sub twoN 1) fun maskN =>
  bindB (Nat.shiftLeft 1 width) fun W =>
  bindB (Nat.sub W 1) fun maskW =>
  bindB (Nat.sub (Nat.shiftLeft 1 (Nat.add start width)) 1) fun maskSW =>
  bindB (Nat.shiftLeft 1 (Nat.add t 2)) fun twoPowT2 =>
  bindB (invPow3Oracle B P) fun cB =>
    Nat.beq (Nat.land (Nat.mul (Nat.pow 3 B) cB) maskP) 1 &&
    match buildTablesR3Loop ctzFuel N B t twoN (Nat.add t 2) twoPowT2 maskP maskN B B cB [] [] with
    | none => false
    | some (rowsA, rowsS) =>
      let rawL := genLOuter N start W maskW L_lo L_cap L_many p_lo p_hi rowsA []
      let rawR := genROuter N t twoN maskN start W maskW maskSW D_lo D_cap D_many p_lo p_hi rowsS []
      let sortedL := radixPasses EntryL.key numPasses 0 rawL
      let sortedR := radixPasses EntryR.key numPasses 0 rawR
      isSortedL sortedL && isSortedR sortedR &&
      twoPtrScan ctzFuel B maskN twoN sortedL sortedR

def checkR3 (N B H : Nat) : Bool :=
  Nat.ble 2 H &&
  bindB (Nat.sub (Nat.add B 1) N) fun t =>
  bindB (Nat.sub H 1) fun Hm1 =>
    checkR3BucketSlice N B 1 Hm1 false 1 Hm1 false 0 (Nat.add (Nat.shiftLeft 1 (Nat.add 2 t)) 2) &&
    checkR3BucketSlice N B 1 Hm1 false H H true 0
      (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.add 1 H) t)) 2) &&
    checkR3BucketSlice N B H H true 1 Hm1 false 0
      (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.add H 1) t)) 2) &&
    checkR3BucketSlice N B H H true H H true 0
      (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.add H H) t)) 2)

inductive CertLegacyR2 (N B : Nat) : Nat → Nat → Prop where
  | leaf {lo hi : Nat} (h : checkR2Range N B lo hi = true) : CertLegacyR2 N B lo hi
  | join {lo mid hi : Nat} (h1 : CertLegacyR2 N B lo mid) (h2 : CertLegacyR2 N B mid hi) :
      CertLegacyR2 N B lo hi

inductive CertLegacySlice3 (N B L_lo L_cap : Nat) (L_many : Bool)
    (D_lo D_cap : Nat) (D_many : Bool) : Nat → Nat → Prop where
  | leaf {lo hi : Nat}
      (h : checkR3BucketSlice N B L_lo L_cap L_many D_lo D_cap D_many lo hi = true) :
      CertLegacySlice3 N B L_lo L_cap L_many D_lo D_cap D_many lo hi
  | join {lo mid hi : Nat}
      (h1 : CertLegacySlice3 N B L_lo L_cap L_many D_lo D_cap D_many lo mid)
      (h2 : CertLegacySlice3 N B L_lo L_cap L_many D_lo D_cap D_many mid hi) :
      CertLegacySlice3 N B L_lo L_cap L_many D_lo D_cap D_many lo hi

end Collatz.RiseCapsKernel

namespace Collatz.ResidueSieve

def jump4 (xp : Nat) : Nat :=
  let r := Nat.land xp 15
  cond (Nat.ble r 7)
    (cond (Nat.ble r 3)
      (cond (Nat.ble r 1)
        (cond (Nat.beq r 0)
          (Nat.add (Nat.mul 9 (Nat.shiftRight xp 4)) 1)
          (Nat.add (Nat.mul 9 (Nat.shiftRight xp 4)) 2))
        (cond (Nat.beq r 2)
          (Nat.add (Nat.mul 9 (Nat.shiftRight xp 4)) 2)
          (Nat.add (Nat.mul 3 (Nat.shiftRight xp 4)) 1)))
      (cond (Nat.ble r 5)
        (cond (Nat.beq r 4)
          (Nat.add (Nat.mul 3 (Nat.shiftRight xp 4)) 1)
          (Nat.add (Nat.mul 9 (Nat.shiftRight xp 4)) 4))
        (cond (Nat.beq r 6)
          (Nat.add (Nat.mul 27 (Nat.shiftRight xp 4)) 13)
          (Nat.add (Nat.mul 3 (Nat.shiftRight xp 4)) 2))))
    (cond (Nat.ble r 11)
      (cond (Nat.ble r 9)
        (cond (Nat.beq r 8)
          (Nat.add (Nat.mul 27 (Nat.shiftRight xp 4)) 17)
          (Nat.add (Nat.mul 3 (Nat.shiftRight xp 4)) 2))
        (cond (Nat.beq r 10)
          (Nat.add (Nat.mul 27 (Nat.shiftRight xp 4)) 20)
          (Nat.add (Nat.mul 9 (Nat.shiftRight xp 4)) 8)))
      (cond (Nat.ble r 13)
        (cond (Nat.beq r 12)
          (Nat.add (Nat.mul 9 (Nat.shiftRight xp 4)) 8)
          (Nat.add (Nat.mul 27 (Nat.shiftRight xp 4)) 26))
        (cond (Nat.beq r 14)
          (Nat.add (Nat.mul 81 (Nat.shiftRight xp 4)) 80)
          (Nat.add (Nat.shiftRight xp 4) 1))))

def step4c (nm2 m32 : Nat) : Nat → Nat
  | 0 => 0
  | xp + 1 =>
    cond (Nat.ble xp m32)
      (cond (Nat.ble xp nm2) 0 <|
       cond (Nat.beq (Nat.land xp 1) 1) 0 <|
       cond (Nat.beq (Nat.mod xp 3) 1) 0 <|
       Nat.add (Nat.mul 3 (Nat.shiftRight xp 1)) 2)
      (jump4 xp)

def step3_4 (nm2 m32 x : Nat) : Nat :=
  step4c nm2 m32 (step4c nm2 m32 (step4c nm2 m32 x))

def dropFromAux : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, nm2, m32, x =>
    match step3_4 nm2 m32 x with
    | 0 => true
    | yp + 1 => dropFromAux fuel nm2 m32 (Nat.add yp 1)

def dropFrom (fuel n x : Nat) : Bool :=
  match n with
  | 0 => false
  | 1 => false
  | nm2 + 2 =>
    match Nat.shiftRight (Nat.mul 3 n) 1 with
    | 0 => false
    | m32 + 1 => dropFromAux fuel nm2 m32 x

def dropMany : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _ => true
  | _ + 1, _, _, 0, _, _, _ => false
  | k + 1, B, sf, rp + 1, td, 0, p3 =>
    cond (Nat.ble B (Nat.add rp 1)) true <|
    Bool.and (dropFrom sf (Nat.add rp 1) 0)
      (dropMany k B sf (Nat.add (Nat.add rp 1) td) td p3 p3)
  | k + 1, B, sf, rp + 1, td, trp + 1, p3 =>
    cond (Nat.ble B (Nat.add rp 1)) true <|
    Bool.and (dropFrom sf (Nat.add rp 1) (Nat.add trp 1))
      (dropMany k B sf (Nat.add (Nat.add rp 1) td) td (Nat.add (Nat.add trp 1) p3) p3)

structure Node where
  r : Nat
  two_d : Nat
  tr : Nat
  p3 : Nat

def Node.child0 (s : Node) : Node :=
  cond (Nat.beq (Nat.land s.tr 1) 0)
    ⟨s.r, Nat.shiftLeft s.two_d 1, Nat.shiftRight s.tr 1, s.p3⟩
    ⟨s.r, Nat.shiftLeft s.two_d 1, Nat.shiftRight (Nat.add (Nat.mul 3 s.tr) 1) 1, Nat.mul 3 s.p3⟩

def Node.child1 (s : Node) : Node :=
  let tr1 := Nat.add s.tr s.p3
  cond (Nat.beq (Nat.land tr1 1) 0)
    ⟨Nat.add s.r s.two_d, Nat.shiftLeft s.two_d 1, Nat.shiftRight tr1 1, s.p3⟩
    ⟨Nat.add s.r s.two_d, Nat.shiftLeft s.two_d 1,
      Nat.shiftRight (Nat.add (Nat.mul 3 tr1) 1) 1, Nat.mul 3 s.p3⟩

def sieveBody (B sf r two_d tr p3 : Nat) (go : Nat → Nat → Nat → Nat → Bool) : Bool :=
  cond (Nat.ble B r) true <|
  cond (Bool.and (Nat.ble p3 two_d) (Nat.ble (Nat.add tr 1) r)) true <|
  cond (Bool.and (Nat.ble (Nat.mul 2 p3) (Nat.mul 3 two_d))
    (Bool.and (Nat.ble (Nat.mul 2 tr) (Nat.mul 3 r)) (Nat.beq (Nat.mod tr 3) 2))) true <|
  cond (Bool.and (Nat.ble (Nat.mul 4 p3) (Nat.mul 9 two_d))
    (Bool.and (Nat.ble (Nat.mul 4 tr) (Nat.add (Nat.mul 9 r) 4)) (Nat.beq (Nat.mod tr 9) 8))) true <|
  cond (Bool.and (Nat.ble (Nat.mul 8 p3) (Nat.mul 9 two_d))
    (Bool.and (Nat.ble (Nat.mul 8 tr) (Nat.add (Nat.mul 9 r) 4)) (Nat.beq (Nat.mod tr 9) 4))) true <|
  cond (Bool.and (Nat.ble (Nat.mul 8 p3) (Nat.mul 27 two_d))
    (Bool.and (Nat.ble (Nat.mul 8 tr) (Nat.add (Nat.mul 27 r) 18)) (Nat.beq (Nat.mod tr 27) 26))) true <|
  cond (Bool.and (Nat.ble (Nat.mul 16 p3) (Nat.mul 27 two_d))
    (Bool.and (Nat.ble (Nat.mul 16 tr) (Nat.add (Nat.mul 27 r) 18)) (Nat.beq (Nat.mod tr 27) 13))) true <|
  cond (Bool.and (Nat.ble (Nat.mul 16 p3) (Nat.mul 27 two_d))
    (Bool.and (Nat.ble (Nat.mul 16 tr) (Nat.add (Nat.mul 27 r) 22)) (Nat.beq (Nat.mod tr 27) 20))) true <|
  cond (Bool.and (Nat.ble (Nat.mul 16 p3) (Nat.mul 81 two_d))
    (Bool.and (Nat.ble (Nat.mul 16 tr) (Nat.add (Nat.mul 81 r) 64)) (Nat.beq (Nat.mod tr 81) 80))) true <|
  cond (Bool.and (Nat.ble (Nat.mul 32 p3) (Nat.mul 81 two_d))
    (Bool.and (Nat.ble (Nat.mul 32 tr) (Nat.add (Nat.mul 81 r) 64))
      (Bool.or (Nat.beq (Nat.mod tr 81) 20)
        (Bool.or (Nat.beq (Nat.mod tr 81) 40) (Nat.beq (Nat.mod tr 81) 71))))) true <|
  cond (Bool.and (Nat.ble (Nat.mul 64 p3) (Nat.mul 81 two_d))
    (Bool.and (Nat.ble (Nat.mul 64 tr) (Nat.add (Nat.mul 81 r) 72))
      (Bool.or (Nat.beq (Nat.mod tr 81) 10) (Nat.beq (Nat.mod tr 81) 76)))) true <|
  cond (Nat.ble B (Nat.add r (Nat.shiftLeft two_d 3)))
    (dropMany 8 B sf r two_d tr p3) <|
  Bool.and
    (cond (Nat.beq (Nat.land tr 1) 0)
      (go r (Nat.shiftLeft two_d 1) (Nat.shiftRight tr 1) p3)
      (go r (Nat.shiftLeft two_d 1) (Nat.shiftRight (Nat.add (Nat.mul 3 tr) 1) 1) (Nat.mul 3 p3)))
    (cond (Nat.beq (Nat.land (Nat.add tr p3) 1) 0)
      (go (Nat.add r two_d) (Nat.shiftLeft two_d 1) (Nat.shiftRight (Nat.add tr p3) 1) p3)
      (go (Nat.add r two_d) (Nat.shiftLeft two_d 1)
        (Nat.shiftRight (Nat.add (Nat.mul 3 (Nat.add tr p3)) 1) 1) (Nat.mul 3 p3)))

def sieveAux : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | _ + 1, _, _, 0, _, _, _ => false
  | _ + 1, _, _, _ + 1, 0, _, _ => false
  | _ + 1, _, _, _ + 1, _ + 1, _, 0 => false
  | fuel + 1, B, sf, rp + 1, dp + 1, 0, p3p + 1 =>
    sieveBody B sf (Nat.add rp 1) (Nat.add dp 1) 0 (Nat.add p3p 1)
      (sieveAux fuel B sf)
  | fuel + 1, B, sf, rp + 1, dp + 1, trp + 1, p3p + 1 =>
    sieveBody B sf (Nat.add rp 1) (Nat.add dp 1) (Nat.add trp 1) (Nat.add p3p 1)
      (sieveAux fuel B sf)

def sieve (fuel B singleFuel : Nat) (s : Node) : Bool :=
  sieveAux fuel B singleFuel s.r s.two_d s.tr s.p3

def rootNode : Node := ⟨3, 4, 8, 9⟩

def Node.step (s : Node) (b : Bool) : Node :=
  cond b s.child1 s.child0

abbrev B26 : Nat := 67108864
abbrev F26 : Nat := 22
abbrev SF26 : Nat := 34

def n_0 : Node := rootNode.step false
def n_00 : Node := n_0.step false
def n_01 : Node := n_0.step true
def n_010 : Node := n_01.step false
def n_011 : Node := n_01.step true
def n_0110 : Node := n_011.step false
def n_01100 : Node := n_0110.step false
def n_011000 : Node := n_01100.step false
def n_0110000 : Node := n_011000.step false
def n_01100000 : Node := n_0110000.step false
def n_011000000 : Node := n_01100000.step false
def n_011000001 : Node := n_01100000.step true
def n_0110000010 : Node := n_011000001.step false
def n_0110000011 : Node := n_011000001.step true
def n_01100001 : Node := n_0110000.step true
def n_0110001 : Node := n_011000.step true
def n_01100010 : Node := n_0110001.step false
def n_011000100 : Node := n_01100010.step false
def n_011000101 : Node := n_01100010.step true
def n_0110001010 : Node := n_011000101.step false
def n_0110001011 : Node := n_011000101.step true
def n_01100011 : Node := n_0110001.step true
def n_011000110 : Node := n_01100011.step false
def n_0110001100 : Node := n_011000110.step false
def n_0110001101 : Node := n_011000110.step true
def n_011000111 : Node := n_01100011.step true
def n_0110001110 : Node := n_011000111.step false
def n_01100011100 : Node := n_0110001110.step false
def n_01100011101 : Node := n_0110001110.step true
def n_0110001111 : Node := n_011000111.step true
def n_011001 : Node := n_01100.step true
def n_0110010 : Node := n_011001.step false
def n_01100100 : Node := n_0110010.step false
def n_01100101 : Node := n_0110010.step true
def n_011001010 : Node := n_01100101.step false
def n_0110010100 : Node := n_011001010.step false
def n_0110010101 : Node := n_011001010.step true
def n_011001011 : Node := n_01100101.step true
def n_0110011 : Node := n_011001.step true
def n_01101 : Node := n_0110.step true
def n_011010 : Node := n_01101.step false
def n_0110100 : Node := n_011010.step false
def n_01101000 : Node := n_0110100.step false
def n_011010000 : Node := n_01101000.step false
def n_0110100000 : Node := n_011010000.step false
def n_0110100001 : Node := n_011010000.step true
def n_011010001 : Node := n_01101000.step true
def n_01101001 : Node := n_0110100.step true
def n_0110101 : Node := n_011010.step true
def n_011011 : Node := n_01101.step true
def n_0111 : Node := n_011.step true
def n_01110 : Node := n_0111.step false
def n_01111 : Node := n_0111.step true
def n_011110 : Node := n_01111.step false
def n_011111 : Node := n_01111.step true
def n_0111110 : Node := n_011111.step false
def n_01111100 : Node := n_0111110.step false
def n_011111000 : Node := n_01111100.step false
def n_0111110000 : Node := n_011111000.step false
def n_0111110001 : Node := n_011111000.step true
def n_011111001 : Node := n_01111100.step true
def n_01111101 : Node := n_0111110.step true
def n_0111111 : Node := n_011111.step true
def n_1 : Node := rootNode.step true
def n_10 : Node := n_1.step false
def n_100 : Node := n_10.step false
def n_1000 : Node := n_100.step false
def n_10000 : Node := n_1000.step false
def n_10001 : Node := n_1000.step true
def n_100010 : Node := n_10001.step false
def n_1000100 : Node := n_100010.step false
def n_1000101 : Node := n_100010.step true
def n_10001010 : Node := n_1000101.step false
def n_100010100 : Node := n_10001010.step false
def n_1000101000 : Node := n_100010100.step false
def n_1000101001 : Node := n_100010100.step true
def n_100010101 : Node := n_10001010.step true
def n_10001011 : Node := n_1000101.step true
def n_100011 : Node := n_10001.step true
def n_1001 : Node := n_100.step true
def n_10010 : Node := n_1001.step false
def n_100100 : Node := n_10010.step false
def n_100101 : Node := n_10010.step true
def n_1001010 : Node := n_100101.step false
def n_10010100 : Node := n_1001010.step false
def n_100101000 : Node := n_10010100.step false
def n_1001010000 : Node := n_100101000.step false
def n_1001010001 : Node := n_100101000.step true
def n_100101001 : Node := n_10010100.step true
def n_10010101 : Node := n_1001010.step true
def n_1001011 : Node := n_100101.step true
def n_10011 : Node := n_1001.step true
def n_100110 : Node := n_10011.step false
def n_1001100 : Node := n_100110.step false
def n_10011000 : Node := n_1001100.step false
def n_100110000 : Node := n_10011000.step false
def n_100110001 : Node := n_10011000.step true
def n_1001100010 : Node := n_100110001.step false
def n_1001100011 : Node := n_100110001.step true
def n_10011001 : Node := n_1001100.step true
def n_1001101 : Node := n_100110.step true
def n_10011010 : Node := n_1001101.step false
def n_100110100 : Node := n_10011010.step false
def n_100110101 : Node := n_10011010.step true
def n_1001101010 : Node := n_100110101.step false
def n_1001101011 : Node := n_100110101.step true
def n_10011011 : Node := n_1001101.step true
def n_100110110 : Node := n_10011011.step false
def n_1001101100 : Node := n_100110110.step false
def n_1001101101 : Node := n_100110110.step true
def n_100110111 : Node := n_10011011.step true
def n_1001101110 : Node := n_100110111.step false
def n_1001101111 : Node := n_100110111.step true
def n_10011011110 : Node := n_1001101111.step false
def n_10011011111 : Node := n_1001101111.step true
def n_100111 : Node := n_10011.step true
def n_1001110 : Node := n_100111.step false
def n_10011100 : Node := n_1001110.step false
def n_10011101 : Node := n_1001110.step true
def n_100111010 : Node := n_10011101.step false
def n_1001110100 : Node := n_100111010.step false
def n_1001110101 : Node := n_100111010.step true
def n_100111011 : Node := n_10011101.step true
def n_1001111 : Node := n_100111.step true
def n_101 : Node := n_10.step true
def n_11 : Node := n_1.step true
def n_110 : Node := n_11.step false
def n_1100 : Node := n_110.step false
def n_1101 : Node := n_110.step true
def n_11010 : Node := n_1101.step false
def n_110100 : Node := n_11010.step false
def n_1101000 : Node := n_110100.step false
def n_11010000 : Node := n_1101000.step false
def n_11010001 : Node := n_1101000.step true
def n_110100010 : Node := n_11010001.step false
def n_110100011 : Node := n_11010001.step true
def n_1101000110 : Node := n_110100011.step false
def n_1101000111 : Node := n_110100011.step true
def n_1101001 : Node := n_110100.step true
def n_110101 : Node := n_11010.step true
def n_11011 : Node := n_1101.step true
def n_110110 : Node := n_11011.step false
def n_1101100 : Node := n_110110.step false
def n_11011000 : Node := n_1101100.step false
def n_110110000 : Node := n_11011000.step false
def n_1101100000 : Node := n_110110000.step false
def n_1101100001 : Node := n_110110000.step true
def n_110110001 : Node := n_11011000.step true
def n_11011001 : Node := n_1101100.step true
def n_1101101 : Node := n_110110.step true
def n_110111 : Node := n_11011.step true
def n_1101110 : Node := n_110111.step false
def n_11011100 : Node := n_1101110.step false
def n_110111000 : Node := n_11011100.step false
def n_1101110000 : Node := n_110111000.step false
def n_1101110001 : Node := n_110111000.step true
def n_110111001 : Node := n_11011100.step true
def n_1101110010 : Node := n_110111001.step false
def n_11011100100 : Node := n_1101110010.step false
def n_11011100101 : Node := n_1101110010.step true
def n_1101110011 : Node := n_110111001.step true
def n_11011101 : Node := n_1101110.step true
def n_110111010 : Node := n_11011101.step false
def n_1101110100 : Node := n_110111010.step false
def n_1101110101 : Node := n_110111010.step true
def n_110111011 : Node := n_11011101.step true
def n_1101111 : Node := n_110111.step true
def n_11011110 : Node := n_1101111.step false
def n_110111100 : Node := n_11011110.step false
def n_1101111000 : Node := n_110111100.step false
def n_1101111001 : Node := n_110111100.step true
def n_110111101 : Node := n_11011110.step true
def n_11011111 : Node := n_1101111.step true
def n_111 : Node := n_11.step true
def n_1110 : Node := n_111.step false
def n_11100 : Node := n_1110.step false
def n_111000 : Node := n_11100.step false
def n_1110000 : Node := n_111000.step false
def n_11100000 : Node := n_1110000.step false
def n_111000000 : Node := n_11100000.step false
def n_111000001 : Node := n_11100000.step true
def n_1110000010 : Node := n_111000001.step false
def n_1110000011 : Node := n_111000001.step true
def n_11100001 : Node := n_1110000.step true
def n_1110001 : Node := n_111000.step true
def n_111001 : Node := n_11100.step true
def n_1110010 : Node := n_111001.step false
def n_11100100 : Node := n_1110010.step false
def n_111001000 : Node := n_11100100.step false
def n_1110010000 : Node := n_111001000.step false
def n_1110010001 : Node := n_111001000.step true
def n_11100100010 : Node := n_1110010001.step false
def n_11100100011 : Node := n_1110010001.step true
def n_111001001 : Node := n_11100100.step true
def n_1110010010 : Node := n_111001001.step false
def n_1110010011 : Node := n_111001001.step true
def n_11100101 : Node := n_1110010.step true
def n_111001010 : Node := n_11100101.step false
def n_111001011 : Node := n_11100101.step true
def n_1110010110 : Node := n_111001011.step false
def n_1110010111 : Node := n_111001011.step true
def n_1110011 : Node := n_111001.step true
def n_11100110 : Node := n_1110011.step false
def n_111001100 : Node := n_11100110.step false
def n_111001101 : Node := n_11100110.step true
def n_1110011010 : Node := n_111001101.step false
def n_1110011011 : Node := n_111001101.step true
def n_11100111 : Node := n_1110011.step true
def n_11101 : Node := n_1110.step true
def n_1111 : Node := n_111.step true
def n_11110 : Node := n_1111.step false
def n_111100 : Node := n_11110.step false
def n_1111000 : Node := n_111100.step false
def n_1111001 : Node := n_111100.step true
def n_11110010 : Node := n_1111001.step false
def n_111100100 : Node := n_11110010.step false
def n_1111001000 : Node := n_111100100.step false
def n_1111001001 : Node := n_111100100.step true
def n_111100101 : Node := n_11110010.step true
def n_11110011 : Node := n_1111001.step true
def n_111101 : Node := n_11110.step true
def n_1111010 : Node := n_111101.step false
def n_11110100 : Node := n_1111010.step false
def n_11110101 : Node := n_1111010.step true
def n_111101010 : Node := n_11110101.step false
def n_1111010100 : Node := n_111101010.step false
def n_1111010101 : Node := n_111101010.step true
def n_111101011 : Node := n_11110101.step true
def n_1111011 : Node := n_111101.step true
def n_11110110 : Node := n_1111011.step false
def n_111101100 : Node := n_11110110.step false
def n_1111011000 : Node := n_111101100.step false
def n_1111011001 : Node := n_111101100.step true
def n_111101101 : Node := n_11110110.step true
def n_1111011010 : Node := n_111101101.step false
def n_11110110100 : Node := n_1111011010.step false
def n_11110110101 : Node := n_1111011010.step true
def n_1111011011 : Node := n_111101101.step true
def n_11110111 : Node := n_1111011.step true
def n_111101110 : Node := n_11110111.step false
def n_1111011100 : Node := n_111101110.step false
def n_1111011101 : Node := n_111101110.step true
def n_111101111 : Node := n_11110111.step true
def n_11111 : Node := n_1111.step true
def n_111110 : Node := n_11111.step false
def n_1111100 : Node := n_111110.step false
def n_11111000 : Node := n_1111100.step false
def n_111110000 : Node := n_11111000.step false
def n_111110001 : Node := n_11111000.step true
def n_1111100010 : Node := n_111110001.step false
def n_1111100011 : Node := n_111110001.step true
def n_11111001 : Node := n_1111100.step true
def n_111110010 : Node := n_11111001.step false
def n_1111100100 : Node := n_111110010.step false
def n_1111100101 : Node := n_111110010.step true
def n_111110011 : Node := n_11111001.step true
def n_1111100110 : Node := n_111110011.step false
def n_1111100111 : Node := n_111110011.step true
def n_11111001110 : Node := n_1111100111.step false
def n_11111001111 : Node := n_1111100111.step true
def n_1111101 : Node := n_111110.step true
def n_11111010 : Node := n_1111101.step false
def n_11111011 : Node := n_1111101.step true
def n_111110110 : Node := n_11111011.step false
def n_1111101100 : Node := n_111110110.step false
def n_1111101101 : Node := n_111110110.step true
def n_111110111 : Node := n_11111011.step true
def n_111111 : Node := n_11111.step true
def n_1111110 : Node := n_111111.step false
def n_11111100 : Node := n_1111110.step false
def n_111111000 : Node := n_11111100.step false
def n_111111001 : Node := n_11111100.step true
def n_1111110010 : Node := n_111111001.step false
def n_1111110011 : Node := n_111111001.step true
def n_11111101 : Node := n_1111110.step true
def n_111111010 : Node := n_11111101.step false
def n_1111110100 : Node := n_111111010.step false
def n_1111110101 : Node := n_111111010.step true
def n_111111011 : Node := n_11111101.step true
def n_1111110110 : Node := n_111111011.step false
def n_1111110111 : Node := n_111111011.step true
def n_11111101110 : Node := n_1111110111.step false
def n_11111101111 : Node := n_1111110111.step true
def n_1111111 : Node := n_111111.step true
def n_11111110 : Node := n_1111111.step false
def n_111111100 : Node := n_11111110.step false
def n_1111111000 : Node := n_111111100.step false
def n_1111111001 : Node := n_111111100.step true
def n_11111110010 : Node := n_1111111001.step false
def n_11111110011 : Node := n_1111111001.step true
def n_111111101 : Node := n_11111110.step true
def n_1111111010 : Node := n_111111101.step false
def n_1111111011 : Node := n_111111101.step true
def n_11111111 : Node := n_1111111.step true
def n_111111110 : Node := n_11111111.step false
def n_1111111100 : Node := n_111111110.step false
def n_1111111101 : Node := n_111111110.step true
def n_11111111010 : Node := n_1111111101.step false
def n_11111111011 : Node := n_1111111101.step true
def n_111111111 : Node := n_11111111.step true
def n_1111111110 : Node := n_111111111.step false
def n_11111111100 : Node := n_1111111110.step false
def n_11111111101 : Node := n_1111111110.step true
def n_1111111111 : Node := n_111111111.step true
def n_11111111110 : Node := n_1111111111.step false
def n_11111111111 : Node := n_1111111111.step true
def n_111111111110 : Node := n_11111111111.step false
def n_111111111111 : Node := n_11111111111.step true

end Collatz.ResidueSieve
