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

end Collatz.RiseCapsKernel
