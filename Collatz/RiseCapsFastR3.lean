import Collatz.RiseCapsFastR2

/-!
# Fast Unboxed-Scalar 16x-Unrolled 3-Rise Meet-in-the-Middle Slice Engine

Implements `checkR3BitSlice16` (decoupled from `ValidTablesRange3`, using 48-bit unboxed
scalar extraction per 16-step chunk and bounded GMP bitmasks `maskL`, `maskR`) and proves
`checkR3BitSlice16_sound`.
-/

namespace Collatz.RiseCapsFastR3

open Collatz Collatz.Cycles Collatz.RiseCaps Collatz.RiseCapsFastR2

private lemma nat_land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
private lemma nat_xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
private lemma nat_shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
private lemma nat_shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

private lemma ite_cond_false {α : Sort*} [Decidable (false = true)] (a b : α) :
    (if false = true then a else b) = b := if_neg Bool.noConfusion

private lemma ite_cond_true {α : Sort*} [Decidable (true = true)] (a b : α) :
    (if true = true then a else b) = a := if_pos rfl

@[simp] private lemma bindB_eq (x : ℕ) (f : ℕ → Bool) : bindB x f = f x := by
  unfold bindB; rw [show Nat.add 1 x = x + 1 from Nat.add_comm 1 x]

@[simp] private lemma bindN_eq (x : ℕ) (f : ℕ → ℕ) : bindN x f = f x := by
  unfold bindN; rw [show Nat.add 1 x = x + 1 from Nat.add_comm 1 x]

@[simp] private lemma bindStrict_eq {α : Type} (d : α) (x : ℕ) (f : ℕ → α) :
    bindStrict d x f = f x := by
  unfold bindStrict; rw [show Nat.add 1 x = x + 1 from Nat.add_comm 1 x]

private lemma bindB_true_iff {x : ℕ} {f : ℕ → Bool} :
    bindB x f = true ↔ ∃ y, y = x ∧ f y = true :=
  ⟨fun h => ⟨x, rfl, by rwa [bindB_eq] at h⟩, fun ⟨_, hy, hf⟩ => by rw [bindB_eq, ← hy]; exact hf⟩

private lemma land_mask_eq_mod (x w : ℕ) :
    Nat.land x (Nat.sub (Nat.shiftLeft 1 w) 1) = x % 2 ^ w := by
  change x &&& (1 <<< w - 1) = x % 2 ^ w
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

private lemma land_one_eq_mod_two (x : ℕ) : Nat.land x 1 = x % 2 :=
  land_mask_eq_mod x 1

@[simp] private lemma mkRowA_eq' (a va ua vaN uaN : ℕ) :
    mkRowA a va ua vaN uaN = ⟨a, va, ua, vaN, uaN⟩ := by
  unfold mkRowA
  rw [show Nat.add 1 a = a + 1 from Nat.add_comm 1 a,
    show Nat.add 1 va = va + 1 from Nat.add_comm 1 va,
    show Nat.add 1 ua = ua + 1 from Nat.add_comm 1 ua,
    show Nat.add 1 vaN = vaN + 1 from Nat.add_comm 1 vaN,
    show Nat.add 1 uaN = uaN + 1 from Nat.add_comm 1 uaN]

@[simp] private lemma mkRowS_eq' (s us usN : ℕ) :
    mkRowS s us usN = ⟨s, us, usN⟩ := by
  unfold mkRowS
  rw [show Nat.add 1 s = s + 1 from Nat.add_comm 1 s,
    show Nat.add 1 us = us + 1 from Nat.add_comm 1 us,
    show Nat.add 1 usN = usN + 1 from Nat.add_comm 1 usN]

@[simp] private lemma mkEntryL_eq' (k a l vaN uaN : ℕ) :
    mkEntryL k a l vaN uaN = ⟨k, a, l, vaN, uaN⟩ := by
  unfold mkEntryL
  rw [show Nat.add 1 k = k + 1 from Nat.add_comm 1 k,
    show Nat.add 1 a = a + 1 from Nat.add_comm 1 a,
    show Nat.add 1 l = l + 1 from Nat.add_comm 1 l,
    show Nat.add 1 vaN = vaN + 1 from Nat.add_comm 1 vaN,
    show Nat.add 1 uaN = uaN + 1 from Nat.add_comm 1 uaN]

@[simp] private lemma mkEntryR_eq' (k s diffS : ℕ) :
    mkEntryR k s diffS = ⟨k, s, diffS⟩ := by
  unfold mkEntryR
  rw [show Nat.add 1 k = k + 1 from Nat.add_comm 1 k,
    show Nat.add 1 s = s + 1 from Nat.add_comm 1 s,
    show Nat.add 1 diffS = diffS + 1 from Nat.add_comm 1 diffS]

/-! ## Part 1: Engine Definitions (`checkR3BitSlice16`) -/

def setBitGMP (m bit : ℕ) : ℕ :=
  let p := Nat.shiftLeft 1 bit
  Nat.xor m (Nat.xor p (Nat.land m p))

def hasBitGMP (m bit : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight m bit) 1) 1

def iter1 {α : Type} (step : α → α) : ℕ → α → α
  | 0, s => s
  | n + 1, s => iter1 step n (step s)

def step16 {α : Type} (f : α → α) (s : α) : α :=
  let s := f (f (f (f s)))
  let s := f (f (f (f s)))
  let s := f (f (f (f s)))
  f (f (f (f s)))

def m48 : ℕ := 281474976710655

def buildTablesOnlyR3 (N sMaxPow twoPowT2 maskP maskN : ℕ) :
    ℕ → ℕ → ℕ → List RowA → List RowS → (List RowA × List RowS)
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

def addMaskLKey (W p_lo p_hi bsh kL maskL : ℕ) : ℕ :=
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

def stepMaskL (W maskW p_lo p_hi bsh ua_s : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  match st with
  | (va_cur, maskL) =>
    let kL := Nat.land (Nat.sub (Nat.add (Nat.land va_cur maskW) W) ua_s) maskW
    (Nat.shiftRight va_cur 1, addMaskLKey W p_lo p_hi bsh kL maskL)

def iterMaskL16 (W maskW p_lo p_hi bsh ua_s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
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

def genMaskLOuter16 (N start W maskW L_lo L_cap : ℕ) (L_many : Bool) (p_lo p_hi bsh : ℕ) :
    List RowA → ℕ → ℕ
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

def testRHitAndSet (p_lo p_hi bsh maskL tR maskR : ℕ) : Bool × ℕ :=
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
  d : ℕ
  us_cur : ℕ
  maskR : ℕ
  acc : List EntryR

def stepFiltR (twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN : ℕ) (st : StateR) : StateR :=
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

def iterFiltR16 (twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List EntryR → (ℕ × List EntryR)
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

def genFiltROuter16 (N t twoN maskN start W maskW D_lo D_cap : ℕ) (D_many : Bool)
    (p_lo p_hi bsh maskL : ℕ) : List RowS → ℕ → List EntryR → (ℕ × List EntryR)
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
  l : ℕ
  va_cur : ℕ
  acc : List EntryL

def pushFiltL (W p_lo p_hi bsh maskR kL a l vaN uaN : ℕ) (acc : List EntryL) : List EntryL :=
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

def stepFiltL (W maskW p_lo p_hi bsh maskR a ua_s vaN uaN : ℕ) (st : StateL) : StateL :=
  match st with
  | ⟨l, va_cur, acc⟩ =>
    let kL := Nat.land (Nat.sub (Nat.add (Nat.land va_cur maskW) W) ua_s) maskW
    StateL.mk (Nat.add l 1) (Nat.shiftRight va_cur 1)
      (pushFiltL W p_lo p_hi bsh maskR kL a l vaN uaN acc)

def iterFiltL16 (W maskW p_lo p_hi bsh maskR a ua_s vaN uaN : ℕ) :
    ℕ → ℕ → ℕ → ℕ → List EntryL → List EntryL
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

def genFiltLOuter16 (N start W maskW L_lo L_cap : ℕ) (L_many : Bool) (p_lo p_hi bsh maskR : ℕ) :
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

def radixPassesFast {α : Type} (getKey : α → ℕ) : ℕ → ℕ → List α → List α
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

def twoPtrScanStrict (ctzFuel B maskN twoN : ℕ) : List EntryL → List EntryR → Bool
  | [], _ => true
  | eL :: xs, ys =>
    match dropSmallR eL.key ys with
    | [] => true
    | y :: ys' =>
      scanRowR ctzFuel B maskN twoN eL (y :: ys') &&
      twoPtrScanStrict ctzFuel B maskN twoN xs (y :: ys')

def checkR3BitSlice16 (N B L_lo L_cap : ℕ) (L_many : Bool)
    (D_lo D_cap : ℕ) (D_many : Bool) (p_lo_in p_hi_in bsh : ℕ) : Bool :=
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

/-! ## Part 2: Bitmask, 48-Bit Scalar Chunking, and Mutual-Filter Soundness -/

private lemma step16_eq_iter1 {α : Type} (f : α → α) (s : α) : step16 f s = iter1 f 16 s := rfl

private lemma land_m48_eq_mod (x : ℕ) : Nat.land x m48 = x % 2 ^ 48 := by
  have : m48 = Nat.sub (Nat.shiftLeft 1 48) 1 := by decide
  rw [this, land_mask_eq_mod]

private lemma w48_window_eq {x i width maskW : ℕ} (hw : width ≤ 33) (hi : i < 16)
    (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1) :
    Nat.land (x % 2 ^ 48 / 2 ^ i) maskW = (x / 2 ^ i) % 2 ^ width := by
  rw [hmaskW, land_mask_eq_mod,
    div_mod_eq_mod_mul_div (x % 2 ^ 48) (2 ^ i) (2 ^ width) (by positivity) (by positivity),
    Nat.mod_mod_of_dvd x (by rw [← pow_add]; exact Nat.pow_dvd_pow 2 (by omega)),
    ← div_mod_eq_mod_mul_div x (2 ^ i) (2 ^ width) (by positivity) (by positivity)]

private lemma cnt_split_16 (cnt : ℕ) :
    16 * Nat.shiftRight cnt 4 + Nat.land cnt 15 = cnt ∧ Nat.land cnt 15 < 16 := by
  have hm15 : (15 : ℕ) = Nat.sub (Nat.shiftLeft 1 4) 1 := by decide
  rw [nat_shr_eq, Nat.shiftRight_eq_div_pow, hm15, land_mask_eq_mod]
  change 16 * (cnt / 16) + cnt % 16 = cnt ∧ cnt % 16 < 16
  exact ⟨Nat.div_add_mod cnt 16, Nat.mod_lt cnt (by decide)⟩

private lemma hasBitGMP_eq (m bit : ℕ) : hasBitGMP m bit = Nat.testBit m bit := by
  unfold hasBitGMP
  rw [land_one_eq_mod_two, nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ bit) with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

private lemma hasBitGMP_setBitGMP_self (m bit : ℕ) : hasBitGMP (setBitGMP m bit) bit = true := by
  rw [hasBitGMP_eq]; unfold setBitGMP
  change Nat.testBit (m ^^^ ((1 <<< bit) ^^^ (m &&& (1 <<< bit)))) bit = true
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow, decide_eq_true rfl]
  cases Nat.testBit m bit <;> rfl

private lemma hasBitGMP_setBitGMP_mono {m bit j : ℕ} (h : hasBitGMP m j = true) :
    hasBitGMP (setBitGMP m bit) j = true := by
  rw [hasBitGMP_eq] at h ⊢; unfold setBitGMP
  change Nat.testBit (m ^^^ ((1 <<< bit) ^^^ (m &&& (1 <<< bit)))) j = true
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, h]
  cases Nat.testBit (1 <<< bit) j <;> rfl

private lemma bucket_hit_b1_or_b2 {p_lo tL tR bsh : ℕ} (hbsh : 2 ≤ bsh)
    (hlo : p_lo ≤ tL) (hle1 : tR ≤ tL + 1) (hle2 : tL ≤ tR + 2) :
    let bL := Nat.shiftRight (Nat.sub tL p_lo) bsh
    bL = Nat.shiftRight (Nat.sub (Nat.sub tR 1) p_lo) bsh ∨
      bL = Nat.shiftRight (Nat.sub (Nat.add tR 2) p_lo) bsh := by
  dsimp only
  simp only [nat_shr_eq, Nat.shiftRight_eq_div_pow, nat_sub_eq, nat_add_eq]
  set S := 2 ^ bsh
  have hS4 : 4 ≤ S := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ bsh := Nat.pow_le_pow_right (by decide) hbsh
  set u := tR - 1 - p_lo
  set x := tL - p_lo
  set v := tR + 2 - p_lo
  have hux : u ≤ x := by omega
  have hxv : x ≤ v := by omega
  have hvu : v ≤ u + 3 := by omega
  have hdiv1 : u / S ≤ x / S := Nat.div_le_div_right hux
  have hdiv2 : x / S ≤ v / S := Nat.div_le_div_right hxv
  have hdiv_span : v / S ≤ u / S + 1 := by
    apply Nat.le_of_lt_succ
    apply Nat.div_lt_of_lt_mul
    have := Nat.div_add_mod u S
    have := Nat.mod_lt u (by omega : 0 < S)
    nlinarith
  omega

private lemma forceListL_eq : ∀ (xs acc : List EntryL) (k : List EntryL → Bool),
    forceListL xs acc k = k (List.reverseAux xs acc)
  | [], _, _ => rfl
  | e :: es, acc, k => forceListL_eq es (e :: acc) k

private lemma withForcedL_eq (xs : List EntryL) (k : List EntryL → Bool) :
    withForcedL xs k = k xs := by
  unfold withForcedL; rw [forceListL_eq, forceListL_eq]
  change k xs.reverse.reverse = k xs; rw [List.reverse_reverse]

private lemma forceListR_eq : ∀ (xs acc : List EntryR) (k : List EntryR → Bool),
    forceListR xs acc k = k (List.reverseAux xs acc)
  | [], _, _ => rfl
  | e :: es, acc, k => forceListR_eq es (e :: acc) k

private lemma withForcedR_eq (xs : List EntryR) (k : List EntryR → Bool) :
    withForcedR xs k = k xs := by
  unfold withForcedR; rw [forceListR_eq, forceListR_eq]
  change k xs.reverse.reverse = k xs; rw [List.reverse_reverse]

private lemma radixPassesFast_eq {α : Type} (getKey : α → ℕ) :
    ∀ (p sh : ℕ) (xs : List α), radixPassesFast getKey p sh xs = radixPasses getKey p sh xs
  | 0, _, _ => rfl
  | p + 1, sh, xs => by
    dsimp only [radixPassesFast, radixPasses]
    rw [bindStrict_eq, bindStrict_eq]
    exact radixPassesFast_eq getKey p (Nat.add sh 4) _

private lemma twoPtrScan_nil_right (ctzFuel B maskN twoN : ℕ) :
    ∀ (xs : List EntryL), twoPtrScan ctzFuel B maskN twoN xs [] = true
  | [] => rfl
  | _ :: xs' => by dsimp only [twoPtrScan, dropSmallR, scanRowR]; simp [twoPtrScan_nil_right ctzFuel B maskN twoN xs']

private lemma twoPtrScanStrict_eq (ctzFuel B maskN twoN : ℕ) :
    ∀ (xs : List EntryL) (ys : List EntryR),
      twoPtrScanStrict ctzFuel B maskN twoN xs ys = twoPtrScan ctzFuel B maskN twoN xs ys
  | [], _ => rfl
  | eL :: xs, ys => by
    dsimp only [twoPtrScanStrict, twoPtrScan]
    cases hd : dropSmallR eL.key ys with
    | nil => dsimp only [scanRowR]; simp [twoPtrScan_nil_right]
    | cons y ys' => dsimp only; rw [twoPtrScanStrict_eq ctzFuel B maskN twoN xs (y :: ys')]

/-! ### `buildTablesOnlyR3` Membership Specification -/

private lemma buildTablesOnlyR3_mono {N sMaxPow twoPowT2 maskP maskN : ℕ} :
    ∀ (cnt k c : ℕ) (rA0 : List RowA) (rS0 : List RowS),
      let res := buildTablesOnlyR3 N sMaxPow twoPowT2 maskP maskN cnt k c rA0 rS0
      (∀ x ∈ rA0, x ∈ res.1) ∧ (∀ y ∈ rS0, y ∈ res.2)
  | 0, _, _, _, _ => ⟨fun _ hx => hx, fun _ hy => hy⟩
  | cnt + 1, k, c, rA0, rS0 => by
    dsimp only [buildTablesOnlyR3]
    rw [bindStrict_eq, bindStrict_eq, bindStrict_eq, bindStrict_eq]
    set uk := Nat.land (Nat.shiftLeft c k) maskP
    set c_next := Nat.land (Nat.mul 3 c) maskP
    set k_next := Nat.sub k 1
    set uaN := Nat.land uk maskN
    set rowsS' := if Nat.ble 2 k && (Nat.blt sMaxPow k || Nat.ble twoPowT2 (Nat.pow 3 k))
      then mkRowS k uk uaN :: rS0 else rS0
    have hS : ∀ y ∈ rS0, y ∈ rowsS' := fun y hy => by dsimp only [rowsS']; split_ifs <;> simp [hy]
    cases Nat.blt k N && Nat.ble 1 uk
    · rw [ite_cond_false]
      obtain ⟨mA, mS⟩ := buildTablesOnlyR3_mono cnt k_next c_next rA0 rowsS'
      exact ⟨mA, fun y hy => mS y (hS y hy)⟩
    · rw [ite_cond_true, bindStrict_eq, bindStrict_eq]
      obtain ⟨mA, mS⟩ := buildTablesOnlyR3_mono cnt k_next c_next
        (mkRowA k (Nat.sub uk 1) uk (Nat.land (Nat.sub uk 1) maskN) uaN :: rA0) rowsS'
      exact ⟨fun x hx => mA x (List.mem_cons_of_mem _ hx), fun y hy => mS y (hS y hy)⟩

private lemma buildTablesOnlyR3_spec {N P t sMaxPow twoPowT2 maskP maskN : ℕ}
    (h1P : 1 ≤ P) (htwoPowT2 : twoPowT2 = 2 ^ (t + 2))
    (hmaskP : maskP = Nat.sub (Nat.shiftLeft 1 P) 1)
    (hmaskN : maskN = Nat.sub (Nat.shiftLeft 1 N) 1) :
    ∀ (cnt k c : ℕ) (rA0 : List RowA) (rS0 : List RowS),
      cnt = k → (3 ^ k * c) % 2 ^ P = 1 →
      let res := buildTablesOnlyR3 N sMaxPow twoPowT2 maskP maskN cnt k c rA0 rS0
      ∀ j, 1 ≤ j → j ≤ k →
        let uj := (2 ^ j * pureInvOdd (3 ^ j) P) % 2 ^ P
        (2 ≤ j → 2 ^ (t + 2) ≤ 3 ^ j → ⟨j, uj, uj % 2 ^ N⟩ ∈ res.2) ∧
        (j < N → 1 ≤ uj → ⟨j, uj - 1, uj, (uj - 1) % 2 ^ N, uj % 2 ^ N⟩ ∈ res.1)
  | 0, _, _, _, _, hcnt, _, _, hj1, hjk => by omega
  | cnt + 1, k, c, rA0, rS0, hcnt, hinv, j, hj1, hjk => by
    dsimp only [buildTablesOnlyR3]
    rw [bindStrict_eq, bindStrict_eq, bindStrict_eq, bindStrict_eq]
    set uk := Nat.land (Nat.shiftLeft c k) maskP
    set c_next := Nat.land (Nat.mul 3 c) maskP
    set k_next := Nat.sub k 1
    set uaN := Nat.land uk maskN
    have hk_next : k_next = cnt := by dsimp only [k_next]; rw [nat_sub_eq]; omega
    have hinv_next : (3 ^ k_next * c_next) % 2 ^ P = 1 := by
      have hc_eq : c_next = (3 * c) % 2 ^ P := by
        dsimp only [c_next]; rw [hmaskP, land_mask_eq_mod, nat_mul_eq]
      rw [hc_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
        show 3 ^ k_next * (3 * c) = 3 ^ k * c by
          (conv_rhs => rw [show k = k_next + 1 by omega, pow_succ]); ring, hinv]
    rcases (by omega : j ≤ k_next ∨ j = k) with hj_lt | rfl
    · cases Nat.blt k N && Nat.ble 1 uk
      · rw [ite_cond_false]
        exact buildTablesOnlyR3_spec h1P htwoPowT2 hmaskP hmaskN cnt k_next c_next _ _
          hk_next.symm hinv_next j hj1 hj_lt
      · rw [ite_cond_true, bindStrict_eq, bindStrict_eq]
        exact buildTablesOnlyR3_spec h1P htwoPowT2 hmaskP hmaskN cnt k_next c_next _ _
          hk_next.symm hinv_next j hj1 hj_lt
    · have hc_eq : c % 2 ^ P = pureInvOdd (3 ^ j) P % 2 ^ P :=
        inv_odd_unique hinv (pureInvOdd_spec (three_pow_odd j) P h1P).1
      have huk_eq : uk = (2 ^ j * pureInvOdd (3 ^ j) P) % 2 ^ P := by
        dsimp only [uk]; rw [hmaskP, land_mask_eq_mod, nat_shl_eq, Nat.shiftLeft_eq, mul_comm c,
          Nat.mul_mod (2 ^ j) c, hc_eq, ← Nat.mul_mod]
      have huaN_eq : uaN = uk % 2 ^ N := by dsimp only [uaN]; rw [hmaskN, land_mask_eq_mod]
      rw [← huk_eq]
      refine ⟨fun hj2 h3j => ?_, fun hjlt huk1 => ?_⟩
      · have hS_cond : (Nat.ble 2 j && (Nat.blt sMaxPow j || Nat.ble twoPowT2 (Nat.pow 3 j))) = true := by
          rw [Bool.and_eq_true_iff]
          refine ⟨Nat.ble_eq_true_of_le hj2, ?_⟩
          rw [Bool.or_eq_true, htwoPowT2, nat_pow_eq]
          exact Or.inr (Nat.ble_eq_true_of_le h3j)
        cases Nat.blt j N && Nat.ble 1 uk
        · rw [ite_cond_false]
          refine (buildTablesOnlyR3_mono cnt k_next c_next _ _).2 _ ?_
          rw [hS_cond, ite_cond_true, mkRowS_eq', huaN_eq]; exact List.mem_cons_self
        · rw [ite_cond_true, bindStrict_eq, bindStrict_eq]
          refine (buildTablesOnlyR3_mono cnt k_next c_next _ _).2 _ ?_
          rw [hS_cond, ite_cond_true, mkRowS_eq', huaN_eq]; exact List.mem_cons_self
      · have hA_cond : (Nat.blt j N && Nat.ble 1 uk) = true := by
          have hjlt_b : Nat.blt j N = true := Nat.ble_eq_true_of_le hjlt
          rw [hjlt_b, Nat.ble_eq_true_of_le huk1]; rfl
        rw [hA_cond, ite_cond_true, bindStrict_eq, bindStrict_eq]
        refine (buildTablesOnlyR3_mono cnt k_next c_next _ _).1 _ ?_
        rw [mkRowA_eq', nat_sub_eq, hmaskN, land_mask_eq_mod, huaN_eq]
        exact List.mem_cons_self

/-! ### Pass 1 (`genMaskLOuter16`) Soundness -/

private lemma addMaskLKey_mono {W p_lo p_hi bsh kL maskL bit : ℕ}
    (h : hasBitGMP maskL bit = true) :
    hasBitGMP (addMaskLKey W p_lo p_hi bsh kL maskL) bit = true := by
  unfold addMaskLKey
  set m1 := if Nat.ble p_lo kL && Nat.blt kL p_hi then
      setBitGMP maskL (Nat.shiftRight (Nat.sub kL p_lo) bsh) else maskL
  have hm1 : hasBitGMP m1 bit = true := by
    dsimp only [m1]
    cases Nat.ble p_lo kL && Nat.blt kL p_hi
    · rw [ite_cond_false]; exact h
    · rw [ite_cond_true]; exact hasBitGMP_setBitGMP_mono h
  dsimp only
  cases Nat.ble kL 1
  · rw [ite_cond_false]; exact hm1
  · rw [ite_cond_true]
    cases Nat.ble p_lo (Nat.add kL W) && Nat.blt (Nat.add kL W) p_hi
    · rw [ite_cond_false]; exact hm1
    · rw [ite_cond_true]; exact hasBitGMP_setBitGMP_mono hm1

private lemma addMaskLKey_self {W p_lo p_hi bsh kL maskL tL : ℕ}
    (htL : tL = kL ∨ (kL ≤ 1 ∧ tL = kL + W)) (hlo : p_lo ≤ tL) (hhi : tL < p_hi) :
    hasBitGMP (addMaskLKey W p_lo p_hi bsh kL maskL)
      (Nat.shiftRight (Nat.sub tL p_lo) bsh) = true := by
  unfold addMaskLKey; dsimp only
  rcases htL with rfl | ⟨hk1, rfl⟩
  · have hc1 : (Nat.ble p_lo tL && Nat.blt tL p_hi) = true := by
      rw [Bool.and_eq_true_iff]; exact ⟨Nat.ble_eq_true_of_le hlo, Nat.ble_eq_true_of_le hhi⟩
    rw [hc1, ite_cond_true]
    split_ifs
    · exact hasBitGMP_setBitGMP_mono (hasBitGMP_setBitGMP_self _ _)
    · exact hasBitGMP_setBitGMP_self _ _
    · exact hasBitGMP_setBitGMP_self _ _
  · have hk1_b : Nat.ble kL 1 = true := Nat.ble_eq_true_of_le hk1
    have hc2 : (Nat.ble p_lo (Nat.add kL W) && Nat.blt (Nat.add kL W) p_hi) = true := by
      rw [Bool.and_eq_true_iff, nat_add_eq]; exact ⟨Nat.ble_eq_true_of_le hlo, Nat.ble_eq_true_of_le hhi⟩
    rw [hk1_b, ite_cond_true, hc2, ite_cond_true, nat_add_eq]
    exact hasBitGMP_setBitGMP_self _ _

private lemma iter1_stepMaskL_mono (W maskW p_lo p_hi bsh ua_s : ℕ) :
    ∀ (n w maskL bit : ℕ), hasBitGMP maskL bit = true →
      hasBitGMP (iter1 (stepMaskL W maskW p_lo p_hi bsh ua_s) n (w, maskL)).2 bit = true
  | 0, _, _, _, h => h
  | n + 1, _, _, bit, h =>
    iter1_stepMaskL_mono W maskW p_lo p_hi bsh ua_s n _ _ bit (addMaskLKey_mono h)

private lemma iter1_stepMaskL_mem {width W maskW p_lo p_hi ua_s tL : ℕ} (bsh : ℕ)
    (hw33 : width ≤ 33) (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1) :
    ∀ (n i x w maskL : ℕ),
      i + n ≤ 16 → w = (x % 2 ^ 48) / 2 ^ i →
      ∀ (j : ℕ), j < n →
        (let keyL := (((x / 2 ^ (i + j)) % W + W - ua_s) % W)
         (tL = keyL ∨ (keyL ≤ 1 ∧ tL = keyL + W)) ∧ p_lo ≤ tL ∧ tL < p_hi) →
        hasBitGMP (iter1 (stepMaskL W maskW p_lo p_hi bsh ua_s) n (w, maskL)).2
          (Nat.shiftRight (Nat.sub tL p_lo) bsh) = true
  | 0, _, _, _, _, _, _, _, hj, _ => by omega
  | n + 1, i, x, w, maskL, hin, hw, j, hj, hkey => by
    dsimp only [iter1, stepMaskL]
    rcases (by omega : j = 0 ∨ 1 ≤ j) with rfl | hj1
    · have hkL : Nat.land (Nat.sub (Nat.add (Nat.land w maskW) W) ua_s) maskW =
          ((x / 2 ^ (i + 0)) % W + W - ua_s) % W := by
        rw [hw, w48_window_eq hw33 (by omega) hmaskW, ← hW, hmaskW, land_mask_eq_mod, ← hW,
          nat_sub_eq, nat_add_eq, Nat.add_zero]
      rw [hkL]
      exact iter1_stepMaskL_mono W maskW p_lo p_hi bsh ua_s n _ _ _
        (addMaskLKey_self hkey.1 hkey.2.1 hkey.2.2)
    · have hw' : Nat.shiftRight w 1 = (x % 2 ^ 48) / 2 ^ (i + 1) := by
        rw [nat_shr_eq, Nat.shiftRight_eq_div_pow, pow_one, hw, Nat.div_div_eq_div_mul, ← pow_succ]
      refine iter1_stepMaskL_mem bsh hw33 hW hmaskW n (i + 1) x _ _ (by omega) hw' (j - 1) (by omega) ?_
      simpa [show i + 1 + (j - 1) = i + j by omega] using hkey

private lemma iterMaskL16_mono (W maskW p_lo p_hi bsh ua_s : ℕ) :
    ∀ (chunks rem va_cur maskL bit : ℕ), hasBitGMP maskL bit = true →
      hasBitGMP (iterMaskL16 W maskW p_lo p_hi bsh ua_s chunks rem va_cur maskL) bit = true
  | 0, rem, va_cur, maskL, bit, h => by
    dsimp only [iterMaskL16]; rw [bindN_eq]
    have h1 := iter1_stepMaskL_mono W maskW p_lo p_hi bsh ua_s rem (Nat.land va_cur m48) maskL bit h
    rcases hr : iter1 (stepMaskL W maskW p_lo p_hi bsh ua_s) rem (Nat.land va_cur m48, maskL) with ⟨_, m2⟩
    rw [hr] at h1; exact h1
  | chunks + 1, rem, va_cur, maskL, bit, h => by
    dsimp only [iterMaskL16]; rw [bindN_eq, bindN_eq, step16_eq_iter1]
    have h1 := iter1_stepMaskL_mono W maskW p_lo p_hi bsh ua_s 16 (Nat.land va_cur m48) maskL bit h
    rcases hr : iter1 (stepMaskL W maskW p_lo p_hi bsh ua_s) 16 (Nat.land va_cur m48, maskL) with ⟨_, m2⟩
    rw [hr] at h1; dsimp only at h1 ⊢
    rw [bindN_eq]
    exact iterMaskL16_mono W maskW p_lo p_hi bsh ua_s chunks rem _ m2 bit h1

private lemma iterMaskL16_mem {width W maskW p_lo p_hi bsh ua_s tL : ℕ}
    (hw33 : width ≤ 33) (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1) :
    ∀ (chunks rem va_cur maskL k : ℕ),
      rem < 16 → k < 16 * chunks + rem →
      (let keyL := (((va_cur / 2 ^ k) % W + W - ua_s) % W)
       (tL = keyL ∨ (keyL ≤ 1 ∧ tL = keyL + W)) ∧ p_lo ≤ tL ∧ tL < p_hi) →
      hasBitGMP (iterMaskL16 W maskW p_lo p_hi bsh ua_s chunks rem va_cur maskL)
        (Nat.shiftRight (Nat.sub tL p_lo) bsh) = true
  | 0, rem, va_cur, maskL, k, hrem, hk, hkey => by
    dsimp only [iterMaskL16]; rw [bindN_eq]
    have h1 := iter1_stepMaskL_mem bsh hw33 hW hmaskW rem 0 va_cur (Nat.land va_cur m48) maskL (by omega)
      (by rw [land_m48_eq_mod, pow_zero, Nat.div_one]) k (by omega) (by simpa using hkey)
    rcases hr : iter1 (stepMaskL W maskW p_lo p_hi bsh ua_s) rem (Nat.land va_cur m48, maskL) with ⟨_, m2⟩
    rw [hr] at h1; exact h1
  | chunks + 1, rem, va_cur, maskL, k, hrem, hk, hkey => by
    dsimp only [iterMaskL16]; rw [bindN_eq, bindN_eq, step16_eq_iter1]
    by_cases hk16 : k < 16
    · have h1 := iter1_stepMaskL_mem bsh hw33 hW hmaskW 16 0 va_cur (Nat.land va_cur m48) maskL
        (le_refl 16) (by rw [land_m48_eq_mod, pow_zero, Nat.div_one]) k hk16 (by simpa using hkey)
      rcases hr : iter1 (stepMaskL W maskW p_lo p_hi bsh ua_s) 16 (Nat.land va_cur m48, maskL) with ⟨_, m2⟩
      rw [hr] at h1; dsimp only at h1 ⊢
      rw [bindN_eq]
      exact iterMaskL16_mono W maskW p_lo p_hi bsh ua_s chunks rem _ m2 _ h1
    · rcases hr : iter1 (stepMaskL W maskW p_lo p_hi bsh ua_s) 16 (Nat.land va_cur m48, maskL) with ⟨_, m2⟩
      dsimp only; rw [bindN_eq]
      refine iterMaskL16_mem hw33 hW hmaskW chunks rem (Nat.shiftRight va_cur 16) m2 (k - 16)
        hrem (by omega) ?_
      rw [nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
        show 16 + (k - 16) = k by omega]
      exact hkey

private lemma genMaskLOuter16_mono (N start W maskW L_lo L_cap : ℕ) (L_many : Bool)
    (p_lo p_hi bsh : ℕ) :
    ∀ (rows : List RowA) (maskL bit : ℕ), hasBitGMP maskL bit = true →
      hasBitGMP (genMaskLOuter16 N start W maskW L_lo L_cap L_many p_lo p_hi bsh rows maskL) bit = true
  | [], _, _, h => h
  | row :: rest, maskL, bit, h => by
    dsimp only [genMaskLOuter16]
    set l_hi := if L_many then Nat.sub (Nat.sub N 1) row.a
      else if Nat.ble L_cap (Nat.sub (Nat.sub N 1) row.a) then L_cap else Nat.sub (Nat.sub N 1) row.a
    cases Nat.blt l_hi L_lo
    · rw [ite_cond_false, bindN_eq, bindN_eq, bindN_eq, bindN_eq]
      exact genMaskLOuter16_mono N start W maskW L_lo L_cap L_many p_lo p_hi bsh rest _ bit
        (iterMaskL16_mono W maskW p_lo p_hi bsh _ _ _ _ maskL bit h)
    · rw [ite_cond_true]
      exact genMaskLOuter16_mono N start W maskW L_lo L_cap L_many p_lo p_hi bsh rest maskL bit h

private lemma genMaskLOuter16_mem {N start width W maskW L_lo L_cap : ℕ} {L_many : Bool}
    {p_lo p_hi bsh tL l : ℕ} {r : RowA}
    (hw33 : width ≤ 33) (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1)
    (hal_lt : r.a + l < N) (hL_in : InBucketRange L_lo L_cap L_many l)
    (hkey : let keyL := ((r.va / 2 ^ (start + l)) % W + W - (r.ua / 2 ^ start) % W) % W
      (tL = keyL ∨ (keyL ≤ 1 ∧ tL = keyL + W)) ∧ p_lo ≤ tL ∧ tL < p_hi) :
    ∀ (rows : List RowA) (maskL : ℕ), r ∈ rows →
      hasBitGMP (genMaskLOuter16 N start W maskW L_lo L_cap L_many p_lo p_hi bsh rows maskL)
        (Nat.shiftRight (Nat.sub tL p_lo) bsh) = true
  | [], _, hmem => by cases hmem
  | row :: rest, maskL, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hrest
    · dsimp only [genMaskLOuter16]
      set max_l := Nat.sub (Nat.sub N 1) r.a
      set l_hi := if L_many then max_l else if Nat.ble L_cap max_l then L_cap else max_l
      have hl_le_hi : l ≤ l_hi := by
        have hmax : l ≤ max_l := by dsimp only [max_l]; rw [nat_sub_eq, nat_sub_eq]; omega
        dsimp only [l_hi]
        rcases hL_in.2 with hmany | hcap
        · rw [hmany, ite_cond_true]; exact hmax
        · cases L_many
          · rw [ite_cond_false]
            cases Nat.ble L_cap max_l
            · rw [ite_cond_false]; exact hmax
            · rw [ite_cond_true]; exact hcap
          · rw [ite_cond_true]; exact hmax
      have hnot_blt : Nat.blt l_hi L_lo = false := by
        rw [Bool.eq_false_iff]; intro hh
        have := Nat.le_of_ble_eq_true hh; have := hL_in.1; omega
      rw [hnot_blt, ite_cond_false, bindN_eq, bindN_eq, bindN_eq, bindN_eq]
      apply genMaskLOuter16_mono
      set cnt := Nat.sub (Nat.add l_hi 1) L_lo
      obtain ⟨hcnt_eq, hcnt_rem⟩ := cnt_split_16 cnt
      have hua_s : Nat.land (Nat.shiftRight r.ua start) maskW = (r.ua / 2 ^ start) % W := by
        rw [hmaskW, land_mask_eq_mod, ← hW, nat_shr_eq, Nat.shiftRight_eq_div_pow]
      rw [hua_s]
      refine iterMaskL16_mem hw33 hW hmaskW _ _ _ maskL (l - L_lo) hcnt_rem
        (by rw [hcnt_eq]; dsimp only [cnt]; rw [nat_sub_eq, nat_add_eq]; have := hL_in.1; omega) ?_
      rw [nat_shr_eq, Nat.shiftRight_eq_div_pow, nat_add_eq, Nat.div_div_eq_div_mul, ← pow_add,
        show start + L_lo + (l - L_lo) = start + l by have := hL_in.1; omega]
      exact hkey
    · dsimp only [genMaskLOuter16]
      set l_hi := if L_many then Nat.sub (Nat.sub N 1) row.a
        else if Nat.ble L_cap (Nat.sub (Nat.sub N 1) row.a) then L_cap else Nat.sub (Nat.sub N 1) row.a
      cases Nat.blt l_hi L_lo
      · rw [ite_cond_false, bindN_eq, bindN_eq, bindN_eq, bindN_eq]
        exact genMaskLOuter16_mem hw33 hW hmaskW hal_lt hL_in hkey rest _ hrest
      · rw [ite_cond_true]
        exact genMaskLOuter16_mem hw33 hW hmaskW hal_lt hL_in hkey rest maskL hrest

/-! ### Pass 2 (`genFiltROuter16`) Soundness -/

private lemma testRHitAndSet_mono {p_lo p_hi bsh maskL tR maskR bit : ℕ}
    (h : hasBitGMP maskR bit = true) :
    hasBitGMP (testRHitAndSet p_lo p_hi bsh maskL tR maskR).2 bit = true := by
  unfold testRHitAndSet
  cases Nat.ble p_lo (Nat.add tR 2) && Nat.ble tR p_hi
  · rw [ite_cond_false]; exact h
  · rw [ite_cond_true]; dsimp only
    set b1 := Nat.shiftRight (Nat.sub (Nat.sub tR 1) p_lo) bsh
    set b2 := Nat.shiftRight (Nat.sub (Nat.add tR 2) p_lo) bsh
    cases hasBitGMP maskL b1 <;> cases hasBitGMP maskL b2
    · rw [Bool.false_or, ite_cond_false]; exact h
    · rw [Bool.false_or, ite_cond_true, ite_cond_false, ite_cond_true]
      exact hasBitGMP_setBitGMP_mono h
    · rw [Bool.true_or, ite_cond_true, ite_cond_true, ite_cond_false]
      exact hasBitGMP_setBitGMP_mono h
    · rw [Bool.true_or, ite_cond_true, ite_cond_true, ite_cond_true]
      exact hasBitGMP_setBitGMP_mono (hasBitGMP_setBitGMP_mono h)

private lemma testRHitAndSet_hit {p_lo p_hi bsh maskL tL tR maskR : ℕ}
    (hbsh : 2 ≤ bsh) (hlo : p_lo ≤ tL) (hhi : tL < p_hi)
    (hle1 : tR ≤ tL + 1) (hle2 : tL ≤ tR + 2)
    (hmaskL : hasBitGMP maskL (Nat.shiftRight (Nat.sub tL p_lo) bsh) = true) :
    (testRHitAndSet p_lo p_hi bsh maskL tR maskR).1 = true ∧
      hasBitGMP (testRHitAndSet p_lo p_hi bsh maskL tR maskR).2
        (Nat.shiftRight (Nat.sub tL p_lo) bsh) = true := by
  unfold testRHitAndSet
  have hin : (Nat.ble p_lo (Nat.add tR 2) && Nat.ble tR p_hi) = true := by
    rw [Bool.and_eq_true_iff, nat_add_eq]
    exact ⟨Nat.ble_eq_true_of_le (by omega), Nat.ble_eq_true_of_le (by omega)⟩
  rw [hin, ite_cond_true]
  dsimp only
  rcases bucket_hit_b1_or_b2 hbsh hlo hle1 hle2 with hb1 | hb2
  · rw [← hb1, hmaskL, Bool.true_or, ite_cond_true, ite_cond_true]
    refine ⟨rfl, ?_⟩
    split_ifs
    · exact hasBitGMP_setBitGMP_mono (hasBitGMP_setBitGMP_self _ _)
    · exact hasBitGMP_setBitGMP_self _ _
  · rw [← hb2, hmaskL, Bool.or_true, ite_cond_true, ite_cond_true]
    exact ⟨rfl, hasBitGMP_setBitGMP_self _ _⟩

private lemma stepFiltR_mono (twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN : ℕ)
    (st : StateR) :
    (∀ bit, hasBitGMP st.maskR bit = true →
      hasBitGMP (stepFiltR twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN st).maskR bit = true) ∧
    (∀ e ∈ st.acc, e ∈ (stepFiltR twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN st).acc) := by
  rcases st with ⟨d, us_cur, maskR, acc⟩
  dsimp only [stepFiltR]
  set kR := Nat.land (Nat.sub (Nat.add (Nat.land us_cur maskW) W) us_s) maskW
  have hm1 : ∀ bit, hasBitGMP maskR bit = true →
      hasBitGMP (testRHitAndSet p_lo p_hi bsh maskL kR maskR).2 bit = true :=
    fun _ h => testRHitAndSet_mono h
  rcases hr1 : testRHitAndSet p_lo p_hi bsh maskL kR maskR with ⟨h1, m1⟩
  have hm2 : ∀ bit, hasBitGMP m1 bit = true →
      hasBitGMP (if Nat.beq kR 0 then testRHitAndSet p_lo p_hi bsh maskL W m1 else (false, m1)).2 bit = true := by
    intro bit hb
    cases Nat.beq kR 0
    · rw [ite_cond_false]; exact hb
    · rw [ite_cond_true]; exact testRHitAndSet_mono hb
  rcases hr2 : (if Nat.beq kR 0 then testRHitAndSet p_lo p_hi bsh maskL W m1 else (false, m1)) with ⟨h2, m2⟩
  cases h1 || h2
  · rw [ite_cond_false]; exact ⟨fun _ h => h, fun _ h => h⟩
  · rw [ite_cond_true]
    refine ⟨fun bit hb => ?_, fun e he => ?_⟩
    · have t1 := hm1 bit hb; rw [hr1] at t1
      have t2 := hm2 bit t1; rw [hr2] at t2; exact t2
    · split_ifs <;> simp [he]

private lemma iter1_stepFiltR_mono (twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN : ℕ) :
    ∀ (n : ℕ) (st : StateR),
      (∀ bit, hasBitGMP st.maskR bit = true →
        hasBitGMP (iter1 (stepFiltR twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN) n st).maskR bit = true) ∧
      (∀ e ∈ st.acc, e ∈ (iter1 (stepFiltR twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN) n st).acc)
  | 0, _ => ⟨fun _ h => h, fun _ h => h⟩
  | n + 1, st => by
    dsimp only [iter1]
    obtain ⟨m1, a1⟩ := stepFiltR_mono twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN st
    obtain ⟨m2, a2⟩ := iter1_stepFiltR_mono twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN n _
    exact ⟨fun bit h => m2 bit (m1 bit h), fun e h => a2 e (a1 e h)⟩

private lemma iter1_stepFiltR_mem
    {N start width twoN maskN W maskW p_lo p_hi bsh maskL us us_s tL tR : ℕ} (s usN : ℕ)
    (hw33 : width ≤ 33) (hbsh : 2 ≤ bsh)
    (htwoN : twoN = 2 ^ N) (hmaskN : maskN = Nat.sub (Nat.shiftLeft 1 N) 1)
    (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1)
    (hlo : p_lo ≤ tL) (hhi : tL < p_hi) (hle1 : tR ≤ tL + 1) (hle2 : tL ≤ tR + 2)
    (hmaskL : hasBitGMP maskL (Nat.shiftRight (Nat.sub tL p_lo) bsh) = true) :
    ∀ (n i d_cur d_top w maskR : ℕ) (acc : List EntryR),
      i + n ≤ 16 → n ≤ d_cur + 1 →
      w = (((2 ^ d_top * us) / 2 ^ start) % 2 ^ 48) / 2 ^ i →
      d_cur + i = d_top →
      ∀ (j : ℕ), j < n →
        (let keyR := (((2 ^ (d_cur - j) * us) / 2 ^ start) % W + W - us_s) % W
         tR = keyR ∨ (keyR = 0 ∧ tR = W)) →
        let res := iter1 (stepFiltR twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN) n
          (StateR.mk d_cur w maskR acc)
        hasBitGMP res.maskR (Nat.shiftRight (Nat.sub tL p_lo) bsh) = true ∧
          ⟨tR, s, (usN + 2 ^ N - (2 ^ (d_cur - j) * usN) % 2 ^ N) % 2 ^ N⟩ ∈ res.acc
  | 0, _, _, _, _, _, _, _, _, _, _, _, hj, _ => by omega
  | n + 1, i, d_cur, d_top, w, maskR, acc, hin, hnd, hw, hdtop, j, hj, hkey => by
    dsimp only [iter1]
    rcases (by omega : j = 0 ∨ 1 ≤ j) with rfl | hj1
    · rw [Nat.sub_zero] at hkey ⊢
      obtain ⟨m_rest, a_rest⟩ :=
        iter1_stepFiltR_mono twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN n
          (stepFiltR twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN (StateR.mk d_cur w maskR acc))
      suffices hstep :
          let st1 := stepFiltR twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN (StateR.mk d_cur w maskR acc)
          hasBitGMP st1.maskR (Nat.shiftRight (Nat.sub tL p_lo) bsh) = true ∧
            ⟨tR, s, (usN + 2 ^ N - (2 ^ d_cur * usN) % 2 ^ N) % 2 ^ N⟩ ∈ st1.acc by
        exact ⟨m_rest _ hstep.1, a_rest _ hstep.2⟩
      dsimp only [stepFiltR]
      have hw_div : ((2 ^ d_top * us) / 2 ^ start) / 2 ^ i = (2 ^ d_cur * us) / 2 ^ start := by
        rw [Nat.div_div_eq_div_mul,
          show 2 ^ d_top * us = 2 ^ i * (2 ^ d_cur * us) by rw [← hdtop, pow_add]; ring,
          show 2 ^ start * 2 ^ i = 2 ^ i * 2 ^ start by ring,
          Nat.mul_div_mul_left _ _ (by positivity)]
      have hkR : Nat.land (Nat.sub (Nat.add (Nat.land w maskW) W) us_s) maskW =
          (((2 ^ d_cur * us) / 2 ^ start) % W + W - us_s) % W := by
        rw [hw, w48_window_eq hw33 (by omega) hmaskW, hw_div, ← hW, hmaskW, land_mask_eq_mod,
          ← hW, nat_sub_eq, nat_add_eq]
      set kR := Nat.land (Nat.sub (Nat.add (Nat.land w maskW) W) us_s) maskW
      have hdiff_eq : Nat.land (Nat.sub (Nat.add usN twoN) (Nat.land (Nat.shiftLeft usN d_cur) maskN)) maskN =
          (usN + 2 ^ N - (2 ^ d_cur * usN) % 2 ^ N) % 2 ^ N := by
        rw [hmaskN, land_mask_eq_mod, land_mask_eq_mod, htwoN, nat_sub_eq, nat_add_eq,
          nat_shl_eq, Nat.shiftLeft_eq, mul_comm]
      rw [← hkR] at hkey
      rcases hkey with htR_eq | ⟨hk0, htR_eq⟩
      · subst htR_eq
        obtain ⟨hh1, hm1⟩ := testRHitAndSet_hit hbsh hlo hhi hle1 hle2 hmaskL (tR := kR) (maskR := maskR)
        rcases hr1 : testRHitAndSet p_lo p_hi bsh maskL kR maskR with ⟨h1, m1⟩
        rw [hr1] at hh1 hm1; dsimp only at hh1 hm1; subst hh1
        have hm2_bit : hasBitGMP (if Nat.beq kR 0 then testRHitAndSet p_lo p_hi bsh maskL W m1 else (false, m1)).2
            (Nat.shiftRight (Nat.sub tL p_lo) bsh) = true := by
          cases Nat.beq kR 0
          · rw [ite_cond_false]; exact hm1
          · rw [ite_cond_true]; exact testRHitAndSet_mono hm1
        rcases hr2 : (if Nat.beq kR 0 then testRHitAndSet p_lo p_hi bsh maskL W m1 else (false, m1)) with ⟨h2, m2⟩
        rw [hr2] at hm2_bit; dsimp only at hm2_bit ⊢
        rw [Bool.true_or, ite_cond_true]
        refine ⟨hm2_bit, ?_⟩
        dsimp only
        rw [ite_cond_true, hdiff_eq, mkEntryR_eq']
        cases h2 <;> simp
      · subst tR
        rcases hr1 : testRHitAndSet p_lo p_hi bsh maskL kR maskR with ⟨h1, m1⟩
        have hbeq0 : Nat.beq kR 0 = true := by rw [hk0]; rfl
        dsimp only
        rw [hbeq0, ite_cond_true]
        obtain ⟨hh2, hm2⟩ := testRHitAndSet_hit hbsh hlo hhi hle1 hle2 hmaskL (tR := W) (maskR := m1)
        rcases hr2 : testRHitAndSet p_lo p_hi bsh maskL W m1 with ⟨h2, m2⟩
        rw [hr2] at hh2 hm2; dsimp only at hh2 hm2 ⊢; subst hh2
        rw [Bool.or_true, ite_cond_true]
        refine ⟨hm2, ?_⟩
        dsimp only
        rw [ite_cond_true, hdiff_eq, mkEntryR_eq']
        exact List.mem_cons_self
    · set st1 := stepFiltR twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN (StateR.mk d_cur w maskR acc)
      have hst1_d : st1.d = d_cur - 1 := by
        dsimp only [st1, stepFiltR]
        rcases testRHitAndSet p_lo p_hi bsh maskL _ maskR with ⟨h1, m1⟩
        rcases (if Nat.beq _ 0 then testRHitAndSet p_lo p_hi bsh maskL W m1 else (false, m1)) with ⟨h2, m2⟩
        cases h1 || h2 <;> rfl
      have hst1_us : st1.us_cur = (((2 ^ d_top * us) / 2 ^ start) % 2 ^ 48) / 2 ^ (i + 1) := by
        have : st1.us_cur = Nat.shiftRight w 1 := by
          dsimp only [st1, stepFiltR]
          rcases testRHitAndSet p_lo p_hi bsh maskL _ maskR with ⟨h1, m1⟩
          rcases (if Nat.beq _ 0 then testRHitAndSet p_lo p_hi bsh maskL W m1 else (false, m1)) with ⟨h2, m2⟩
          cases h1 || h2 <;> rfl
        rw [this, nat_shr_eq, Nat.shiftRight_eq_div_pow, pow_one, hw, Nat.div_div_eq_div_mul, ← pow_succ]
      have hst1_eq : st1 = StateR.mk (d_cur - 1) st1.us_cur st1.maskR st1.acc := by
        rcases st1 with ⟨sd, su, sm, sa⟩
        dsimp only at hst1_d ⊢
        subst hst1_d; rfl
      obtain ⟨su, sm, sa, hst1_eq', hsu⟩ :
          ∃ su sm sa, st1 = StateR.mk (d_cur - 1) su sm sa ∧
            su = (((2 ^ d_top * us) / 2 ^ start) % 2 ^ 48) / 2 ^ (i + 1) :=
        ⟨st1.us_cur, st1.maskR, st1.acc, hst1_eq, hst1_us⟩
      rw [hst1_eq']
      simpa [show d_cur - 1 - (j - 1) = d_cur - j by omega] using
        iter1_stepFiltR_mem s usN hw33 hbsh htwoN hmaskN hW hmaskW hlo hhi hle1 hle2 hmaskL
          n (i + 1) (d_cur - 1) d_top su sm sa
          (by omega) (by omega) hsu (by omega) (j - 1) (by omega)
          (by simpa [show d_cur - 1 - (j - 1) = d_cur - j by omega] using hkey)

private lemma iterFiltR16_mono (twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN : ℕ) :
    ∀ (chunks rem d us_cur maskR : ℕ) (acc : List EntryR),
      let res := iterFiltR16 twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN chunks rem d us_cur maskR acc
      (∀ bit, hasBitGMP maskR bit = true → hasBitGMP res.1 bit = true) ∧
      (∀ e ∈ acc, e ∈ res.2)
  | 0, rem, d, us_cur, maskR, acc => by
    dsimp only [iterFiltR16]; rw [bindStrict_eq]
    obtain ⟨m1, a1⟩ := iter1_stepFiltR_mono twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN rem
      (StateR.mk d (Nat.land us_cur m48) maskR acc)
    rcases hr : iter1 (stepFiltR twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN) rem
      (StateR.mk d (Nat.land us_cur m48) maskR acc) with ⟨_, _, m2, acc2⟩
    rw [hr] at m1 a1; exact ⟨m1, a1⟩
  | chunks + 1, rem, d, us_cur, maskR, acc => by
    dsimp only [iterFiltR16]; rw [bindStrict_eq, bindStrict_eq, bindStrict_eq, step16_eq_iter1]
    obtain ⟨m1, a1⟩ := iter1_stepFiltR_mono twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN 16
      (StateR.mk d (Nat.land us_cur m48) maskR acc)
    rcases hr : iter1 (stepFiltR twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN) 16
      (StateR.mk d (Nat.land us_cur m48) maskR acc) with ⟨_, _, m2, acc2⟩
    rw [hr] at m1 a1; dsimp only at m1 a1 ⊢
    rw [bindStrict_eq]
    obtain ⟨m3, a3⟩ := iterFiltR16_mono twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN
      chunks rem (Nat.sub d 16) (Nat.shiftRight us_cur 16) m2 acc2
    exact ⟨fun bit h => m3 bit (m1 bit h), fun e h => a3 e (a1 e h)⟩

private lemma iterFiltR16_mem
    {N start width twoN maskN W maskW p_lo p_hi bsh maskL us us_s tL tR : ℕ} (s usN : ℕ)
    (hw33 : width ≤ 33) (hbsh : 2 ≤ bsh)
    (htwoN : twoN = 2 ^ N) (hmaskN : maskN = Nat.sub (Nat.shiftLeft 1 N) 1)
    (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1)
    (hlo : p_lo ≤ tL) (hhi : tL < p_hi) (hle1 : tR ≤ tL + 1) (hle2 : tL ≤ tR + 2)
    (hmaskL : hasBitGMP maskL (Nat.shiftRight (Nat.sub tL p_lo) bsh) = true) :
    ∀ (chunks rem d_cur us_cur maskR : ℕ) (acc : List EntryR) (k : ℕ),
      rem < 16 → 16 * chunks + rem ≤ d_cur + 1 → k < 16 * chunks + rem →
      us_cur = (2 ^ d_cur * us) / 2 ^ start →
      (let keyR := (((2 ^ (d_cur - k) * us) / 2 ^ start) % W + W - us_s) % W
       tR = keyR ∨ (keyR = 0 ∧ tR = W)) →
      let res := iterFiltR16 twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN
        chunks rem d_cur us_cur maskR acc
      hasBitGMP res.1 (Nat.shiftRight (Nat.sub tL p_lo) bsh) = true ∧
        ⟨tR, s, (usN + 2 ^ N - (2 ^ (d_cur - k) * usN) % 2 ^ N) % 2 ^ N⟩ ∈ res.2
  | 0, rem, d_cur, us_cur, maskR, acc, k, hrem, hd, hk, hus, hkey => by
    dsimp only [iterFiltR16]; rw [bindStrict_eq]
    have h1 := iter1_stepFiltR_mem s usN hw33 hbsh htwoN hmaskN hW hmaskW hlo hhi hle1 hle2 hmaskL
      rem 0 d_cur d_cur (Nat.land us_cur m48) maskR acc (by omega) (by omega)
      (by rw [land_m48_eq_mod, hus, pow_zero, Nat.div_one]) (Nat.add_zero d_cur) k (by omega) hkey
    rcases hr : iter1 (stepFiltR twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN) rem
      (StateR.mk d_cur (Nat.land us_cur m48) maskR acc) with ⟨_, _, m2, acc2⟩
    rw [hr] at h1; exact h1
  | chunks + 1, rem, d_cur, us_cur, maskR, acc, k, hrem, hd, hk, hus, hkey => by
    dsimp only [iterFiltR16]; rw [bindStrict_eq, bindStrict_eq, bindStrict_eq, step16_eq_iter1]
    by_cases hk16 : k < 16
    · have h1 := iter1_stepFiltR_mem s usN hw33 hbsh htwoN hmaskN hW hmaskW hlo hhi hle1 hle2 hmaskL
        16 0 d_cur d_cur (Nat.land us_cur m48) maskR acc (le_refl 16) (by omega)
        (by rw [land_m48_eq_mod, hus, pow_zero, Nat.div_one]) (Nat.add_zero d_cur) k hk16 hkey
      rcases hr : iter1 (stepFiltR twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN) 16
        (StateR.mk d_cur (Nat.land us_cur m48) maskR acc) with ⟨_, _, m2, acc2⟩
      rw [hr] at h1; dsimp only at h1 ⊢
      rw [bindStrict_eq]
      obtain ⟨m_rest, a_rest⟩ := iterFiltR16_mono twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN
        chunks rem (Nat.sub d_cur 16) (Nat.shiftRight us_cur 16) m2 acc2
      exact ⟨m_rest _ h1.1, a_rest _ h1.2⟩
    · rcases hr : iter1 (stepFiltR twoN maskN W maskW p_lo p_hi bsh maskL s us_s usN) 16
        (StateR.mk d_cur (Nat.land us_cur m48) maskR acc) with ⟨_, _, m2, acc2⟩
      dsimp only; rw [bindStrict_eq]
      have hus_next : Nat.shiftRight us_cur 16 = (2 ^ Nat.sub d_cur 16 * us) / 2 ^ start := by
        rw [nat_shr_eq, Nat.shiftRight_eq_div_pow, hus, Nat.div_div_eq_div_mul, nat_sub_eq,
          show 2 ^ d_cur * us = 2 ^ 16 * (2 ^ (d_cur - 16) * us) by
            (conv_lhs => rw [show d_cur = (d_cur - 16) + 16 by omega, pow_add]); ring,
          show 2 ^ start * 2 ^ 16 = 2 ^ 16 * 2 ^ start by ring,
          Nat.mul_div_mul_left _ _ (by positivity)]
      simpa [nat_sub_eq, show d_cur - 16 - (k - 16) = d_cur - k by omega] using
        iterFiltR16_mem s usN hw33 hbsh htwoN hmaskN hW hmaskW hlo hhi hle1 hle2 hmaskL
          chunks rem (Nat.sub d_cur 16) (Nat.shiftRight us_cur 16) m2 acc2 (k - 16)
          hrem (by rw [nat_sub_eq]; omega) (by omega) hus_next
          (by simpa [nat_sub_eq, show d_cur - 16 - (k - 16) = d_cur - k by omega] using hkey)

private lemma genFiltROuter16_mono (N t twoN maskN start W maskW D_lo D_cap : ℕ) (D_many : Bool)
    (p_lo p_hi bsh maskL : ℕ) :
    ∀ (rows : List RowS) (maskR : ℕ) (acc : List EntryR),
      let res := genFiltROuter16 N t twoN maskN start W maskW D_lo D_cap D_many p_lo p_hi bsh maskL rows maskR acc
      (∀ bit, hasBitGMP maskR bit = true → hasBitGMP res.1 bit = true) ∧
      (∀ e ∈ acc, e ∈ res.2)
  | [], _, _ => ⟨fun _ h => h, fun _ h => h⟩
  | row :: rest, maskR, acc => by
    dsimp only [genFiltROuter16]
    set d_hi := if D_many then
        let bound := Nat.sub (Nat.add (Nat.add N D_lo) t) row.s
        if Nat.ble D_lo bound then bound else D_lo
      else D_cap
    cases Nat.blt d_hi D_lo
    · rw [ite_cond_false, bindStrict_eq, bindStrict_eq, bindStrict_eq]
      set us_s := Nat.land (Nat.shiftRight row.us start) maskW
      set us_top := Nat.shiftRight (Nat.shiftLeft row.us d_hi) start
      set cnt := Nat.sub (Nat.add d_hi 1) D_lo
      obtain ⟨m1, a1⟩ := iterFiltR16_mono twoN maskN W maskW p_lo p_hi bsh maskL row.s us_s row.usN
        (Nat.shiftRight cnt 4) (Nat.land cnt 15) d_hi us_top maskR acc
      rcases hr : iterFiltR16 twoN maskN W maskW p_lo p_hi bsh maskL row.s us_s row.usN
        (Nat.shiftRight cnt 4) (Nat.land cnt 15) d_hi us_top maskR acc with ⟨maskR', acc'⟩
      rw [hr] at m1 a1; dsimp only at m1 a1 ⊢
      rw [bindStrict_eq]
      obtain ⟨m2, a2⟩ := genFiltROuter16_mono N t twoN maskN start W maskW D_lo D_cap D_many
        p_lo p_hi bsh maskL rest maskR' acc'
      exact ⟨fun bit h => m2 bit (m1 bit h), fun e h => a2 e (a1 e h)⟩
    · rw [ite_cond_true]
      exact genFiltROuter16_mono N t twoN maskN start W maskW D_lo D_cap D_many
        p_lo p_hi bsh maskL rest maskR acc

private lemma genFiltROuter16_mem
    {N P t start width twoN maskN W maskW D_lo D_cap : ℕ} {D_many : Bool}
    {p_lo p_hi bsh maskL tL tR d c_s : ℕ} {r : RowS}
    (hw33 : width ≤ 33) (hbsh : 2 ≤ bsh)
    (htwoN : twoN = 2 ^ N) (hmaskN : maskN = Nat.sub (Nat.shiftLeft 1 N) 1)
    (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1)
    (hSW_eq : start + width = N + D_lo + t)
    (hSW_le_P : start + width ≤ P) (hN_le_SW : N ≤ start + width)
    (hus_def : r.us = (2 ^ r.s * c_s) % 2 ^ P) (husN_def : r.usN = r.us % 2 ^ N)
    (hD_in : InBucketRange D_lo D_cap D_many d)
    (hlo : p_lo ≤ tL) (hhi : tL < p_hi) (hle1 : tR ≤ tL + 1) (hle2 : tL ≤ tR + 2)
    (hmaskL : hasBitGMP maskL (Nat.shiftRight (Nat.sub tL p_lo) bsh) = true)
    (hkey : let keyR := (((2 ^ d * r.us) / 2 ^ start) % W + W - (r.us / 2 ^ start) % W) % W
      tR = keyR ∨ (keyR = 0 ∧ tR = W)) :
    ∀ (rows : List RowS) (maskR : ℕ) (acc : List EntryR), r ∈ rows →
      let res := genFiltROuter16 N t twoN maskN start W maskW D_lo D_cap D_many
        p_lo p_hi bsh maskL rows maskR acc
      hasBitGMP res.1 (Nat.shiftRight (Nat.sub tL p_lo) bsh) = true ∧
        ⟨tR, r.s, (r.usN + 2 ^ N - (2 ^ d * r.usN) % 2 ^ N) % 2 ^ N⟩ ∈ res.2
  | [], _, _, hmem => by cases hmem
  | row :: rest, maskR, acc, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hrest
    · dsimp only [genFiltROuter16]
      set d_hi := if D_many then
          let bound := Nat.sub (Nat.add (Nat.add N D_lo) t) r.s
          if Nat.ble D_lo bound then bound else D_lo
        else D_cap
      set d_eff := min d d_hi
      have hd_hi_ge : D_lo ≤ d_hi := by
        dsimp only [d_hi]
        rcases hD_in.2 with hmany | hcap
        · rw [hmany, ite_cond_true]
          cases hble : Nat.ble D_lo (Nat.sub (Nat.add (Nat.add N D_lo) t) r.s)
          · rw [ite_cond_false]
          · rw [ite_cond_true]; exact Nat.le_of_ble_eq_true hble
        · cases D_many
          · rw [ite_cond_false]; exact Nat.le_trans hD_in.1 hcap
          · rw [ite_cond_true]
            cases hble : Nat.ble D_lo (Nat.sub (Nat.add (Nat.add N D_lo) t) r.s)
            · rw [ite_cond_false]
            · rw [ite_cond_true]; exact Nat.le_of_ble_eq_true hble
      have hdeff_lo : D_lo ≤ d_eff := le_min hD_in.1 hd_hi_ge
      have hdeff_hi : d_eff ≤ d_hi := min_le_right d d_hi
      have hnot_blt : Nat.blt d_hi D_lo = false := by
        rw [Bool.eq_false_iff]; intro hh; have := Nat.le_of_ble_eq_true hh; omega
      have hdiv_eq : ((2 ^ d_eff * r.us) / 2 ^ start) % W = ((2 ^ d * r.us) / 2 ^ start) % W ∧
          (2 ^ d_eff * r.usN) % 2 ^ N = (2 ^ d * r.usN) % 2 ^ N := by
        by_cases hle : d ≤ d_hi
        · rw [show d_eff = d from min_eq_left hle]; exact ⟨rfl, rfl⟩
        · have hmany : D_many = true := by
            rcases hD_in.2 with hm | hcap
            · exact hm
            · dsimp only [d_hi] at hle; cases hDm : D_many <;> [ (rw [hDm, ite_cond_false] at hle; omega); rfl ]
          have hd_hi_bound : N + D_lo + t ≤ r.s + d_hi := by
            dsimp only [d_hi]; rw [hmany, ite_cond_true]
            set bound := Nat.sub (Nat.add (Nat.add N D_lo) t) r.s
            have hb_eq : bound = N + D_lo + t - r.s := by
              dsimp only [bound]; rw [nat_sub_eq, nat_add_eq, nat_add_eq]
            cases hble : Nat.ble D_lo bound
            · rw [ite_cond_false]
              have : ¬ D_lo ≤ bound := fun hh => by rw [Nat.ble_eq_true_of_le hh] at hble; cases hble
              omega
            · rw [ite_cond_true]; have := Nat.le_of_ble_eq_true hble; omega
          have hz_sw : ∀ x, start + width ≤ r.s + x → (2 ^ x * r.us) % 2 ^ (start + width) = 0 := by
            intro x hx; rw [hus_def]; exact two_pow_mul_inv_mod_zero hSW_le_P (by omega)
          have h1 : ((2 ^ d_eff * r.us) / 2 ^ start) % W = 0 := by
            rw [div_mod_eq_mod_mul_div _ (2 ^ start) W (by positivity) (by rw [hW]; positivity),
              hW, ← pow_add, hz_sw d_eff (by have : d_eff = d_hi := min_eq_right (by omega); omega), Nat.zero_div]
          have h2 : ((2 ^ d * r.us) / 2 ^ start) % W = 0 := by
            rw [div_mod_eq_mod_mul_div _ (2 ^ start) W (by positivity) (by rw [hW]; positivity),
              hW, ← pow_add, hz_sw d (by omega), Nat.zero_div]
          have hz_N : ∀ x, start + width ≤ r.s + x → (2 ^ x * r.usN) % 2 ^ N = 0 := by
            intro x hx; rw [husN_def, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hus_def]
            exact two_pow_mul_inv_mod_zero (Nat.le_trans hN_le_SW hSW_le_P) (by omega)
          rw [h1, h2, hz_N d_eff (by have : d_eff = d_hi := min_eq_right (by omega); omega), hz_N d (by omega)]
          exact ⟨rfl, rfl⟩
      rw [hnot_blt, ite_cond_false, bindStrict_eq, bindStrict_eq, bindStrict_eq, ← hdiv_eq.2]
      set cnt := Nat.sub (Nat.add d_hi 1) D_lo
      obtain ⟨hcnt_eq, hcnt_rem⟩ := cnt_split_16 cnt
      have hus_s : Nat.land (Nat.shiftRight r.us start) maskW = (r.us / 2 ^ start) % W := by
        rw [hmaskW, land_mask_eq_mod, ← hW, nat_shr_eq, Nat.shiftRight_eq_div_pow]
      have hus_top : Nat.shiftRight (Nat.shiftLeft r.us d_hi) start = (2 ^ d_hi * r.us) / 2 ^ start := by
        rw [nat_shr_eq, Nat.shiftRight_eq_div_pow, nat_shl_eq, Nat.shiftLeft_eq, mul_comm]
      have h1 := iterFiltR16_mem (us_s := Nat.land (Nat.shiftRight r.us start) maskW)
        r.s r.usN hw33 hbsh htwoN hmaskN hW hmaskW hlo hhi hle1 hle2 hmaskL
        (Nat.shiftRight cnt 4) (Nat.land cnt 15) d_hi
        (Nat.shiftRight (Nat.shiftLeft r.us d_hi) start) maskR acc (d_hi - d_eff)
        hcnt_rem (by rw [hcnt_eq]; dsimp only [cnt]; rw [nat_sub_eq, nat_add_eq]; omega)
        (by rw [hcnt_eq]; dsimp only [cnt]; rw [nat_sub_eq, nat_add_eq]; omega)
        hus_top (by dsimp only at hkey ⊢; rw [hus_s, show d_hi - (d_hi - d_eff) = d_eff by omega]; rwa [hdiv_eq.1])
      rcases hr : iterFiltR16 twoN maskN W maskW p_lo p_hi bsh maskL r.s
        (Nat.land (Nat.shiftRight r.us start) maskW) r.usN
        (Nat.shiftRight cnt 4) (Nat.land cnt 15) d_hi
        (Nat.shiftRight (Nat.shiftLeft r.us d_hi) start) maskR acc with ⟨maskR', acc'⟩
      rw [hr] at h1; dsimp only at h1 ⊢
      rw [bindStrict_eq]
      obtain ⟨m_rest, a_rest⟩ := genFiltROuter16_mono N t twoN maskN start W maskW D_lo D_cap D_many
        p_lo p_hi bsh maskL rest maskR' acc'
      rw [show d_hi - (d_hi - d_eff) = d_eff by omega] at h1
      exact ⟨m_rest _ h1.1, a_rest _ h1.2⟩
    · dsimp only [genFiltROuter16]
      set d_hi := if D_many then
          let bound := Nat.sub (Nat.add (Nat.add N D_lo) t) row.s
          if Nat.ble D_lo bound then bound else D_lo
        else D_cap
      cases Nat.blt d_hi D_lo
      · rw [ite_cond_false, bindStrict_eq, bindStrict_eq, bindStrict_eq]
        rcases iterFiltR16 twoN maskN W maskW p_lo p_hi bsh maskL row.s _ row.usN
          _ _ d_hi _ maskR acc with ⟨maskR', acc'⟩
        rw [bindStrict_eq]
        exact genFiltROuter16_mem hw33 hbsh htwoN hmaskN hW hmaskW hSW_eq hSW_le_P hN_le_SW
          hus_def husN_def hD_in hlo hhi hle1 hle2 hmaskL hkey rest maskR' acc' hrest
      · rw [ite_cond_true]
        exact genFiltROuter16_mem hw33 hbsh htwoN hmaskN hW hmaskW hSW_eq hSW_le_P hN_le_SW
          hus_def husN_def hD_in hlo hhi hle1 hle2 hmaskL hkey rest maskR acc hrest

/-! ### Pass 3 (`genFiltLOuter16`) Soundness -/

private lemma pushFiltL_mono (W p_lo p_hi bsh maskR kL a l vaN uaN : ℕ) (acc : List EntryL)
    {e : EntryL} (h : e ∈ acc) : e ∈ pushFiltL W p_lo p_hi bsh maskR kL a l vaN uaN acc := by
  unfold pushFiltL; dsimp only; split_ifs <;> simp [h]

private lemma pushFiltL_self {W p_lo p_hi bsh maskR kL a l vaN uaN tL : ℕ} (acc : List EntryL)
    (htL : tL = kL ∨ (kL ≤ 1 ∧ tL = kL + W)) (hlo : p_lo ≤ tL) (hhi : tL < p_hi)
    (hmaskR : hasBitGMP maskR (Nat.shiftRight (Nat.sub tL p_lo) bsh) = true) :
    ⟨tL, a, l, vaN, uaN⟩ ∈ pushFiltL W p_lo p_hi bsh maskR kL a l vaN uaN acc := by
  unfold pushFiltL; dsimp only
  rcases htL with rfl | ⟨hk1, rfl⟩
  · have hc1 : (Nat.ble p_lo tL && Nat.blt tL p_hi &&
        hasBitGMP maskR (Nat.shiftRight (Nat.sub tL p_lo) bsh)) = true := by
      rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff]
      exact ⟨⟨Nat.ble_eq_true_of_le hlo, Nat.ble_eq_true_of_le hhi⟩, hmaskR⟩
    rw [hc1, ite_cond_true]; split_ifs <;> simp
  · have hk1_b : Nat.ble kL 1 = true := Nat.ble_eq_true_of_le hk1
    have hc2 : (Nat.ble p_lo (Nat.add kL W) && Nat.blt (Nat.add kL W) p_hi &&
        hasBitGMP maskR (Nat.shiftRight (Nat.sub (Nat.add kL W) p_lo) bsh)) = true := by
      rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, nat_add_eq]
      exact ⟨⟨Nat.ble_eq_true_of_le hlo, Nat.ble_eq_true_of_le hhi⟩, hmaskR⟩
    rw [hk1_b, ite_cond_true, hc2, ite_cond_true, nat_add_eq, mkEntryL_eq']
    exact List.mem_cons_self

private lemma iter1_stepFiltL_mono (W maskW p_lo p_hi bsh maskR a ua_s vaN uaN : ℕ) :
    ∀ (n : ℕ) (st : StateL) {e : EntryL}, e ∈ st.acc →
      e ∈ (iter1 (stepFiltL W maskW p_lo p_hi bsh maskR a ua_s vaN uaN) n st).acc
  | 0, _, _, h => h
  | n + 1, ⟨_, _, acc⟩, _, h =>
    iter1_stepFiltL_mono W maskW p_lo p_hi bsh maskR a ua_s vaN uaN n _
      (pushFiltL_mono _ _ _ _ _ _ _ _ _ _ acc h)

private lemma iter1_stepFiltL_mem {width W maskW p_lo p_hi bsh maskR ua_s tL : ℕ}
    (a vaN uaN : ℕ)
    (hw33 : width ≤ 33) (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1)
    (hmaskR : hasBitGMP maskR (Nat.shiftRight (Nat.sub tL p_lo) bsh) = true) :
    ∀ (n i l_cur x w : ℕ) (acc : List EntryL),
      i + n ≤ 16 → w = (x % 2 ^ 48) / 2 ^ i →
      ∀ (j : ℕ), j < n →
        (let keyL := (((x / 2 ^ (i + j)) % W + W - ua_s) % W)
         (tL = keyL ∨ (keyL ≤ 1 ∧ tL = keyL + W)) ∧ p_lo ≤ tL ∧ tL < p_hi) →
        ⟨tL, a, l_cur + j, vaN, uaN⟩ ∈
          (iter1 (stepFiltL W maskW p_lo p_hi bsh maskR a ua_s vaN uaN) n (StateL.mk l_cur w acc)).acc
  | 0, _, _, _, _, _, _, _, _, hj, _ => by omega
  | n + 1, i, l_cur, x, w, acc, hin, hw, j, hj, hkey => by
    dsimp only [iter1, stepFiltL]
    rcases (by omega : j = 0 ∨ 1 ≤ j) with rfl | hj1
    · rw [Nat.add_zero]
      have hkL : Nat.land (Nat.sub (Nat.add (Nat.land w maskW) W) ua_s) maskW =
          ((x / 2 ^ (i + 0)) % W + W - ua_s) % W := by
        rw [hw, w48_window_eq hw33 (by omega) hmaskW, ← hW, hmaskW, land_mask_eq_mod, ← hW,
          nat_sub_eq, nat_add_eq, Nat.add_zero]
      rw [hkL]
      exact iter1_stepFiltL_mono W maskW p_lo p_hi bsh maskR a ua_s vaN uaN n _
        (pushFiltL_self acc hkey.1 hkey.2.1 hkey.2.2 hmaskR)
    · have hw' : Nat.shiftRight w 1 = (x % 2 ^ 48) / 2 ^ (i + 1) := by
        rw [nat_shr_eq, Nat.shiftRight_eq_div_pow, pow_one, hw, Nat.div_div_eq_div_mul, ← pow_succ]
      simpa [nat_add_eq, show l_cur + 1 + (j - 1) = l_cur + j by omega] using
        iter1_stepFiltL_mem a vaN uaN hw33 hW hmaskW hmaskR n (i + 1) (Nat.add l_cur 1) x _ _
          (by omega) hw' (j - 1) (by omega)
          (by simpa [show i + 1 + (j - 1) = i + j by omega] using hkey)

private lemma iterFiltL16_mono (W maskW p_lo p_hi bsh maskR a ua_s vaN uaN : ℕ) :
    ∀ (chunks rem l va_cur : ℕ) (acc : List EntryL) {e : EntryL}, e ∈ acc →
      e ∈ iterFiltL16 W maskW p_lo p_hi bsh maskR a ua_s vaN uaN chunks rem l va_cur acc
  | 0, rem, l, va_cur, acc, _, h => by
    dsimp only [iterFiltL16]; rw [bindStrict_eq]
    have h1 := iter1_stepFiltL_mono W maskW p_lo p_hi bsh maskR a ua_s vaN uaN rem
      (StateL.mk l (Nat.land va_cur m48) acc) h
    rcases hr : iter1 (stepFiltL W maskW p_lo p_hi bsh maskR a ua_s vaN uaN) rem
      (StateL.mk l (Nat.land va_cur m48) acc) with ⟨_, _, acc2⟩
    rw [hr] at h1; exact h1
  | chunks + 1, rem, l, va_cur, acc, _, h => by
    dsimp only [iterFiltL16]; rw [bindStrict_eq, bindStrict_eq, bindStrict_eq, step16_eq_iter1]
    have h1 := iter1_stepFiltL_mono W maskW p_lo p_hi bsh maskR a ua_s vaN uaN 16
      (StateL.mk l (Nat.land va_cur m48) acc) h
    rcases hr : iter1 (stepFiltL W maskW p_lo p_hi bsh maskR a ua_s vaN uaN) 16
      (StateL.mk l (Nat.land va_cur m48) acc) with ⟨_, _, acc2⟩
    rw [hr] at h1; dsimp only at h1 ⊢
    exact iterFiltL16_mono W maskW p_lo p_hi bsh maskR a ua_s vaN uaN chunks rem _ _ acc2 h1

private lemma iterFiltL16_mem {width W maskW p_lo p_hi bsh maskR ua_s tL : ℕ}
    (a vaN uaN : ℕ)
    (hw33 : width ≤ 33) (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1)
    (hmaskR : hasBitGMP maskR (Nat.shiftRight (Nat.sub tL p_lo) bsh) = true) :
    ∀ (chunks rem l_cur va_cur : ℕ) (acc : List EntryL) (k : ℕ),
      rem < 16 → k < 16 * chunks + rem →
      (let keyL := (((va_cur / 2 ^ k) % W + W - ua_s) % W)
       (tL = keyL ∨ (keyL ≤ 1 ∧ tL = keyL + W)) ∧ p_lo ≤ tL ∧ tL < p_hi) →
      ⟨tL, a, l_cur + k, vaN, uaN⟩ ∈
        iterFiltL16 W maskW p_lo p_hi bsh maskR a ua_s vaN uaN chunks rem l_cur va_cur acc
  | 0, rem, l_cur, va_cur, acc, k, hrem, hk, hkey => by
    dsimp only [iterFiltL16]; rw [bindStrict_eq]
    have h1 := iter1_stepFiltL_mem a vaN uaN hw33 hW hmaskW hmaskR rem 0 l_cur va_cur
      (Nat.land va_cur m48) acc (by omega)
      (by rw [land_m48_eq_mod, pow_zero, Nat.div_one]) k (by omega) (by simpa using hkey)
    rcases hr : iter1 (stepFiltL W maskW p_lo p_hi bsh maskR a ua_s vaN uaN) rem
      (StateL.mk l_cur (Nat.land va_cur m48) acc) with ⟨_, _, acc2⟩
    rw [hr] at h1; exact h1
  | chunks + 1, rem, l_cur, va_cur, acc, k, hrem, hk, hkey => by
    dsimp only [iterFiltL16]; rw [bindStrict_eq, bindStrict_eq, bindStrict_eq, step16_eq_iter1]
    by_cases hk16 : k < 16
    · have h1 := iter1_stepFiltL_mem a vaN uaN hw33 hW hmaskW hmaskR 16 0 l_cur va_cur
        (Nat.land va_cur m48) acc (le_refl 16)
        (by rw [land_m48_eq_mod, pow_zero, Nat.div_one]) k hk16 (by simpa using hkey)
      rcases hr : iter1 (stepFiltL W maskW p_lo p_hi bsh maskR a ua_s vaN uaN) 16
        (StateL.mk l_cur (Nat.land va_cur m48) acc) with ⟨_, _, acc2⟩
      rw [hr] at h1; dsimp only at h1 ⊢
      exact iterFiltL16_mono W maskW p_lo p_hi bsh maskR a ua_s vaN uaN chunks rem _ _ acc2 h1
    · rcases hr : iter1 (stepFiltL W maskW p_lo p_hi bsh maskR a ua_s vaN uaN) 16
        (StateL.mk l_cur (Nat.land va_cur m48) acc) with ⟨_, _, acc2⟩
      dsimp only
      simpa [nat_add_eq, show l_cur + 16 + (k - 16) = l_cur + k by omega] using
        iterFiltL16_mem a vaN uaN hw33 hW hmaskW hmaskR chunks rem (Nat.add l_cur 16)
          (Nat.shiftRight va_cur 16) acc2 (k - 16) hrem (by omega)
          (by rw [nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
                show 16 + (k - 16) = k by omega]; exact hkey)

private lemma genFiltLOuter16_mono (N start W maskW L_lo L_cap : ℕ) (L_many : Bool)
    (p_lo p_hi bsh maskR : ℕ) :
    ∀ (rows : List RowA) (acc : List EntryL) {e : EntryL}, e ∈ acc →
      e ∈ genFiltLOuter16 N start W maskW L_lo L_cap L_many p_lo p_hi bsh maskR rows acc
  | [], _, _, h => h
  | row :: rest, acc, _, h => by
    dsimp only [genFiltLOuter16]
    set l_hi := if L_many then Nat.sub (Nat.sub N 1) row.a
      else if Nat.ble L_cap (Nat.sub (Nat.sub N 1) row.a) then L_cap else Nat.sub (Nat.sub N 1) row.a
    cases Nat.blt l_hi L_lo
    · rw [ite_cond_false, bindStrict_eq, bindStrict_eq, bindStrict_eq]
      exact genFiltLOuter16_mono N start W maskW L_lo L_cap L_many p_lo p_hi bsh maskR rest _
        (iterFiltL16_mono W maskW p_lo p_hi bsh maskR row.a _ row.vaN row.uaN _ _ L_lo _ acc h)
    · rw [ite_cond_true]
      exact genFiltLOuter16_mono N start W maskW L_lo L_cap L_many p_lo p_hi bsh maskR rest acc h

private lemma genFiltLOuter16_mem {N start width W maskW L_lo L_cap : ℕ} {L_many : Bool}
    {p_lo p_hi bsh maskR tL l : ℕ} {r : RowA}
    (hw33 : width ≤ 33) (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1)
    (hmaskR : hasBitGMP maskR (Nat.shiftRight (Nat.sub tL p_lo) bsh) = true)
    (hal_lt : r.a + l < N) (hL_in : InBucketRange L_lo L_cap L_many l)
    (hkey : let keyL := ((r.va / 2 ^ (start + l)) % W + W - (r.ua / 2 ^ start) % W) % W
      (tL = keyL ∨ (keyL ≤ 1 ∧ tL = keyL + W)) ∧ p_lo ≤ tL ∧ tL < p_hi) :
    ∀ (rows : List RowA) (acc : List EntryL), r ∈ rows →
      ⟨tL, r.a, l, r.vaN, r.uaN⟩ ∈
        genFiltLOuter16 N start W maskW L_lo L_cap L_many p_lo p_hi bsh maskR rows acc
  | [], _, hmem => by cases hmem
  | row :: rest, acc, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hrest
    · dsimp only [genFiltLOuter16]
      set max_l := Nat.sub (Nat.sub N 1) r.a
      set l_hi := if L_many then max_l else if Nat.ble L_cap max_l then L_cap else max_l
      have hl_le_hi : l ≤ l_hi := by
        have hmax : l ≤ max_l := by dsimp only [max_l]; rw [nat_sub_eq, nat_sub_eq]; omega
        dsimp only [l_hi]
        rcases hL_in.2 with hmany | hcap
        · rw [hmany, ite_cond_true]; exact hmax
        · cases L_many
          · rw [ite_cond_false]
            cases Nat.ble L_cap max_l
            · rw [ite_cond_false]; exact hmax
            · rw [ite_cond_true]; exact hcap
          · rw [ite_cond_true]; exact hmax
      have hnot_blt : Nat.blt l_hi L_lo = false := by
        rw [Bool.eq_false_iff]; intro hh
        have := Nat.le_of_ble_eq_true hh; have := hL_in.1; omega
      rw [hnot_blt, ite_cond_false, bindStrict_eq, bindStrict_eq, bindStrict_eq]
      apply genFiltLOuter16_mono
      set cnt := Nat.sub (Nat.add l_hi 1) L_lo
      obtain ⟨hcnt_eq, hcnt_rem⟩ := cnt_split_16 cnt
      have hua_s : Nat.land (Nat.shiftRight r.ua start) maskW = (r.ua / 2 ^ start) % W := by
        rw [hmaskW, land_mask_eq_mod, ← hW, nat_shr_eq, Nat.shiftRight_eq_div_pow]
      have hmem_iter : ⟨tL, r.a, L_lo + (l - L_lo), r.vaN, r.uaN⟩ ∈
          iterFiltL16 W maskW p_lo p_hi bsh maskR r.a ((r.ua / 2 ^ start) % W) r.vaN r.uaN
            (Nat.shiftRight cnt 4) (Nat.land cnt 15) L_lo
            (Nat.shiftRight r.va (Nat.add start L_lo)) acc := by
        refine iterFiltL16_mem r.a r.vaN r.uaN hw33 hW hmaskW hmaskR _ _ L_lo _ acc (l - L_lo) hcnt_rem
          (by rw [hcnt_eq]; dsimp only [cnt]; rw [nat_sub_eq, nat_add_eq]; have := hL_in.1; omega) ?_
        rw [nat_shr_eq, Nat.shiftRight_eq_div_pow, nat_add_eq, Nat.div_div_eq_div_mul, ← pow_add,
          show start + L_lo + (l - L_lo) = start + l by have := hL_in.1; omega]
        exact hkey
      rw [← hua_s, show L_lo + (l - L_lo) = l by have := hL_in.1; omega] at hmem_iter
      exact hmem_iter
    · dsimp only [genFiltLOuter16]
      set l_hi := if L_many then Nat.sub (Nat.sub N 1) row.a
        else if Nat.ble L_cap (Nat.sub (Nat.sub N 1) row.a) then L_cap else Nat.sub (Nat.sub N 1) row.a
      cases Nat.blt l_hi L_lo
      · rw [ite_cond_false, bindStrict_eq, bindStrict_eq, bindStrict_eq]
        exact genFiltLOuter16_mem hw33 hW hmaskW hmaskR hal_lt hL_in hkey rest _ hrest
      · rw [ite_cond_true]
        exact genFiltLOuter16_mem hw33 hW hmaskW hmaskR hal_lt hL_in hkey rest acc hrest

/-! ## Part 3: Main Soundness Theorem `checkR3BitSlice16_sound` -/

theorem checkR3BitSlice16_sound {N B L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo D_cap : ℕ} {D_many : Bool} {p_lo_in p_hi_in bsh : ℕ}
    (htab : ValidTablesRange3 N B 0 N)
    (h : checkR3BitSlice16 N B L_lo L_cap L_many D_lo D_cap D_many p_lo_in p_hi_in bsh = true) :
    ValidBucketSlice3 N B L_lo L_cap L_many D_lo D_cap D_many p_lo_in p_hi_in := by
  dsimp only [checkR3BitSlice16] at h
  obtain ⟨hb0, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hb1, hbsh2⟩ := Bool.and_eq_true_iff.mp hb0
  obtain ⟨hb1, hD1⟩ := Bool.and_eq_true_iff.mp hb1
  obtain ⟨hb1, hLN⟩ := Bool.and_eq_true_iff.mp hb1
  obtain ⟨hb1, hL1⟩ := Bool.and_eq_true_iff.mp hb1
  obtain ⟨h8N, hNB⟩ := Bool.and_eq_true_iff.mp hb1
  have h8N' : 8 ≤ N := Nat.le_of_ble_eq_true h8N
  have hNB' : N ≤ B := Nat.le_of_ble_eq_true hNB
  have hL1' : 1 ≤ L_lo := Nat.le_of_ble_eq_true hL1
  have hLN' : L_lo ≤ N := Nat.le_of_ble_eq_true hLN
  have hD1' : 1 ≤ D_lo := Nat.le_of_ble_eq_true hD1
  have hbsh2' : 2 ≤ bsh := Nat.le_of_ble_eq_true hbsh2
  obtain ⟨p_lo, hp_lo_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨p_hi, hp_hi_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨t, ht_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨P, hP_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨hbP, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hBP, htD128⟩ := Bool.and_eq_true_iff.mp hbP
  have hBP' : B ≤ P := Nat.le_of_ble_eq_true hBP
  have htD128' : t + D_lo ≤ 128 := by have := Nat.le_of_ble_eq_true htD128; rwa [nat_add_eq] at this
  obtain ⟨ctzFuel, _, h⟩ := bindB_true_iff.mp h
  obtain ⟨start, hstart_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨width, hwidth_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨hw33, h⟩ := Bool.and_eq_true_iff.mp h
  have hw33' : width ≤ 33 := Nat.le_of_ble_eq_true hw33
  obtain ⟨numPasses, _, h⟩ := bindB_true_iff.mp h
  obtain ⟨hw2, h⟩ := Bool.and_eq_true_iff.mp h
  have hw2' : 2 ≤ width := Nat.le_of_ble_eq_true hw2
  obtain ⟨maskP, hmaskP_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨twoN, htwoN_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨maskN, hmaskN_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨W, hW_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨maskW, hmaskW_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨twoPowT2, htwoPowT2_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨cB, _, h⟩ := bindB_true_iff.mp h
  obtain ⟨pow3B, hpow3B_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨hinvB_beq, h⟩ := Bool.and_eq_true_iff.mp h
  have ht_eq : t = B + 1 - N := by rw [ht_def, nat_sub_eq, nat_add_eq]
  have hP_eq : P = 2 * N + 128 := by rw [hP_def, nat_add_eq, nat_mul_eq]
  have hstart_eq : start = N - L_lo := by rw [hstart_def, nat_sub_eq]
  have hwidth_eq : width = L_lo + D_lo + t := by rw [hwidth_def, nat_add_eq, nat_add_eq]
  have htwoN_eq : twoN = 2 ^ N := by rw [htwoN_def, nat_shl_eq, Nat.shiftLeft_eq, one_mul]
  have hmaskN_eq : maskN = Nat.sub (Nat.shiftLeft 1 N) 1 := by rw [hmaskN_def, htwoN_def]
  have hW_eq : W = 2 ^ width := by rw [hW_def, nat_shl_eq, Nat.shiftLeft_eq, one_mul]
  have hmaskW_eq : maskW = Nat.sub (Nat.shiftLeft 1 width) 1 := by rw [hmaskW_def, hW_def]
  have htwoPowT2_eq : twoPowT2 = 2 ^ (t + 2) := by
    rw [htwoPowT2_def, nat_shl_eq, Nat.shiftLeft_eq, one_mul, nat_add_eq]
  have hSW_eq : start + width = N + D_lo + t := by omega
  have hSW_le_P : start + width ≤ P := by omega
  have hN_le_SW : N ≤ start + width := by omega
  rw [hpow3B_def] at hinvB_beq
  have hinvB := powModAux_inv_cert hmaskP_def hinvB_beq
  have hspec := buildTablesOnlyR3_spec (N := N) (P := P) (t := t)
    (sMaxPow := Nat.add t 2) (twoPowT2 := twoPowT2) (maskP := maskP) (maskN := maskN)
    (by omega) htwoPowT2_eq hmaskP_def hmaskN_eq B B cB [] [] rfl hinvB
  dsimp only at hspec
  rcases hbt : buildTablesOnlyR3 N (Nat.add t 2) twoPowT2 maskP maskN B B cB [] [] with ⟨rowsA, rowsS⟩
  rw [hbt] at h hspec
  simp only [bindB_eq] at h
  set maskL := genMaskLOuter16 N start W maskW L_lo L_cap L_many p_lo p_hi bsh rowsA 0
  rcases hfiltR : genFiltROuter16 N t twoN maskN start W maskW D_lo D_cap D_many p_lo p_hi bsh maskL rowsS 0 []
    with ⟨maskR, rawR⟩
  rw [hfiltR] at h
  simp only [withForcedL_eq, withForcedR_eq, radixPassesFast_eq, twoPtrScanStrict_eq] at h
  obtain ⟨hsortLR, hscan⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hsortL, hsortR⟩ := Bool.and_eq_true_iff.mp hsortLR
  intro n hn_odd hn_lt hL_in hD_in hp_lo hp_hi
  by_contra hgt_B
  have hgeB1 : B + 1 ≤ riseSum 3 n := Nat.lt_of_not_ge hgt_B
  obtain ⟨ha1, hl1, _, hn1_odd, hn_eq, _⟩ := riseStep_algebra hn_odd
  obtain ⟨hb1, hd1, _, hn2_odd, _, _⟩ := riseStep_algebra hn1_odd
  obtain ⟨hg1, _, _, _, _, _⟩ := riseStep_algebra hn2_odd
  set a := (riseStep n).1
  set l := fallExp n
  set b := (riseStep (riseStep n).2).1
  set d := fallExp (riseStep n).2
  set g := (riseStep (riseStep (riseStep n).2).2).1
  set s := a + b
  have ha_le_N : a ≤ N := by
    have hpow_le : 2 ^ a ≤ n + 1 := Nat.le_of_dvd (by omega) ⟨(n + 1) / 2 ^ a, hn_eq⟩
    have hpow_lt : 2 ^ a < 2 ^ (N + 1) := by rw [pow_succ]; omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt; omega
  set c_a := pureInvOdd (3 ^ a) P
  have hca : (3 ^ a * c_a) % 2 ^ P = 1 := (pureInvOdd_spec (three_pow_odd a) P (by omega)).1
  have htab_a := htab a (by omega) ha_le_N ha_le_N
  dsimp only at htab_a
  rw [← hP_eq, ← ht_eq] at htab_a
  obtain ⟨hua_pos, hrs_vaN, hlargeS⟩ := htab_a
  by_cases hal : N ≤ a + l
  · have hn_va := r3_large_al hNB' hn_odd hn_lt hgeB1 (by omega) (by omega) hal hca
    rw [← hn_va] at hrs_vaN; exact hgt_B hrs_vaN
  · have ha_lt_N : a < N := by omega
    by_cases hs_big : B + 1 ≤ s
    · have hnot_small_a : ¬ (a ≤ t + 1 ∧ 3 ^ a < 2 ^ (t + 1)) := by
        rintro ⟨_, h3a⟩
        rw [show t + 1 = B + 2 - N by omega] at h3a
        have hrs2 := small_a_bound_r2' hNB' ha1 ha_lt_N h3a hn_lt rfl
        have hs_eq : riseSum 2 n = s := by change a + (b + 0) = a + b; omega
        omega
      obtain ⟨hn_cand, hborrow_s⟩ :=
        r3_large_s hNB' hn_odd hn_lt hgeB1 ha_lt_N (by omega) hs_big hca
      rw [← ht_eq] at hborrow_s
      have hrs_s := hlargeS ha_lt_N hnot_small_a l hl1 (by omega) hborrow_s
      rw [← hn_cand] at hrs_s; exact hgt_B hrs_s
    · have hs_le_B : s ≤ B := by omega
      by_cases h3s_small : 3 ^ s < 2 ^ (t + 2)
      · rw [show t + 2 = B + 3 - N by omega] at h3s_small
        exact hgt_B (small_s_bound_r3 hNB' hn_odd hn_lt ha_lt_N h3s_small)
      · have h3s_ge : 2 ^ (t + 2) ≤ 3 ^ s := Nat.le_of_not_lt h3s_small
        have hrowA_mem : ⟨a, (2 ^ a * c_a) % 2 ^ P - 1, (2 ^ a * c_a) % 2 ^ P,
            ((2 ^ a * c_a) % 2 ^ P - 1) % 2 ^ N, ((2 ^ a * c_a) % 2 ^ P) % 2 ^ N⟩ ∈ rowsA :=
          (hspec a ha1 (Nat.le_trans ha_le_N hNB')).2 ha_lt_N hua_pos
        set c_s := pureInvOdd (3 ^ s) P
        have hrowS_in : ⟨s, (2 ^ s * c_s) % 2 ^ P, ((2 ^ s * c_s) % 2 ^ P) % 2 ^ N⟩ ∈ rowsS :=
          (hspec s (by omega) hs_le_B).1 (by omega) h3s_ge
        have hcs : (3 ^ s * c_s) % 2 ^ P = 1 := (pureInvOdd_spec (three_pow_odd s) P (by omega)).1
        have hl_lo : L_lo ≤ l := hL_in.1
        have hd_lo : D_lo ≤ d := hD_in.1
        have hrs_eq : riseSum 3 n = a + b + g := by change a + (b + (g + 0)) = a + b + g; omega
        have hcong := r3_extract_cong hn_odd (M := start + l + width) (by omega) (by omega)
          hca hcs hua_pos
        obtain ⟨hn_cand, hborrow4⟩ := window_borrow_r3 hn_lt (by omega) hcong
        rw [← hW_eq] at hborrow4
        set ua := (2 ^ a * c_a) % 2 ^ P
        set va := ua - 1
        set us := (2 ^ s * c_s) % 2 ^ P
        set keyL := ((va / 2 ^ (start + l)) % W + W - (ua / 2 ^ start) % W) % W
        set keyR := (((2 ^ d * us) / 2 ^ start) % W + W - (us / 2 ^ start) % W) % W
        have hW4 : 4 ≤ W := by
          rw [hW_eq]; calc 4 = 2 ^ 2 := rfl
            _ ≤ 2 ^ width := Nat.pow_le_pow_right (by decide) hw2'
        obtain ⟨htL_cases, htR_cases, hle1, hle2⟩ :=
          emit_keys_cover hW4 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hborrow4
        set tL := targetKeyL W keyL keyR
        set tR := targetKeyR W keyL keyR
        have htL_canon : canonTargetKeyL N B L_lo D_lo n = tL := by
          dsimp only [canonTargetKeyL, tL, keyL, keyR, va, ua, us, c_a, c_s, s, a, l, b, d]
          rw [← hP_eq, ← hstart_eq, ← ht_eq, ← hwidth_eq, ← hW_eq]
        rw [← hp_lo_def, htL_canon] at hp_lo
        rw [← hp_hi_def, htL_canon] at hp_hi
        have hal_lt_N : a + l < N := Nat.lt_of_not_ge hal
        have hbitL : hasBitGMP maskL (Nat.shiftRight (Nat.sub tL p_lo) bsh) = true :=
          @genMaskLOuter16_mem N start width W maskW L_lo L_cap L_many p_lo p_hi bsh tL l
            ⟨a, va, ua, va % 2 ^ N, ua % 2 ^ N⟩ hw33' hW_eq hmaskW_eq
            hal_lt_N hL_in ⟨htL_cases, hp_lo, hp_hi⟩ rowsA 0 hrowA_mem
        have hR_res :=
          @genFiltROuter16_mem N P t start width twoN maskN W maskW D_lo D_cap D_many
            p_lo p_hi bsh maskL tL tR d c_s ⟨s, us, us % 2 ^ N⟩
            hw33' hbsh2' htwoN_eq hmaskN_eq hW_eq hmaskW_eq hSW_eq hSW_le_P hN_le_SW
            rfl rfl hD_in hp_lo hp_hi hle1 hle2 hbitL htR_cases rowsS 0 [] hrowS_in
        dsimp only at hR_res
        rw [hfiltR] at hR_res
        obtain ⟨hbitR, heR_raw⟩ := hR_res
        have heL_raw : ⟨tL, a, l, va % 2 ^ N, ua % 2 ^ N⟩ ∈
            genFiltLOuter16 N start W maskW L_lo L_cap L_many p_lo p_hi bsh maskR rowsA [] :=
          @genFiltLOuter16_mem N start width W maskW L_lo L_cap L_many p_lo p_hi bsh maskR tL l
            ⟨a, va, ua, va % 2 ^ N, ua % 2 ^ N⟩ hw33' hW_eq hmaskW_eq hbitR
            hal_lt_N hL_in ⟨htL_cases, hp_lo, hp_hi⟩ rowsA [] hrowA_mem
        have heL_sorted := mem_radixPasses EntryL.key numPasses 0 _ heL_raw
        have heR_sorted := mem_radixPasses EntryR.key numPasses 0 _ heR_raw
        have hrep_cand := twoPtrScan_sound
          (eL := ⟨tL, a, l, va % 2 ^ N, ua % 2 ^ N⟩)
          (eR := ⟨tR, s, (us % 2 ^ N + 2 ^ N - (2 ^ d * (us % 2 ^ N)) % 2 ^ N) % 2 ^ N⟩)
          hle1 hle2 (Nat.add_le_add_left hb1 a)
          hsortL hsortR hscan heL_sorted heR_sorted
        dsimp only at hrep_cand
        have hcand_eq : Nat.land (Nat.add (va % 2 ^ N)
            (Nat.shiftLeft (Nat.sub (Nat.add
              ((us % 2 ^ N + 2 ^ N - (2 ^ d * (us % 2 ^ N)) % 2 ^ N) % 2 ^ N) twoN)
              (ua % 2 ^ N)) l)) maskN = n := by
          rw [hmaskN_eq, land_mask_eq_mod, htwoN_eq, nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq,
            mul_comm _ (2 ^ l), nat_sub_eq, nat_add_eq]
          exact hn_cand.symm
        rw [hcand_eq] at hrep_cand
        exact hgt_B (fastReplay_sound ctzFuel 3 B n hrep_cand)

/-! ## Part 4: Low-Memory Sub-Rectangle 3-Rise Engine (`checkR3Rect16`) -/

private lemma buildTablesOnlyR3_sub_spec {N P t sMaxPow twoPowT2 maskP maskN : ℕ}
    (h1P : 1 ≤ P) (htwoPowT2 : twoPowT2 = 2 ^ (t + 2))
    (hmaskP : maskP = Nat.sub (Nat.shiftLeft 1 P) 1)
    (hmaskN : maskN = Nat.sub (Nat.shiftLeft 1 N) 1) :
    ∀ (cnt k c : ℕ) (rA0 : List RowA) (rS0 : List RowS),
      cnt ≤ k → (3 ^ k * c) % 2 ^ P = 1 →
      let res := buildTablesOnlyR3 N sMaxPow twoPowT2 maskP maskN cnt k c rA0 rS0
      ∀ j, 1 ≤ j → k - cnt < j → j ≤ k →
        let uj := (2 ^ j * pureInvOdd (3 ^ j) P) % 2 ^ P
        (2 ≤ j → 2 ^ (t + 2) ≤ 3 ^ j → ⟨j, uj, uj % 2 ^ N⟩ ∈ res.2) ∧
        (j < N → 1 ≤ uj → ⟨j, uj - 1, uj, (uj - 1) % 2 ^ N, uj % 2 ^ N⟩ ∈ res.1)
  | 0, _, _, _, _, _, _, _, _, hlo, hhi => by omega
  | cnt + 1, k, c, rA0, rS0, hle, hinv, j, hj1, hlo, hjk => by
    dsimp only [buildTablesOnlyR3]
    rw [bindStrict_eq, bindStrict_eq, bindStrict_eq, bindStrict_eq]
    set uk := Nat.land (Nat.shiftLeft c k) maskP
    set c_next := Nat.land (Nat.mul 3 c) maskP
    set k_next := Nat.sub k 1
    set uaN := Nat.land uk maskN
    have hk_next : k_next = k - 1 := nat_sub_eq k 1
    have hinv_next : (3 ^ k_next * c_next) % 2 ^ P = 1 := by
      have hc_eq : c_next = (3 * c) % 2 ^ P := by
        dsimp only [c_next]; rw [hmaskP, land_mask_eq_mod, nat_mul_eq]
      rw [hc_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
        show 3 ^ k_next * (3 * c) = 3 ^ k * c by
          (conv_rhs => rw [show k = k_next + 1 by omega, pow_succ]); ring, hinv]
    rcases (by omega : j ≤ k_next ∨ j = k) with hj_lt | rfl
    · cases Nat.blt k N && Nat.ble 1 uk
      · rw [ite_cond_false]
        exact buildTablesOnlyR3_sub_spec h1P htwoPowT2 hmaskP hmaskN cnt k_next c_next _ _
          (by omega) hinv_next j hj1 (by omega) hj_lt
      · rw [ite_cond_true, bindStrict_eq, bindStrict_eq]
        exact buildTablesOnlyR3_sub_spec h1P htwoPowT2 hmaskP hmaskN cnt k_next c_next _ _
          (by omega) hinv_next j hj1 (by omega) hj_lt
    · have hc_eq : c % 2 ^ P = pureInvOdd (3 ^ j) P % 2 ^ P :=
        inv_odd_unique hinv (pureInvOdd_spec (three_pow_odd j) P h1P).1
      have huk_eq : uk = (2 ^ j * pureInvOdd (3 ^ j) P) % 2 ^ P := by
        dsimp only [uk]; rw [hmaskP, land_mask_eq_mod, nat_shl_eq, Nat.shiftLeft_eq, mul_comm c,
          Nat.mul_mod (2 ^ j) c, hc_eq, ← Nat.mul_mod]
      have huaN_eq : uaN = uk % 2 ^ N := by dsimp only [uaN]; rw [hmaskN, land_mask_eq_mod]
      rw [← huk_eq]
      refine ⟨fun hj2 h3j => ?_, fun hjlt huk1 => ?_⟩
      · have hS_cond : (Nat.ble 2 j && (Nat.blt sMaxPow j || Nat.ble twoPowT2 (Nat.pow 3 j))) = true := by
          rw [Bool.and_eq_true_iff]
          refine ⟨Nat.ble_eq_true_of_le hj2, ?_⟩
          rw [Bool.or_eq_true, htwoPowT2, nat_pow_eq]
          exact Or.inr (Nat.ble_eq_true_of_le h3j)
        cases Nat.blt j N && Nat.ble 1 uk
        · rw [ite_cond_false]
          refine (buildTablesOnlyR3_mono cnt k_next c_next _ _).2 _ ?_
          rw [hS_cond, ite_cond_true, mkRowS_eq', huaN_eq]; exact List.mem_cons_self
        · rw [ite_cond_true, bindStrict_eq, bindStrict_eq]
          refine (buildTablesOnlyR3_mono cnt k_next c_next _ _).2 _ ?_
          rw [hS_cond, ite_cond_true, mkRowS_eq', huaN_eq]; exact List.mem_cons_self
      · have hA_cond : (Nat.blt j N && Nat.ble 1 uk) = true := by
          have hjlt_b : Nat.blt j N = true := Nat.ble_eq_true_of_le hjlt
          rw [hjlt_b, Nat.ble_eq_true_of_le huk1]; rfl
        rw [hA_cond, ite_cond_true, bindStrict_eq, bindStrict_eq]
        refine (buildTablesOnlyR3_mono cnt k_next c_next _ _).1 _ ?_
        rw [mkRowA_eq', nat_sub_eq, hmaskN, land_mask_eq_mod, huaN_eq]
        exact List.mem_cons_self

/-- Sub-rectangle predicate covering `(a_lo, a_hi] × (s_lo, s_hi]` in interior regime `a + l < N`, `s ≤ B`. -/
def ValidBucketRect3 (N B L_lo L_cap : ℕ) (L_many : Bool)
    (D_lo D_cap : ℕ) (D_many : Bool) (a_lo a_hi s_lo s_hi : ℕ) : Prop :=
  ∀ n : ℕ, n % 2 = 1 → n < 2 ^ N →
    InBucketRange L_lo L_cap L_many (fallExp n) →
    InBucketRange D_lo D_cap D_many (fallExp (riseStep n).2) →
    (riseStep n).1 + fallExp n < N →
    (riseStep n).1 + (riseStep (riseStep n).2).1 ≤ B →
    1 ≤ (2 ^ (riseStep n).1 * pureInvOdd (3 ^ (riseStep n).1) (2 * N + 128)) % 2 ^ (2 * N + 128) →
    a_lo < (riseStep n).1 → (riseStep n).1 ≤ a_hi →
    s_lo < (riseStep n).1 + (riseStep (riseStep n).2).1 →
    (riseStep n).1 + (riseStep (riseStep n).2).1 ≤ s_hi →
    riseSum 3 n ≤ B

theorem validBucketRect3_vacuous {N B L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo D_cap : ℕ} {D_many : Bool} {a_lo a_hi s_lo s_hi : ℕ}
    (hvac : s_hi ≤ a_lo + 1) :
    ValidBucketRect3 N B L_lo L_cap L_many D_lo D_cap D_many a_lo a_hi s_lo s_hi := by
  intro n hn_odd _ _ _ _ _ _ ha_lo _ _ hs_hi
  obtain ⟨_, _, _, hn1_odd, _, _⟩ := riseStep_algebra hn_odd
  obtain ⟨hb1, _, _, _, _, _⟩ := riseStep_algebra hn1_odd
  omega

theorem validBucketRect3_joinS {N B L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo D_cap : ℕ} {D_many : Bool} {a_lo a_hi s_lo s_mid s_hi : ℕ}
    (h1 : ValidBucketRect3 N B L_lo L_cap L_many D_lo D_cap D_many a_lo a_hi s_lo s_mid)
    (h2 : ValidBucketRect3 N B L_lo L_cap L_many D_lo D_cap D_many a_lo a_hi s_mid s_hi) :
    ValidBucketRect3 N B L_lo L_cap L_many D_lo D_cap D_many a_lo a_hi s_lo s_hi := by
  intro n ho hlt hL hD hal hsB hua halo hahi hslo hshi
  by_cases hsm : (riseStep n).1 + (riseStep (riseStep n).2).1 ≤ s_mid
  · exact h1 n ho hlt hL hD hal hsB hua halo hahi hslo hsm
  · exact h2 n ho hlt hL hD hal hsB hua halo hahi (Nat.lt_of_not_ge hsm) hshi

theorem validBucketRect3_joinA {N B L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo D_cap : ℕ} {D_many : Bool} {a_lo a_mid a_hi s_lo s_hi : ℕ}
    (h1 : ValidBucketRect3 N B L_lo L_cap L_many D_lo D_cap D_many a_lo a_mid s_lo s_hi)
    (h2 : ValidBucketRect3 N B L_lo L_cap L_many D_lo D_cap D_many a_mid a_hi s_lo s_hi) :
    ValidBucketRect3 N B L_lo L_cap L_many D_lo D_cap D_many a_lo a_hi s_lo s_hi := by
  intro n ho hlt hL hD hal hsB hua halo hahi hslo hshi
  by_cases ham : (riseStep n).1 ≤ a_mid
  · exact h1 n ho hlt hL hD hal hsB hua halo ham hslo hshi
  · exact h2 n ho hlt hL hD hal hsB hua (Nat.lt_of_not_ge ham) hahi hslo hshi

theorem validBucketRect3_to_slice {N B L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo D_cap : ℕ} {D_many : Bool} {top : ℕ}
    (hNB : N ≤ B) (htab : ValidTablesRange3 N B 0 N)
    (hrect : ValidBucketRect3 N B L_lo L_cap L_many D_lo D_cap D_many 0 N 0 B) :
    ValidBucketSlice3 N B L_lo L_cap L_many D_lo D_cap D_many 0 top := by
  intro n hn_odd hn_lt hL_in hD_in _ _
  by_contra hgt_B
  have hgeB1 : B + 1 ≤ riseSum 3 n := Nat.lt_of_not_ge hgt_B
  obtain ⟨ha1, hl1, _, hn1_odd, hn_eq, _⟩ := riseStep_algebra hn_odd
  obtain ⟨hb1, _, _, _, _, _⟩ := riseStep_algebra hn1_odd
  set a := (riseStep n).1
  set l := fallExp n
  set b := (riseStep (riseStep n).2).1
  set s := a + b
  set P := 2 * N + 128
  set t := B + 1 - N
  have ha_le_N : a ≤ N := by
    have hpow_le : 2 ^ a ≤ n + 1 := Nat.le_of_dvd (by omega) ⟨(n + 1) / 2 ^ a, hn_eq⟩
    have hpow_lt : 2 ^ a < 2 ^ (N + 1) := by rw [pow_succ]; omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt; omega
  set c_a := pureInvOdd (3 ^ a) P
  have hca : (3 ^ a * c_a) % 2 ^ P = 1 := (pureInvOdd_spec (three_pow_odd a) P (by omega)).1
  obtain ⟨hua_pos, hrs_vaN, hlargeS⟩ := htab a (by omega) ha_le_N ha_le_N
  by_cases hal : N ≤ a + l
  · have hn_va := r3_large_al hNB hn_odd hn_lt hgeB1 (by omega) (by omega) hal hca
    rw [← hn_va] at hrs_vaN; exact hgt_B hrs_vaN
  · have ha_lt_N : a < N := by omega
    by_cases hs_big : B + 1 ≤ s
    · have hnot_small_a : ¬ (a ≤ t + 1 ∧ 3 ^ a < 2 ^ (t + 1)) := by
        rintro ⟨_, h3a⟩
        rw [show t + 1 = B + 2 - N by omega] at h3a
        have hrs2 := small_a_bound_r2' hNB ha1 ha_lt_N h3a hn_lt rfl
        have hs_eq : riseSum 2 n = s := by change a + (b + 0) = a + b; omega
        omega
      obtain ⟨hn_cand, hborrow_s⟩ :=
        r3_large_s hNB hn_odd hn_lt hgeB1 ha_lt_N (by omega) hs_big hca
      have hrs_s := hlargeS ha_lt_N hnot_small_a l hl1 (by omega) hborrow_s
      rw [← hn_cand] at hrs_s; exact hgt_B hrs_s
    · exact hgt_B (hrect n hn_odd hn_lt hL_in hD_in (Nat.lt_of_not_ge hal)
        (Nat.le_of_not_lt hs_big) hua_pos (by omega) ha_le_N (by omega) (Nat.le_of_not_lt hs_big))

def checkR3Rect16 (N B L_lo L_cap : ℕ) (L_many : Bool)
    (D_lo D_cap : ℕ) (D_many : Bool) (a_lo a_hi s_lo s_hi bsh : ℕ) : Bool :=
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

theorem checkR3Rect16_sound {N B L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo D_cap : ℕ} {D_many : Bool} {a_lo a_hi s_lo s_hi bsh : ℕ}
    (h : checkR3Rect16 N B L_lo L_cap L_many D_lo D_cap D_many a_lo a_hi s_lo s_hi bsh = true) :
    ValidBucketRect3 N B L_lo L_cap L_many D_lo D_cap D_many a_lo a_hi s_lo s_hi := by
  dsimp only [checkR3Rect16] at h
  obtain ⟨hb0, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hb0, hs_le⟩ := Bool.and_eq_true_iff.mp hb0
  obtain ⟨hb0, ha_le⟩ := Bool.and_eq_true_iff.mp hb0
  obtain ⟨hb1, hbsh2⟩ := Bool.and_eq_true_iff.mp hb0
  obtain ⟨hb1, hD1⟩ := Bool.and_eq_true_iff.mp hb1
  obtain ⟨hb1, hLN⟩ := Bool.and_eq_true_iff.mp hb1
  obtain ⟨hb1, hL1⟩ := Bool.and_eq_true_iff.mp hb1
  obtain ⟨h8N, hNB⟩ := Bool.and_eq_true_iff.mp hb1
  have h8N' : 8 ≤ N := Nat.le_of_ble_eq_true h8N
  have hNB' : N ≤ B := Nat.le_of_ble_eq_true hNB
  have hL1' : 1 ≤ L_lo := Nat.le_of_ble_eq_true hL1
  have hLN' : L_lo ≤ N := Nat.le_of_ble_eq_true hLN
  have hD1' : 1 ≤ D_lo := Nat.le_of_ble_eq_true hD1
  have hbsh2' : 2 ≤ bsh := Nat.le_of_ble_eq_true hbsh2
  have ha_le' : a_lo ≤ a_hi := Nat.le_of_ble_eq_true ha_le
  have hs_le' : s_lo ≤ s_hi := Nat.le_of_ble_eq_true hs_le
  obtain ⟨t, ht_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨P, hP_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨hbP, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hBP, htD128⟩ := Bool.and_eq_true_iff.mp hbP
  have hBP' : B ≤ P := Nat.le_of_ble_eq_true hBP
  have htD128' : t + D_lo ≤ 128 := by have := Nat.le_of_ble_eq_true htD128; rwa [nat_add_eq] at this
  obtain ⟨ctzFuel, _, h⟩ := bindB_true_iff.mp h
  obtain ⟨start, hstart_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨width, hwidth_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨hw33, h⟩ := Bool.and_eq_true_iff.mp h
  have hw33' : width ≤ 33 := Nat.le_of_ble_eq_true hw33
  obtain ⟨numPasses, _, h⟩ := bindB_true_iff.mp h
  obtain ⟨hw2, h⟩ := Bool.and_eq_true_iff.mp h
  have hw2' : 2 ≤ width := Nat.le_of_ble_eq_true hw2
  obtain ⟨maskP, hmaskP_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨twoN, htwoN_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨maskN, hmaskN_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨W, hW_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨maskW, hmaskW_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨topW, htopW_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨twoPowT2, htwoPowT2_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨ca, _, h⟩ := bindB_true_iff.mp h
  obtain ⟨pow3A, hpow3A_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨cs, _, h⟩ := bindB_true_iff.mp h
  obtain ⟨pow3S, hpow3S_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨hinvAS_beq, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hinvA_beq, hinvS_beq⟩ := Bool.and_eq_true_iff.mp hinvAS_beq
  have ht_eq : t = B + 1 - N := by rw [ht_def, nat_sub_eq, nat_add_eq]
  have hP_eq : P = 2 * N + 128 := by rw [hP_def, nat_add_eq, nat_mul_eq]
  have hstart_eq : start = N - L_lo := by rw [hstart_def, nat_sub_eq]
  have hwidth_eq : width = L_lo + D_lo + t := by rw [hwidth_def, nat_add_eq, nat_add_eq]
  have htwoN_eq : twoN = 2 ^ N := by rw [htwoN_def, nat_shl_eq, Nat.shiftLeft_eq, one_mul]
  have hmaskN_eq : maskN = Nat.sub (Nat.shiftLeft 1 N) 1 := by rw [hmaskN_def, htwoN_def]
  have hW_eq : W = 2 ^ width := by rw [hW_def, nat_shl_eq, Nat.shiftLeft_eq, one_mul]
  have hmaskW_eq : maskW = Nat.sub (Nat.shiftLeft 1 width) 1 := by rw [hmaskW_def, hW_def]
  have htopW_eq : topW = W + 2 := by rw [htopW_def, nat_add_eq]
  have htwoPowT2_eq : twoPowT2 = 2 ^ (t + 2) := by
    rw [htwoPowT2_def, nat_shl_eq, Nat.shiftLeft_eq, one_mul, nat_add_eq]
  have hSW_eq : start + width = N + D_lo + t := by omega
  have hSW_le_P : start + width ≤ P := by omega
  have hN_le_SW : N ≤ start + width := by omega
  rw [hpow3A_def] at hinvA_beq
  rw [hpow3S_def] at hinvS_beq
  have hinvA := powModAux_inv_cert hmaskP_def hinvA_beq
  have hinvS := powModAux_inv_cert hmaskP_def hinvS_beq
  have hspecA := buildTablesOnlyR3_sub_spec (N := N) (P := P) (t := t)
    (sMaxPow := Nat.add t 2) (twoPowT2 := twoPowT2) (maskP := maskP) (maskN := maskN)
    (by omega) htwoPowT2_eq hmaskP_def hmaskN_eq (Nat.sub a_hi a_lo) a_hi ca [] []
    (by rw [nat_sub_eq]; omega) hinvA
  have hspecS := buildTablesOnlyR3_sub_spec (N := N) (P := P) (t := t)
    (sMaxPow := Nat.add t 2) (twoPowT2 := twoPowT2) (maskP := maskP) (maskN := maskN)
    (by omega) htwoPowT2_eq hmaskP_def hmaskN_eq (Nat.sub s_hi s_lo) s_hi cs [] []
    (by rw [nat_sub_eq]; omega) hinvS
  dsimp only at hspecA hspecS
  rcases hbtA : buildTablesOnlyR3 N (Nat.add t 2) twoPowT2 maskP maskN (Nat.sub a_hi a_lo) a_hi ca [] []
    with ⟨rowsA, _⟩
  rcases hbtS : buildTablesOnlyR3 N (Nat.add t 2) twoPowT2 maskP maskN (Nat.sub s_hi s_lo) s_hi cs [] []
    with ⟨_, rowsS⟩
  rw [hbtA] at h hspecA
  rw [hbtS] at h hspecS
  simp only [bindB_eq] at h
  set maskL := genMaskLOuter16 N start W maskW L_lo L_cap L_many 0 topW bsh rowsA 0
  rcases hfiltR : genFiltROuter16 N t twoN maskN start W maskW D_lo D_cap D_many 0 topW bsh maskL rowsS 0 []
    with ⟨maskR, rawR⟩
  rw [hfiltR] at h
  simp only [withForcedL_eq, withForcedR_eq, radixPassesFast_eq, twoPtrScanStrict_eq] at h
  obtain ⟨hsortLR, hscan⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hsortL, hsortR⟩ := Bool.and_eq_true_iff.mp hsortLR
  intro n hn_odd hn_lt hL_in hD_in hal_lt_N hs_le_B hua_pos0 ha_lo ha_hi hs_lo hs_hi
  by_contra hgt_B
  have hgeB1 : B + 1 ≤ riseSum 3 n := Nat.lt_of_not_ge hgt_B
  obtain ⟨ha1, hl1, _, hn1_odd, _, _⟩ := riseStep_algebra hn_odd
  obtain ⟨hb1, hd1, _, hn2_odd, _, _⟩ := riseStep_algebra hn1_odd
  obtain ⟨hg1, _, _, _, _, _⟩ := riseStep_algebra hn2_odd
  set a := (riseStep n).1
  set l := fallExp n
  set b := (riseStep (riseStep n).2).1
  set d := fallExp (riseStep n).2
  set g := (riseStep (riseStep (riseStep n).2).2).1
  set s := a + b
  have ha_lt_N : a < N := by omega
  have hua_pos : 1 ≤ (2 ^ a * pureInvOdd (3 ^ a) P) % 2 ^ P := by
    rw [← hP_eq] at hua_pos0; exact hua_pos0
  by_cases h3s_small : 3 ^ s < 2 ^ (t + 2)
  · rw [show t + 2 = B + 3 - N by omega] at h3s_small
    exact hgt_B (small_s_bound_r3 hNB' hn_odd hn_lt ha_lt_N h3s_small)
  · have h3s_ge : 2 ^ (t + 2) ≤ 3 ^ s := Nat.le_of_not_lt h3s_small
    set c_a := pureInvOdd (3 ^ a) P
    have hca : (3 ^ a * c_a) % 2 ^ P = 1 := (pureInvOdd_spec (three_pow_odd a) P (by omega)).1
    have hrowA_mem : ⟨a, (2 ^ a * c_a) % 2 ^ P - 1, (2 ^ a * c_a) % 2 ^ P,
        ((2 ^ a * c_a) % 2 ^ P - 1) % 2 ^ N, ((2 ^ a * c_a) % 2 ^ P) % 2 ^ N⟩ ∈ rowsA :=
      (hspecA a ha1 (by rw [nat_sub_eq]; omega) ha_hi).2 ha_lt_N hua_pos
    set c_s := pureInvOdd (3 ^ s) P
    have hrowS_in : ⟨s, (2 ^ s * c_s) % 2 ^ P, ((2 ^ s * c_s) % 2 ^ P) % 2 ^ N⟩ ∈ rowsS :=
      (hspecS s (by omega) (by rw [nat_sub_eq]; omega) hs_hi).1 (by omega) h3s_ge
    have hcs : (3 ^ s * c_s) % 2 ^ P = 1 := (pureInvOdd_spec (three_pow_odd s) P (by omega)).1
    have hl_lo : L_lo ≤ l := hL_in.1
    have hd_lo : D_lo ≤ d := hD_in.1
    have hrs_eq : riseSum 3 n = a + b + g := by change a + (b + (g + 0)) = a + b + g; omega
    have hcong := r3_extract_cong hn_odd (M := start + l + width) (by omega) (by omega)
      hca hcs hua_pos
    obtain ⟨hn_cand, hborrow4⟩ := window_borrow_r3 hn_lt (by omega) hcong
    rw [← hW_eq] at hborrow4
    set ua := (2 ^ a * c_a) % 2 ^ P
    set va := ua - 1
    set us := (2 ^ s * c_s) % 2 ^ P
    set keyL := ((va / 2 ^ (start + l)) % W + W - (ua / 2 ^ start) % W) % W
    set keyR := (((2 ^ d * us) / 2 ^ start) % W + W - (us / 2 ^ start) % W) % W
    have hW4 : 4 ≤ W := by
      rw [hW_eq]; calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ width := Nat.pow_le_pow_right (by decide) hw2'
    obtain ⟨htL_cases, htR_cases, hle1, hle2⟩ :=
      emit_keys_cover hW4 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hborrow4
    set tL := targetKeyL W keyL keyR
    set tR := targetKeyR W keyL keyR
    have hp_lo : 0 ≤ tL := Nat.zero_le tL
    have hp_hi : tL < topW := by
      rw [htopW_eq]; exact targetKeyL_lt_of_lt (Nat.mod_lt _ (by omega))
    have hbitL : hasBitGMP maskL (Nat.shiftRight (Nat.sub tL 0) bsh) = true :=
      @genMaskLOuter16_mem N start width W maskW L_lo L_cap L_many 0 topW bsh tL l
        ⟨a, va, ua, va % 2 ^ N, ua % 2 ^ N⟩ hw33' hW_eq hmaskW_eq
        hal_lt_N hL_in ⟨htL_cases, hp_lo, hp_hi⟩ rowsA 0 hrowA_mem
    have hR_res :=
      @genFiltROuter16_mem N P t start width twoN maskN W maskW D_lo D_cap D_many
        0 topW bsh maskL tL tR d c_s ⟨s, us, us % 2 ^ N⟩
        hw33' hbsh2' htwoN_eq hmaskN_eq hW_eq hmaskW_eq hSW_eq hSW_le_P hN_le_SW
        rfl rfl hD_in hp_lo hp_hi hle1 hle2 hbitL htR_cases rowsS 0 [] hrowS_in
    dsimp only at hR_res
    rw [hfiltR] at hR_res
    obtain ⟨hbitR, heR_raw⟩ := hR_res
    have heL_raw : ⟨tL, a, l, va % 2 ^ N, ua % 2 ^ N⟩ ∈
        genFiltLOuter16 N start W maskW L_lo L_cap L_many 0 topW bsh maskR rowsA [] :=
      @genFiltLOuter16_mem N start width W maskW L_lo L_cap L_many 0 topW bsh maskR tL l
        ⟨a, va, ua, va % 2 ^ N, ua % 2 ^ N⟩ hw33' hW_eq hmaskW_eq hbitR
        hal_lt_N hL_in ⟨htL_cases, hp_lo, hp_hi⟩ rowsA [] hrowA_mem
    have heL_sorted := mem_radixPasses EntryL.key numPasses 0 _ heL_raw
    have heR_sorted := mem_radixPasses EntryR.key numPasses 0 _ heR_raw
    have hrep_cand := twoPtrScan_sound
      (eL := ⟨tL, a, l, va % 2 ^ N, ua % 2 ^ N⟩)
      (eR := ⟨tR, s, (us % 2 ^ N + 2 ^ N - (2 ^ d * (us % 2 ^ N)) % 2 ^ N) % 2 ^ N⟩)
      hle1 hle2 (Nat.add_le_add_left hb1 a)
      hsortL hsortR hscan heL_sorted heR_sorted
    dsimp only at hrep_cand
    have hcand_eq : Nat.land (Nat.add (va % 2 ^ N)
        (Nat.shiftLeft (Nat.sub (Nat.add
          ((us % 2 ^ N + 2 ^ N - (2 ^ d * (us % 2 ^ N)) % 2 ^ N) % 2 ^ N) twoN)
          (ua % 2 ^ N)) l)) maskN = n := by
      rw [hmaskN_eq, land_mask_eq_mod, htwoN_eq, nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq,
        mul_comm _ (2 ^ l), nat_sub_eq, nat_add_eq]
      exact hn_cand.symm
    rw [hcand_eq] at hrep_cand
    exact hgt_B (fastReplay_sound ctzFuel 3 B n hrep_cand)

end Collatz.RiseCapsFastR3
