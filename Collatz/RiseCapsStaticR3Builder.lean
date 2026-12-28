import Collatz.RiseCapsStaticR3Kernel
import Lean

/-!
# Zero-Mathlib Elaborators for `R3Table` and Sliced 3-Rise Static Certificates
-/

namespace Collatz.RiseCapsStaticR3Kernel

open Lean Elab Term Command

private def hexVal (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

/-- Decode semicolon-separated hex integers into an array of 68-bit `entry` values. -/
private def decodeHexEntries (s : String) : Array Nat := Id.run do
  if s.isEmpty then return #[]
  let mut out : Array Nat := #[]
  let mut cur : Nat := 0
  let mut hasDigit : Bool := false
  for c in s.toList do
    if c == ';' || c == ',' || c == ' ' || c == '\n' then
      if hasDigit then
        out := out.push cur
        cur := 0
        hasDigit := false
    else
      cur := (cur <<< 4) + hexVal c
      hasDigit := true
  if hasDigit then
    out := out.push cur
  return out

private def mkB16Expr (ty : Expr) (xs : Array Expr) (off : Nat) : Expr :=
  mkAppN (.const ``B16.mk [])
    #[ty, xs[off]!, xs[off+1]!, xs[off+2]!, xs[off+3]!,
          xs[off+4]!, xs[off+5]!, xs[off+6]!, xs[off+7]!,
          xs[off+8]!, xs[off+9]!, xs[off+10]!, xs[off+11]!,
          xs[off+12]!, xs[off+13]!, xs[off+14]!, xs[off+15]!]

private def packUInt64Slice (arr : Array UInt64) (off count : Nat) : Nat := Id.run do
  let mut vals : Array Nat := Array.mkEmpty count
  for i in [0 : count] do
    vals := vals.push arr[off + i]!.toNat
  let mut width := 64
  for _ in [0 : 20] do
    if vals.size ≤ 1 then break
    let mut dst : Array Nat := Array.mkEmpty ((vals.size + 1) / 2)
    for j in [0 : vals.size : 2] do
      let lo := vals[j]!
      let hi := vals[j + 1]?.getD 0
      dst := dst.push (lo + (hi <<< width))
    vals := dst
    width := width * 2
  return vals[0]?.getD 0

private def mkB16Tree12Expr (words : Array Nat) : Expr := Id.run do
  let natTy := Expr.const ``Nat []
  let b1Ty := mkApp (.const ``B16 []) natTy
  let b2Ty := mkApp (.const ``B16 []) b1Ty
  let zero0 := mkRawNatLit 0
  let zero1 := mkAppN (.const ``B16.mk []) (#[natTy] ++ Array.replicate 16 zero0)
  let zero2 := mkAppN (.const ``B16.mk []) (#[b1Ty] ++ Array.replicate 16 zero1)

  let mut l0 : Array Expr := Array.mkEmpty 4096
  for i in [0 : 4096] do
    let w := words[i]!
    if w == 0 then l0 := l0.push zero0
    else l0 := l0.push (mkRawNatLit w)

  let mut l1 : Array Expr := Array.mkEmpty 256
  let mut l1Zero : Array Bool := Array.mkEmpty 256
  for i in [0 : 256] do
    let mut allZ := true
    for j in [0 : 16] do
      if words[i * 16 + j]! != 0 then allZ := false
    l1Zero := l1Zero.push allZ
    if allZ then l1 := l1.push zero1
    else l1 := l1.push (mkB16Expr natTy l0 (i * 16))

  let mut l2 : Array Expr := Array.mkEmpty 16
  for i in [0 : 16] do
    let mut allZ := true
    for j in [0 : 16] do
      if !l1Zero[i * 16 + j]! then allZ := false
    if allZ then l2 := l2.push zero2
    else l2 := l2.push (mkB16Expr b1Ty l1 (i * 16))

  return mkB16Expr b2Ty l2 0

private structure BuiltR3Table where
  invDil : Nat
  dilBits : Nat
  dilShift : Nat
  invPres : Nat
  presMask : Nat
  survPres : Nat
  survLeaves : Array Nat
  dirMask : Nat

private def buildR3TableData
    (N _B L_lo L_cap : Nat) (L_many : Bool) (_D_lo _T G width A_lo A_hi A_step K_step dilBits presBits : Nat)
    (survHex : String) : BuiltR3Table := Id.run do
  let D := min (width - 3) (max 14 dilBits)
  let P_bits := min 22 (max 16 presBits)
  let presMask := (1 <<< P_bits) - 1
  let dilShift := width - D
  let r' := dilShift - 2
  let dilMask := (1 <<< D) - 1
  let nDilWords := (1 <<< D) / 64
  let nPresWords := (1 <<< P_bits) / 64

  -- Inverted bitmaps: 1 = safe/empty, 0 = active!
  let allOnes64 : UInt64 := 18446744073709551615
  let mut invDilBuf : Array UInt64 := Array.replicate nDilWords allOnes64
  let mut invPresBuf : Array UInt64 := Array.replicate nPresWords allOnes64

  let clearBit := fun (buf : Array UInt64) (idx : Nat) =>
    buf.modify (idx >>> 6) (fun w => w &&& (allOnes64 ^^^ (1 <<< (idx &&& 63).toUInt64)))

  -- Always mark dilMask and dilMask - 1 active (bit = 0) so kR = 0 triggers the slow path soundly
  invDilBuf := clearBit invDilBuf dilMask
  invDilBuf := clearBit invDilBuf (dilMask - 1)

  let W := 1 <<< width
  let maskW := W - 1
  let Np := N + G
  let start := Np - L_lo
  let P := Np + N + 128
  let modP := 1 <<< P
  let maskP := modP - 1
  let inv3 := (1 + (if P % 2 == 0 then 2 else 1) * modP) / 3
  let inv3Step := RiseCapsKernel.powModAux maskP 20 inv3 A_step 1
  let mut c_base := RiseCapsKernel.powModAux maskP 20 inv3 A_lo 1

  let span := 62 - width
  let mut A_base := A_lo
  while A_base < A_hi && A_base < N do
    let mut A := A_base
    let mut c_A := c_base
    for _ in [0 : K_step] do
      if A < A_hi && A < N then
        let ua := (c_A <<< A) &&& maskP
        let va := ua - 1
        let ua_s := (ua >>> start) &&& maskW
        let v_subL := W - ua_s
        let max_l := N - 1 - A
        let l_hi := if L_many then max_l else min L_cap max_l
        if L_lo ≤ l_hi then
          let mut l_cur := L_lo
          while l_cur ≤ l_hi do
            let chunk_len := min span (l_hi - l_cur + 1)
            let mut word := (va >>> (start + l_cur)) &&& m62R3
            for _ in [0 : chunk_len] do
              let kL := ((word &&& maskW) + v_subL) &&& maskW
              let bin0 := kL >>> 2
              let top0 := (bin0 >>> r') &&& dilMask
              invDilBuf := clearBit invDilBuf top0
              invDilBuf := clearBit invDilBuf ((top0 + dilMask) &&& dilMask)
              invPresBuf := clearBit invPresBuf (bloomR3H1 bin0 presMask)
              invPresBuf := clearBit invPresBuf (bloomR3H2 bin0 presMask)
              invPresBuf := clearBit invPresBuf (bloomR3H3 bin0 presMask)
              invPresBuf := clearBit invPresBuf (bloomR3H4 bin0 presMask)
              if kL ≤ 1 then
                let bin1 := (kL + W) >>> 2
                let top1 := (bin1 >>> r') &&& dilMask
                invDilBuf := clearBit invDilBuf top1
                invDilBuf := clearBit invDilBuf ((top1 + dilMask) &&& dilMask)
                invPresBuf := clearBit invPresBuf (bloomR3H1 bin1 presMask)
                invPresBuf := clearBit invPresBuf (bloomR3H2 bin1 presMask)
                invPresBuf := clearBit invPresBuf (bloomR3H3 bin1 presMask)
                invPresBuf := clearBit invPresBuf (bloomR3H4 bin1 presMask)
              word := word >>> 1
            l_cur := l_cur + chunk_len
        c_A := (c_A * inv3) &&& maskP
        A := A + 1
    c_base := (c_base * inv3Step) &&& maskP
    A_base := A_base + A_step

  let testActive := fun (bin : Nat) =>
    let top := (bin >>> r') &&& dilMask
    if ((invDilBuf[top >>> 6]! >>> (top &&& 63).toUInt64) &&& 1) == 1 then false
    else
      let prev := (top + dilMask) &&& dilMask
      if ((invDilBuf[prev >>> 6]! >>> (prev &&& 63).toUInt64) &&& 1) == 1 then false
      else
        let h1 := bloomR3H1 bin presMask
        if ((invPresBuf[h1 >>> 6]! >>> (h1 &&& 63).toUInt64) &&& 1) == 1 then false
        else
          let h2 := bloomR3H2 bin presMask
          if ((invPresBuf[h2 >>> 6]! >>> (h2 &&& 63).toUInt64) &&& 1) == 1 then false
          else
            let h3 := bloomR3H3 bin presMask
            if ((invPresBuf[h3 >>> 6]! >>> (h3 &&& 63).toUInt64) &&& 1) == 1 then false
            else
              let h4 := bloomR3H4 bin presMask
              ((invPresBuf[h4 >>> 6]! >>> (h4 &&& 63).toUInt64) &&& 1) == 0

  let invDilNat := packUInt64Slice invDilBuf 0 nDilWords
  let invPresNat := packUInt64Slice invPresBuf 0 nPresWords

  let mut survPresBuf : Array UInt64 := Array.replicate 8192 0
  let numDir := 4096
  let dirMask := 4095
  let mut bins : Array (List Nat) := Array.replicate numDir []

  let entries := decodeHexEntries survHex
  for entry in entries do
    if entry != 0 then
      let tR := entry >>> 32
      let b0 := (tR - 1) >>> 2
      let b1 := (tR + 2) >>> 2
      if testActive b0 then
        let sp0 := b0 &&& 524287
        survPresBuf := survPresBuf.modify (sp0 >>> 6) (fun w => w ||| (1 <<< (sp0 &&& 63).toUInt64))
        let d0 := b0 &&& dirMask
        if !(bins[d0]!.contains entry) then
          bins := bins.modify d0 (fun l => entry :: l)
      if b1 != b0 && testActive b1 then
        let sp1 := b1 &&& 524287
        survPresBuf := survPresBuf.modify (sp1 >>> 6) (fun w => w ||| (1 <<< (sp1 &&& 63).toUInt64))
        let d1 := b1 &&& dirMask
        if !(bins[d1]!.contains entry) then
          bins := bins.modify d1 (fun l => entry :: l)

  let survPresNat := packUInt64Slice survPresBuf 0 8192
  let mut survLeaves : Array Nat := Array.mkEmpty numDir
  for d in [0 : numDir] do
    let mut z : Nat := 0
    for e_val in bins[d]! do
      z := (z <<< 68) + e_val
    survLeaves := survLeaves.push z
  return {
    invDil := invDilNat, dilBits := D, dilShift := dilShift,
    invPres := invPresNat, presMask := presMask, survPres := survPresNat,
    survLeaves := survLeaves, dirMask := dirMask
  }

elab "r3Table% " n:num b:num llo:num lcap:num lmany:num
    dlo:num t:num g:num w:num alo:num ahi:num astep:num kstep:num dbits:num pbits:num survHex:str : term => do
  let lm := lmany.getNat != 0
  let bt :=
    buildR3TableData n.getNat b.getNat llo.getNat lcap.getNat lm
      dlo.getNat t.getNat g.getNat w.getNat alo.getNat ahi.getNat astep.getNat kstep.getNat
      dbits.getNat pbits.getNat survHex.getString
  let esurv := mkB16Tree12Expr bt.survLeaves
  return mkAppN (.const ``R3Table.mk [])
    #[mkRawNatLit bt.invDil, mkRawNatLit bt.dilBits, mkRawNatLit bt.dilShift,
      mkRawNatLit bt.invPres, mkRawNatLit bt.presMask, mkRawNatLit bt.survPres,
      esurv, mkRawNatLit bt.dirMask]

private def numLitR3 (n : Nat) : TSyntax `num := Syntax.mkNumLit (toString n)

elab "r2AuxPart " n:num b:num " from " lo:num " to " hi:num
    " step " st:num " as " out:ident : command => do
  if hi.getNat ≤ lo.getNat then throwError "empty interval"
  let stVal := max st.getNat 512
  let mut terms : Array (TSyntax `term) := #[]
  let mut cur := lo.getNat
  while cur < hi.getNat do
    let nxt := min hi.getNat (cur + stVal)
    let first := numLitR3 cur
    let last := numLitR3 nxt
    let key := mkIdent (out.getId.appendAfter s!"_r2_{cur}")
    elabCommand (← `(private theorem $key :
      Collatz.RiseCapsTurboKernel.CertTurboRange2 $n $b $first $last :=
      Collatz.RiseCapsTurboKernel.CertTurboRange2.leaf (by decide +kernel)))
    terms := terms.push (← `($key:ident))
    cur := nxt
  for _ in [0 : terms.size] do
    if terms.size ≤ 1 then break
    let mut layer := #[]
    for j in [0 : terms.size : 2] do
      let a := terms[j]!
      if let some b' := terms[j + 1]? then
        layer := layer.push (← `(Collatz.RiseCapsTurboKernel.CertTurboRange2.join $a $b'))
      else layer := layer.push a
    terms := layer
  let res := terms[0]!
  elabCommand (← `(theorem $out :
    Collatz.RiseCapsTurboKernel.CertTurboRange2 $n $b $lo $hi := $res))

elab "r3CutoffsPart " n:num b:num " from " lo:num " to " hi:num
    " step " st:num " as " out:ident : command => do
  if hi.getNat ≤ lo.getNat then throwError "empty interval"
  let stVal := max st.getNat 256
  let mut terms : Array (TSyntax `term) := #[]
  let mut cur := lo.getNat
  while cur < hi.getNat do
    let nxt := min hi.getNat (cur + stVal)
    let first := numLitR3 cur
    let last := numLitR3 nxt
    let key := mkIdent (out.getId.appendAfter s!"_c{cur}")
    elabCommand (← `(private theorem $key : CertCutoffRange3 $n $b $first $last :=
      CertCutoffRange3.leaf (by decide +kernel)))
    terms := terms.push (← `($key:ident))
    cur := nxt
  for _ in [0 : terms.size] do
    if terms.size ≤ 1 then break
    let mut layer := #[]
    for j in [0 : terms.size : 2] do
      let a := terms[j]!
      if let some b' := terms[j + 1]? then
        layer := layer.push (← `(CertCutoffRange3.join $a $b'))
      else layer := layer.push a
    terms := layer
  let res := terms[0]!
  elabCommand (← `(theorem $out : CertCutoffRange3 $n $b $lo $hi := $res))

elab "r3SideRPart " pt:ident n:num b:num llo:num dlo:num dcap:num dmany:ident
    t:num g:num w:num slo:num shi:num sstep:num " from " lo:num " to " hi:num
    " step " st:num " as " out:ident : command => do
  if hi.getNat ≤ lo.getNat then throwError "empty interval"
  let stVal := max st.getNat 1
  let mut terms : Array (TSyntax `term) := #[]
  let mut cur := lo.getNat
  while cur < hi.getNat do
    let nxt := min hi.getNat (cur + stVal)
    let first := numLitR3 cur
    let last := numLitR3 nxt
    let key := mkIdent (out.getId.appendAfter s!"_r{cur}")
    elabCommand (← `(private theorem $key :
      CertSideR3 $pt $n $b $llo $dlo $dcap $dmany $t $g $w $slo $shi $sstep $first $last :=
      CertSideR3.leaf (by decide +kernel)))
    terms := terms.push (← `($key:ident))
    cur := nxt
  for _ in [0 : terms.size] do
    if terms.size ≤ 1 then break
    let mut layer := #[]
    for j in [0 : terms.size : 2] do
      let a := terms[j]!
      if let some b' := terms[j + 1]? then
        layer := layer.push (← `(CertSideR3.join $a $b'))
      else layer := layer.push a
    terms := layer
  let res := terms[0]!
  elabCommand (← `(theorem $out :
    CertSideR3 $pt $n $b $llo $dlo $dcap $dmany $t $g $w $slo $shi $sstep $lo $hi := $res))

elab "r3SideLPart " pt:ident n:num b:num llo:num lcap:num lmany:ident
    dlo:num t:num g:num w:num alo:num ahi:num astep:num kstep:num shi:num
    " from " lo:num " to " hi:num " step " st:num " as " out:ident : command => do
  if hi.getNat ≤ lo.getNat then throwError "empty interval"
  let stVal := max st.getNat 1
  let mut terms : Array (TSyntax `term) := #[]
  let mut cur := lo.getNat
  while cur < hi.getNat do
    let nxt := min hi.getNat (cur + stVal)
    let first := numLitR3 cur
    let last := numLitR3 nxt
    let key := mkIdent (out.getId.appendAfter s!"_l{cur}")
    elabCommand (← `(private theorem $key :
      CertSideL3 $pt $n $b $llo $lcap $lmany $dlo $t $g $w $alo $ahi $astep $kstep $shi $first $last :=
      CertSideL3.leaf (by decide +kernel)))
    terms := terms.push (← `($key:ident))
    cur := nxt
  for _ in [0 : terms.size] do
    if terms.size ≤ 1 then break
    let mut layer := #[]
    for j in [0 : terms.size : 2] do
      let a := terms[j]!
      if let some b' := terms[j + 1]? then
        layer := layer.push (← `(CertSideL3.join $a $b'))
      else layer := layer.push a
    terms := layer
  let res := terms[0]!
  elabCommand (← `(theorem $out :
    CertSideL3 $pt $n $b $llo $lcap $lmany $dlo $t $g $w $alo $ahi $astep $kstep $shi $lo $hi := $res))

end Collatz.RiseCapsStaticR3Kernel
