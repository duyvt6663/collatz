import Collatz.FourRise.PureKernel
import Lean

/-!
# Zero-Mathlib Elaborators for 3-Hash Static-Bloom Four-Rise Window Certificates
-/

namespace Collatz.FourRise.PureKernel
open Collatz.FourRise Lean Elab Term Command

private def packWords (bits : Nat) (values : Array Nat) : Nat := Id.run do
  let mut vals := values
  let mut width := bits
  for _ in [0 : values.size] do
    if vals.size ≤ 1 then break
    let mut dst := #[]
    for j in [0 : vals.size : 2] do
      dst := dst.push (vals[j]! + (vals[j + 1]?.getD 0 <<< width))
    vals := dst
    width := 2 * width
  return vals[0]?.getD 0

elab "purePowers% " p:num k:num : term => do
  let P := p.getNat
  let K := k.getNat
  let modulus : Nat := 1 <<< P
  let inv3 := (1 + (if P % 2 == 0 then 2 else 1) * modulus) / 3
  let step := (2 * inv3) % modulus
  let mut vals : Array Nat := Array.mkEmpty K
  let mut u : Nat := 1
  for _ in [0:K] do
    vals := vals.push u
    u := (u * step) % modulus
  return mkRawNatLit (packWords P vals)

private def makePureTable3 (N_tab B_tab w_dir w_tag drop : Nat) : PureTable := Id.run do
  let w := w_dir + w_tag
  let m := B_tab + 2
  let P := N_tab + m
  let r := m - w
  let mask_m := (1 <<< m) - 1
  let mask_w := (1 <<< w) - 1
  let big := 1 <<< P
  let inv3 := (1 + (if P % 2 == 0 then 2 else 1) * big) / 3
  let step := (2 * inv3) % big
  let mut u := 1
  let mut invs : Array Nat := Array.mkEmpty m
  for _ in [0:m] do
    invs := invs.push u
    u := (u * step) % big
  let numFlags1 := 1 <<< w_dir
  let numFlags23 := 1 <<< 23
  let bmask := numFlags23 - 1
  let numBuckets := (numFlags1 + (1 <<< drop) - 1) >>> drop
  let nWords1 := (numFlags1 + 255) / 256
  let nWords23 := (numFlags23 + 255) / 256
  let mut flags1 : Array Nat := Array.replicate nWords1 0
  let mut flags2 : Array Nat := Array.replicate nWords23 0
  let mut flags3 : Array Nat := Array.replicate nWords23 0
  let mut bins : Array (List Nat) := Array.replicate numBuckets []
  for u_off in [0:3] do
    let sl := u_off &&& mask_w
    let binIdx := sl >>> w_tag
    let h2 := bloomH2 bmask sl
    let h3 := bloomH3 bmask sl
    flags1 := flags1.modify (binIdx >>> 8) (fun z => z ||| (1 <<< (binIdx &&& 255)))
    flags2 := flags2.modify (h2 >>> 8) (fun z => z ||| (1 <<< (h2 &&& 255)))
    flags3 := flags3.modify (h3 >>> 8) (fun z => z ||| (1 <<< (h3 &&& 255)))
    let row := binIdx >>> drop
    if !(bins[row]!.contains 0) then
      bins := bins.modify row (fun l => 0 :: l)
  for b_idx in [3:m] do
    let um := invs[b_idx]! &&& mask_m
    let mut cur := um
    for e_idx in [1 : m - b_idx + 1] do
      let cw := cur >>> r
      let code := b_idx + (e_idx <<< 10)
      let entry := (cw <<< 20) + code
      let sl0 := cw &&& mask_w
      let sl1 := (cw + 1) &&& mask_w
      let sl2 := (cw + 2) &&& mask_w
      let bin0 := sl0 >>> w_tag
      let bin1 := sl1 >>> w_tag
      let bin2 := sl2 >>> w_tag
      let h20 := bloomH2 bmask sl0; let h30 := bloomH3 bmask sl0
      let h21 := bloomH2 bmask sl1; let h31 := bloomH3 bmask sl1
      let h22 := bloomH2 bmask sl2; let h32 := bloomH3 bmask sl2
      flags1 := flags1.modify (bin0 >>> 8) (fun z => z ||| (1 <<< (bin0 &&& 255)))
      flags1 := flags1.modify (bin1 >>> 8) (fun z => z ||| (1 <<< (bin1 &&& 255)))
      flags1 := flags1.modify (bin2 >>> 8) (fun z => z ||| (1 <<< (bin2 &&& 255)))
      flags2 := flags2.modify (h20 >>> 8) (fun z => z ||| (1 <<< (h20 &&& 255)))
      flags2 := flags2.modify (h21 >>> 8) (fun z => z ||| (1 <<< (h21 &&& 255)))
      flags2 := flags2.modify (h22 >>> 8) (fun z => z ||| (1 <<< (h22 &&& 255)))
      flags3 := flags3.modify (h30 >>> 8) (fun z => z ||| (1 <<< (h30 &&& 255)))
      flags3 := flags3.modify (h31 >>> 8) (fun z => z ||| (1 <<< (h31 &&& 255)))
      flags3 := flags3.modify (h32 >>> 8) (fun z => z ||| (1 <<< (h32 &&& 255)))
      let row0 := bin0 >>> drop
      let row1 := bin1 >>> drop
      let row2 := bin2 >>> drop
      bins := bins.modify row0 (fun l => entry :: l)
      if row1 != row0 then
        bins := bins.modify row1 (fun l => entry :: l)
      if row2 != row1 && row2 != row0 then
        bins := bins.modify row2 (fun l => entry :: l)
      cur := ((cur <<< 1) + um) &&& mask_m
  -- O(N) placement: small buckets (<= 4) first, larger buckets (> 4) at highest bit offsets
  let mut smallRows : Array (Nat × List Nat) := #[]
  let mut hotRows : Array (Nat × List Nat) := #[]
  for row in [0 : numBuckets] do
    let lst := bins[row]!
    if !lst.isEmpty then
      if lst.length ≤ 4 then smallRows := smallRows.push (row, lst)
      else hotRows := hotRows.push (row, lst)
  let ordered := smallRows ++ hotRows
  let mut slots : Array Nat := Array.replicate numBuckets 0
  let mut pages8192 : Array Nat := #[]
  let mut curPage : Nat := 0
  let mut curBits : Nat := 0
  for (row, lst) in ordered do
    let needed := lst.length * 52
    if curBits + needed > 8192 && curBits > 0 then
      pages8192 := pages8192.push curPage
      curPage := 0
      curBits := 0
    let globalBitOff := pages8192.size * 8192 + curBits
    slots := slots.set! row (globalBitOff * 1024 + lst.length)
    for e_val in lst do
      curPage := curPage + (e_val <<< curBits)
      curBits := curBits + 52
  if curBits > 0 then
    pages8192 := pages8192.push curPage
  let dat : Data := ⟨0, packWords 256 flags1, packWords 40 slots, packWords 8192 pages8192, drop⟩
  return ⟨dat, packWords 256 flags2, packWords 256 flags3, bmask⟩

elab "pureTable3% " inv:ident n:num b:num wd:num wt:num d:num : term => do
  let pt := makePureTable3 n.getNat b.getNat wd.getNat wt.getNat d.getNat
  let invExpr ← elabTerm inv (some (Expr.const ``Nat []))
  let datExpr := mkApp5 (.const ``Data.mk []) invExpr (mkRawNatLit pt.dat.present)
    (mkRawNatLit pt.dat.offsets) (mkRawNatLit pt.dat.values) (mkRawNatLit pt.dat.drop)
  return mkApp4 (.const ``PureTable.mk []) datExpr (mkRawNatLit pt.pres2)
    (mkRawNatLit pt.pres3) (mkRawNatLit pt.bmask)

private def numLitP (n : Nat) : TSyntax `num := Syntax.mkNumLit (toString n)

private def codeChunkCost (m chunkE kIdx : Nat) : Nat :=
  let nchE := (m + chunkE - 1) / chunkE
  let j := kIdx / nchE
  let cE := kIdx % nchE
  if j == 0 then
    if cE == 0 then 8 else 1
  else
    let b := j + 2
    let e0 := 1 + cE * chunkE
    let e_hi := m + 1 - b
    if e_hi ≤ e0 then 1
    else min chunkE (e_hi - e0) + 4

elab "pureCodesPart " pt:ident p:num m:num r:num wd:num wt:num ce:num
    " from " lo:num " to " hi:num " budget " cap:num " as " out:ident : command => do
  if hi.getNat ≤ lo.getNat then throwError "empty interval"
  let f ← `(pureCodeChunk $pt $p $m $r $wd $wt $ce)
  let mut terms : Array (TSyntax `term) := #[]
  let mut start := lo.getNat
  let mut work := 0
  for kIdx in [lo.getNat : hi.getNat] do
    work := work + codeChunkCost m.getNat ce.getNat kIdx
    if work ≥ cap.getNat || kIdx + 1 == hi.getNat then
      let first := numLitP start
      let last := numLitP (kIdx + 1)
      let key := mkIdent (out.getId.appendAfter s!"_at{start}")
      elabCommand (← `(private theorem $key : PureDone $f $first $last :=
        pureOfInterval (by decide +kernel)))
      terms := terms.push (← `($key:ident))
      work := 0
      start := kIdx + 1
  for _ in [0 : terms.size] do
    if terms.size ≤ 1 then break
    let mut layer := #[]
    for j in [0 : terms.size : 2] do
      let a := terms[j]!
      if let some b' := terms[j + 1]? then
        layer := layer.push (← `(PureDone.append $a $b'))
      else layer := layer.push a
    terms := layer
  let result := terms[0]!
  elabCommand (← `(theorem $out : PureDone $f $lo $hi := $result))

private def pureChunkCost (n lo hi t g span sMin chunkSz idx : Nat) : Nat := Id.run do
  let nch := (min hi n - 1 + chunkSz - 1) / chunkSz
  let q := idx / nch
  let cIdx := idx % nch
  let stdPairs := ((n - 2 + t) / (t + 1)) * n
  let s := if q < stdPairs then q % n else sMin
  let a := if q < stdPairs then 1 + (t + 1) * (q / n) else q - stdPairs
  let l0 := 1 + cIdx * chunkSz
  let l_hi := min hi (n - s)
  if a == 0 || s < sMin || s ≤ a || l_hi ≤ l0 then return 1
  else
    let cnt := min chunkSz (l_hi - l0)
    let mut c := 4
    for off in [0 : cnt] do
      let l := l0 + off
      let m_w := n + min g ((3 * (n - (s + l + 1)) + 4) / 5)
      let f_lo := max (l + 1) lo
      let f_hi := min hi (m_w - s)
      let f_len := f_hi - f_lo
      c := c + 3 + (f_len + span - 1) / span * 2 + f_len
    return c

elab "pureWindowPart " pt:ident n:num b:num l:num u:num sh:num g:num wd:num wt:num smin:num csz:num
    " from " lo:num " to " hi:num " budget " cap:num " as " out:ident : command => do
  if hi.getNat ≤ lo.getNat then throwError "empty interval"
  let k := numLitP (b.getNat + 2)
  let p := numLitP (n.getNat + b.getNat + 2)
  let span := 62 - (wd.getNat + wt.getNat)
  let f ← `(pureChunk $pt $n $b $p $k $l $u $sh $g $wd $wt $smin $csz)
  let mut terms : Array (TSyntax `term) := #[]
  let mut start := lo.getNat
  let mut work := 0
  for idx in [lo.getNat : hi.getNat] do
    work := work + pureChunkCost n.getNat l.getNat u.getNat sh.getNat g.getNat span
      smin.getNat csz.getNat idx
    if work ≥ cap.getNat || idx + 1 == hi.getNat then
      let first := numLitP start
      let last := numLitP (idx + 1)
      let key := mkIdent (out.getId.appendAfter s!"_at{start}")
      elabCommand (← `(private theorem $key : PureDone $f $first $last :=
        pureOfInterval (by decide +kernel)))
      terms := terms.push (← `($key:ident))
      work := 0
      start := idx + 1
  for _ in [0 : terms.size] do
    if terms.size ≤ 1 then break
    let mut layer := #[]
    for j in [0 : terms.size : 2] do
      let a := terms[j]!
      if let some b' := terms[j + 1]? then
        layer := layer.push (← `(PureDone.append $a $b'))
      else layer := layer.push a
    terms := layer
  let result := terms[0]!
  elabCommand (← `(theorem $out : PureDone $f $lo $hi := $result))

end Collatz.FourRise.PureKernel
