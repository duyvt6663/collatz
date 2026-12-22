import Collatz.FourRise.SliceGen

namespace Collatz.FourRise.Slice
open Lean Elab Command

private def numeral (n : Nat) : TSyntax `num := Syntax.mkNumLit (toString n)

private def combine (terms : Array (TSyntax `term)) (outer : Bool) :
    CommandElabM (TSyntax `term) := do
  if terms.isEmpty then throwError "empty span"
  let mut layer := terms
  for _ in [0:terms.size] do
    if layer.size == 1 then break
    let mut next := #[]
    for i in [0:layer.size:2] do
      let a := layer[i]!
      if let some b := layer[i+1]? then
        if outer then next := next.push (← `(Span.append $a $b))
        else next := next.push (← `(Done.append $a $b))
      else next := next.push a
    layer := next
  return layer[0]!

private def parts (f : TSyntax `term) (count budget : Nat) (w : Nat → Nat) (out : Ident) :
    CommandElabM (TSyntax `term) := do
  let mut pieces := #[]
  let mut used := 0
  let mut first := 0
  for j in [0:count] do
    used := used+w j
    if used ≥ budget || j+1 == count then
      let lo := numeral first
      let hi := numeral (j+1)
      let key := mkIdent (out.getId.appendAfter s!"_at{first}")
      elabCommand (← `(private theorem $key : Done $f $lo $hi :=
        of_interval (by decide +kernel)))
      pieces := pieces.push (← `($key:ident))
      used := 0
      first := j+1
  combine pieces false

elab "sliceCheck " f:term:max " count " n:num " batchSize " limit:num
    " as " out:ident : command => do
  let h ← parts f n.getNat limit.getNat (fun _ => 1) out
  elabCommand (← `(theorem $out : Done $f 0 $n := $h))

/-- Generate the checks at fixed total rise followed by a balanced join. -/
elab "sliceBand " t:ident n:num b:num r:num d:num g:num zs:ident " from " lo:num
    " to " hi:num " budget " limit:num " as " out:ident : command => do
  let mut terms := #[]
  let p ← `(Line $t $n $b $r $d $g $zs)
  for s in [lo.getNat:hi.getNat] do
    let a := numeral s
    let key := mkIdent (out.getId.appendAfter s!"_s{s}")
    let len := n.getNat-s-1
    let f ← `(point $t $n $b $r $d $g $zs $a)
    let h ← parts f ((s-1)*len) limit.getNat (fun i => len-(i%len)+40) key
    elabCommand (← `(private theorem $key : Span $p $a ($a+1) :=
      Span.single $h))
    terms := terms.push (← `($key:ident))
  let proof ← combine terms true
  elabCommand (← `(theorem $out : Span $p $lo $hi := $proof))

elab "sliceLayers " t:ident p:num k:num g:num zs:ident " from " lo:num
    " to " hi:num " batchSize " limit:num " as " out:ident : command => do
  let mut terms := #[]
  let pred ← `(Layer $t $p $k $g $zs)
  for i in [lo.getNat:hi.getNat] do
    let a := numeral i
    let key := mkIdent (out.getId.appendAfter s!"_i{i}")
    let f ← `(projection $t $p $k ($g-$a) ($k-$g) ($zs[$a]!))
    let h ← parts f (k.getNat-13) limit.getNat (fun _ => 1) key
    elabCommand (← `(private theorem $key : Span $pred $a ($a+1) :=
      Span.single ⟨$zs[$a]!, by decide +kernel, $h⟩))
    terms := terms.push (← `($key:ident))
  let proof ← combine terms true
  elabCommand (← `(theorem $out : Span $pred $lo $hi := $proof))

end Collatz.FourRise.Slice
