import Collatz.FourRise.Size333.Boundary

/-!
# Independent intervals for the four-rise check

The cost estimate is used only to split a long reduction into smaller
proof terms. The interval endpoints are part of each theorem statement.
Skipping any position breaks the join, including positions which might
only be padding. Each interval can be checked on a single worker.
-/

namespace Collatz.FourRise.Dyadic.Pieces
open Lean Elab Command

private def numeral (n : Nat) : TSyntax `num := Syntax.mkNumLit (toString n)

/-- Approximate work at a point in the rectangular enumeration. -/
private def cost (n w j : Nat) : Nat :=
  let width := 4*w-1
  let q := j/width
  let s := q%n
  let a := 1+w*(q/n)
  let l := j%width+1
  let u := n-s
  if s ≤ a || u < 2*w || u ≤ l then 3
  else
    let near := u < 5*w-1
    let stop := if near then u+(w-1) else 4*w
    (stop - max (2*w) (l+1)) + (if near then 25 else 10)

elab "gridPart " t:ident n:num b:num r:num w:num " from " lo:num " to " hi:num
    " budget " cap:num " as " out:ident : command => do
  if hi.getNat ≤ lo.getNat then throwError "empty interval"
  let k := numeral (b.getNat+2)
  let p := numeral (n.getNat+b.getNat+2)
  let f ← `(atCell $t $n $b $p $k $r $w)
  let mut terms : Array (TSyntax `term) := #[]
  let mut start := lo.getNat
  let mut work := 0
  for j in [lo.getNat:hi.getNat] do
    work := work + cost n.getNat w.getNat j
    if work ≥ cap.getNat || j+1 == hi.getNat then
      let first := numeral start
      let last := numeral (j+1)
      let key := mkIdent (out.getId.appendAfter s!"_at{start}")
      elabCommand (← `(private theorem $key : Slice.Done $f $first $last :=
        Slice.of_interval (by decide +kernel)))
      terms := terms.push (← `($key:ident))
      work := 0
      start := j+1
  for _ in [0:terms.size] do
    if terms.size ≤ 1 then break
    let mut layer := #[]
    for j in [0:terms.size:2] do
      let a := terms[j]!
      if let some b' := terms[j+1]? then
        layer := layer.push (← `(Slice.Done.append $a $b'))
      else layer := layer.push a
    terms := layer
  let result := terms[0]!
  elabCommand (← `(theorem $out : Slice.Done $f $lo $hi := $result))

end Collatz.FourRise.Dyadic.Pieces
