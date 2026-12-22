import Collatz.FourRise.Size532.Grid

/-!
# Independent intervals for the four-rise check

The cost estimate is used only to split a long reduction into smaller
proof terms. The interval endpoints are part of each theorem statement.
Skipping any position breaks the join, including positions which might
only be padding. Each interval can be checked on a single worker.
-/

namespace Collatz.FourRise.Dyadic.Windows
open Lean Elab Command

private def numeral (n : Nat) : TSyntax `num := Syntax.mkNumLit (toString n)

/-- Approximate work at a point in the rectangular enumeration. -/
private def cost (n lo hi t g j : Nat) : Nat :=
  let width := min n hi-1
  let q := j/width
  let s := q%n
  let a := 1+(t+1)*(q/n)
  let l := j%width+1
  if s ≤ a || n ≤ s+l then 2
  else
    let stop := n-s+min g ((3*(n-(s+l+1))+4)/5)
    (min hi stop - max lo (l+1)) + (if stop < hi then 18 else 6)

elab "windowPart " t:ident n:num b:num l:num u:num sh:num g:num r:num
    " from " lo:num " to " hi:num
    " budget " cap:num " as " out:ident : command => do
  if hi.getNat ≤ lo.getNat then throwError "empty interval"
  let k := numeral (b.getNat+2)
  let p := numeral (n.getNat+b.getNat+2)
  let f ← `(grid $t $n $b $p $k $l $u $sh $g $r)
  let mut terms : Array (TSyntax `term) := #[]
  let mut start := lo.getNat
  let mut work := 0
  for j in [lo.getNat:hi.getNat] do
    work := work + cost n.getNat l.getNat u.getNat sh.getNat g.getNat j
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

end Collatz.FourRise.Dyadic.Windows
