import Collatz.FourRise.Generate
import Collatz.FourRise.Search

/-!
# Batch a kernel evaluation of the square

The command below emits one closed proof for each interval. The only
combining rule is `Region.append`. A bad split that leaves a gap cannot
prove the stated region. The budget merely tunes peak memory.
-/
namespace Collatz.FourRise
open Lean Elab Command

/-- Estimate the evaluation cost of column l in row a. -/
private def cost (n i : Nat) : Nat :=
  let l := i%n
  let left := n-(i/n+1+l)
  if l == 0 then 16
  else if left == 0 then 1
  else 16 + left*10 + left*(left-1)/2

/-- Greedily cut intervals near the requested cost. -/
private def pieces (n start stop budget : Nat) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  let mut first := start
  let mut total := 0
  for i in [start:stop] do
    let weight := cost n i
    if total+weight > budget && first < i then
      out := out.push (first,i)
      first := i
      total := 0
    total := total+weight
  if first < stop then out := out.push (first,stop)
  return out

/-- Check the given interval of cells, using as many closed proofs as needed. -/
elab "fourCheck " t:ident n:num b:num r:num " from " lo:num " to " hi:num
    " budget " limit:num " as " out:ident : command => do
  let bounds := pieces n.getNat lo.getNat hi.getNat limit.getNat
  if bounds.isEmpty then throwError "empty region"
  let mut layer : Array (TSyntax `term) := #[]
  for (a,z) in bounds do
    let aa := Syntax.mkNumLit (toString a)
    let zz := Syntax.mkNumLit (toString z)
    let name := mkIdent (out.getId.appendAfter s!"_at{a}")
    elabCommand (← `(private theorem $name : Region $t $n $b $r $aa $zz :=
      region_of_search (by decide +kernel)))
    layer := layer.push (← `($name:ident))
  for _ in [0:bounds.size] do
    if layer.size == 1 then break
    let mut next := #[]
    for i in [0:layer.size:2] do
      let lhs := layer[i]!
      if let some rhs := layer[i+1]? then
        next := next.push (← `(Region.append $lhs $rhs))
      else
        next := next.push lhs
    layer := next
  let proof := layer[0]!
  elabCommand (← `(theorem $out : Region $t $n $b $r $lo $hi := $proof))

end Collatz.FourRise
