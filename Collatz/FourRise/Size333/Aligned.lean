import Collatz.FourRise.Generate

/-!
# Realigning long data rows

The original 40-bit slots describe rows of full-width tail values. At
333 bits some rows reach across the end of their 16,384-bit read window.
Only these rows are copied to new 8192-bit boundaries. In particular,
no entry is dropped. The kernel independently checks containment of
every required value in the resulting table, including both carry bins.
-/

namespace Collatz.FourRise.Dyadic

open Lean Elab Term

private def unpackLit (e : Expr) : TermElabM Nat := do
  match e with
  | .lit (.natVal z) => return z
  | _ => throwError "a packed field was expected"

/-- Construct the table from the existing raw generator, retaining its inverse powers. -/
elab "alignedData% " n:num b:num w:num d:num : term => do
  let raw ← elabTerm (← `(fourData% $n $b $w $d)) (some (mkConst ``Data))
  let args := raw.getAppArgs
  unless raw.isAppOfArity ``Data.mk 5 do throwError "expected a packed table"
  let mut offsets ← unpackLit args[2]!
  let mut values ← unpackLit args[3]!
  let k := b.getNat + 2
  let mut free := ((values.log2 + 8192) / 8192) * 8192
  let slots := (1 <<< w.getNat) >>> d.getNat
  for page in [0:slots:256] do
    let z := (offsets >>> (40*page)) &&& ((1 <<< 10240)-1)
    for j in [0:min 256 (slots-page)] do
      let v := (z >>> (40*j)) &&& ((1 <<< 40)-1)
      let start := v >>> 10
      let len := (v &&& 1023) * k
      if start%8192 + len > 16384 then
        if len > 16384 || free ≥ 2^30 then throwError "directory capacity exceeded"
        let row := (values >>> start) &&& ((1 <<< len)-1)
        values := values ||| (row <<< free)
        offsets := offsets + ((free-start) <<< (40*(page+j)+10))
        free := free + ((len+8191)/8192)*8192
  return mkApp5 (mkConst ``Data.mk) args[0]! args[1]! (mkRawNatLit offsets)
    (mkRawNatLit values) args[4]!

end Collatz.FourRise.Dyadic
