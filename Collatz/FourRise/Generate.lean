import Collatz.FourRise.Lookup
import Lean

/-!
# Candidate directory generator

The elaborator produces only natural number literals. Validation
uses checkInv and checkKeys on the result. No correctness assumption
about the generator or the number of rows is needed.
-/
namespace Collatz.FourRise
open Lean Elab Term

/-- Pack low slots first, in a balanced tree of shifts. -/
private def pack (bits : Nat) (values : Array Nat) : Nat := Id.run do
  let mut vals := values
  let mut width := bits
  for _ in [0:values.size] do
    if vals.size ≤ 1 then break
    let mut dst := #[]
    for j in [0:vals.size:2] do
      dst := dst.push (vals[j]! + (vals[j+1]?.getD 0 <<< width))
    vals := dst
    width := 2*width
  return vals[0]?.getD 0

private def makeTable (N B w drop : Nat) : Data := Id.run do
  let k := B+2
  let P := N+k
  let big := 2^P
  let inv3 := (1 + (if P%2 == 0 then 2 else 1)*big) / 3
  let mut num := 1
  let mut data := #[]
  for _ in [0:k] do
    data := data.push num
    num := (2*inv3*num)%big
  let m := 2^w
  let mut bins : Array (List Nat) := Array.replicate (m >>> drop) []
  let mut flags : Array Nat := Array.replicate ((m+255)/256) 0
  let mut keys := #[0]
  for b in [3:k] do
    for i in [0:k-b] do
      keys := keys.push ((data[b]!*(2^(i+1)-1))%(2^k))
  for c in keys do
    let i := c >>> (k-w)
    for j in [i,(i+1)%m] do
      flags := flags.modify (j >>> 8) fun z => z ||| (1 <<< (j &&& 255))
      let row := j >>> drop
      if j == i || row != (i >>> drop) then
        bins := bins.modify row (fun l => c :: l)
  let mut values := #[]
  let mut slots := #[]
  for l in bins do
    slots := slots.push (if l.isEmpty then 0 else (values.size*k) * 1024 + l.length)
    for c in l do
      values := values.push c
  return ⟨pack P data, pack 256 flags, pack 40 slots, pack k values, drop⟩

elab "fourData% " n:num b:num w:num d:num : term => do
  let t := makeTable n.getNat b.getNat w.getNat d.getNat
  return mkApp5 (.const ``Data.mk []) (mkRawNatLit t.inv) (mkRawNatLit t.present)
    (mkRawNatLit t.offsets) (mkRawNatLit t.values) (mkRawNatLit t.drop)

end Collatz.FourRise
