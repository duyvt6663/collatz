import Collatz.FourRise.Size532.Boundary
import Collatz.FourRise.SliceIndex

/-!
# A compressed table for the four-rise calculation

Each 20-bit entry stores the two small indices of a key. We retain all
indices starting at b = 3, including in the shifted searches where the
sum of the first three normalized rises can be small. The lifted inverse
powers are shared across windows. The kernel checks both possible bins
and reconstructs the key for every entry it needs.
-/
namespace Collatz.FourRise.Dyadic.Compact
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
  let mut keys := #[(0,0)]
  for b in [3:k] do
    for i in [0:k-b] do
      keys := keys.push ((data[b]!*(2^(i+1)-1))%(2^k), b+1024*(i+1))
  for (c,code) in keys do
    let i := c >>> (k-w)
    for j in [i,(i+1)%m] do
      flags := flags.modify (j >>> 8) fun z => z ||| (1 <<< (j &&& 255))
      let row := j >>> drop
      if j == i || row != (i >>> drop) then
        bins := bins.modify row (fun l => code :: l)
  let mut values := #[]
  let mut slots := #[]
  for l in bins do
    slots := slots.push (if l.isEmpty then 0 else (values.size*20) * 1024 + l.length)
    for c in l do
      values := values.push c
  return ⟨pack P data, pack 256 flags, pack 40 slots, pack 20 values, drop⟩

elab "codeData% " n:num b:num w:num d:num : term => do
  let t := makeTable n.getNat b.getNat w.getNat d.getNat
  return mkApp5 (.const ``Data.mk []) (mkRawNatLit t.inv) (mkRawNatLit t.present)
    (mkRawNatLit t.offsets) (mkRawNatLit t.values) (mkRawNatLit t.drop)


end Collatz.FourRise.Dyadic.Compact
