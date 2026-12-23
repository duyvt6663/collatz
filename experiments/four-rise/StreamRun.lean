import Collatz.FourRise.Stream

/-!
Compile and run the same Boolean expression as Stream.check. All tables
are rebuilt from N, B and two tuning parameters. The output is a
computation report, separate from the kernel proofs of individual caps.
-/
open Collatz.FourRise.Stream

private def makeTable (n b w drop : Nat) : Table := Id.run do
  let k := b+2
  let p := n+k
  let big := 2^p
  let inv3 := (1 + (if p%2 == 0 then 2 else 1)*big) / 3
  let mut inv := #[]
  let mut power := 1
  for _ in [0:k] do
    inv := inv.push power
    power := (2*inv3*power)%big
  let m := 2^w
  let mut bins : Array (List Nat) := Array.replicate (m >>> drop) []
  let mut flags := ByteArray.emptyWithCapacity ((m+7)/8)
  for _ in [0:(m+7)/8] do
    flags := flags.push 0
  -- Include the zero tail and all clipped positive fall lengths.
  let mut tails := #[0]
  for i in [3:k] do
    let u := inv[i]!
    for j in [0:k-i] do
      tails := tails.push ((u*(2^(j+1)-1))%(2^k))
  for c in tails do
    let i := c >>> (k-w)
    let mut last := bins.size
    for j in [i,(i+1)%m,(i+2)%m] do
      let off := j >>> 3
      let old := flags[off]!
      flags := flags.set! off (old ||| (UInt8.ofNat (1 <<< (j &&& 7))))
      let bin := j >>> drop
      if bin != last then
        bins := bins.modify bin (fun l => c :: l)
        last := bin
  return ⟨inv, flags, bins, drop⟩

def main (args : List String) : IO UInt32 := do
  let grid := [(74,89,19,6), (78,91,17,4), (125,144,22,7), (203,223,23,7),
    (333,354,24,7), (532,554,25,6), (852,879,28,8)]
  let mut count := 0
  for (n,b,w,d) in grid do
    if args.isEmpty || args.contains (toString n) then
      let t := makeTable n b w d
      let r := b+2-w
      let accepted := check t n b r
      IO.println s!"N={n} B={b} r={r} check={accepted}"
      (← IO.getStdout).flush
      if !accepted then return 1
      count := count+1
  if !args.isEmpty && args.length != count then
    IO.eprintln "Expected distinct grid exponents or no arguments."
    return 2
  return 0
