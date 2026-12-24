import Collatz.FourRise.SevenHeight

/-!
# Finite replays for seven rises below 2^30

For long prefixes the residue fixes the start up to a short list of
lifts. Work modulo 2^m, where m is at most 30. All powers and residues
come from the inverse table already checked for the 38-bit bound.
-/
namespace Collatz.FourRise.Seven

open Slice

set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Replay every lift of u below the input cutoff. -/
def lifts (m u : ℕ) : Bool :=
  every (fun j => replay 6 73 (u % 2^m + 2^m*j)) (2^(30-m))

def first (j : ℕ) : Bool := replay 6 73 (2^19*(j+1)-1)

noncomputable def second (i : ℕ) : Bool :=
  let a := i+1
  let A := Size38.table.get 91 a
  replay 6 73 (one 91 A % 2^30) &&
    every (fun j => lifts (min 30 (19+(j+1))) (low 91 A (j+1))) (30-(a+1))

/-- Beyond the short case there are at least 15 + 2 min(f,4)
odd steps in three rises and f even steps in the first two falls. -/
def bits (f : ℕ) : ℕ := min 30 (15 + 2 * min f 4 + f)

noncomputable def third (a c : ℕ) : Bool :=
  let A := Size38.table.get 91 a
  let S := Size38.table.get 91 (a+c)
  every (fun j =>
    let l := j+1
    replay 6 73 (base 91 A S l % 2^30) &&
      every (fun i => lifts (bits (l+(i+1))) (left 91 A S l (l+(i+1))))
        (30-(a+c+l+1))) (30-(a+c+1))

noncomputable def cell (i : ℕ) : Bool :=
  let a := i/17+1
  let c := i%17+1
  if a+c ≤ 18 then third a c else true

sliceCheck first count 2048 batchSize 128 as checkedFirst
sliceCheck second count 18 batchSize 1 as checkedSecond
sliceCheck cell count 289 batchSize 1 as checkedThird

end Collatz.FourRise.Seven
