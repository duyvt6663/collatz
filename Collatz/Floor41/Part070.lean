import Collatz.Floor41.Defs

/-! Packed sieve from `2 ^ 40` to `2 ^ 41`: generated kernel checks, node 70 of 93 (68 runs). -/

namespace Collatz.Floor41.Part070

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor41

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  74, 330, 458, 298, 170, 426, 106, 362, 38, 294, 166, 422, 102, 358, 22, 278, 150, 406, 86, 342,
  214, 470, 54, 310, 182, 438, 14, 270, 398, 206, 462, 46, 174, 430]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  454, 437, 0, 0, 257, 263, 254, 271, 0, 456, 0, 444, 644, 653, 0, 0, 437, 442, 438, 0, 470, 262,
  263, 0, 260, 264, 0, 0, 448, 468, 676, 0, 667, 458, 458, 0, 0, 452, 437, 257, 0, 269, 452, 0,
  443, 646, 653, 0, 0, 257, 257, 437, 0, 478, 441, 457, 0, 0, 647, 666, 659, 0, 628, 852, 859, 0,
  0, 479, 429, 245, 0, 263, 437, 433, 0, 0, 648, 658, 437, 449, 0, 0, 646, 651, 437, 432, 0, 453,
  441, 0, 0, 294, 254, 259, 0, 261, 0, 444, 431, 257, 0, 261]

theorem paths_eq : openPaths subDepth (top 70) = paths := by decide +kernel

theorem paths_len : paths.length = 34 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 70) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 9 12 13 17 20 24 29 32 34 38 42 45 46 50 53 55 59 60 62 63 64 67 71 76
  77 79 83 85 88 93 98 102

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 70) :=
  covered_of_runs_from hV (top_valid 70) paths_eq (by decide) (by decide)
    (fun i hi => a33 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor41.Part070
