import Collatz.Floor41.Defs

/-! Packed sieve from `2 ^ 40` to `2 ^ 41`: generated kernel checks, node 17 of 93 (68 runs). -/

namespace Collatz.Floor41.Part017

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor41

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  75, 331, 459, 299, 171, 427, 107, 363, 39, 295, 167, 423, 103, 359, 23, 279, 151, 407, 87, 343,
  215, 471, 55, 311, 183, 439, 15, 271, 399, 207, 463, 47, 175, 431]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 448, 430, 267, 0, 247, 0, 272, 264, 441, 442, 0, 0, 673, 660, 437, 0, 442, 449, 463, 0, 0,
  256, 272, 0, 263, 273, 468, 0, 437, 675, 653, 0, 0, 434, 460, 479, 0, 452, 254, 262, 0, 445, 441,
  0, 0, 663, 641, 254, 0, 273, 452, 436, 0, 0, 441, 451, 644, 0, 664, 639, 650, 0, 0, 841, 876,
  462, 0, 479, 263, 251, 0, 0, 433, 455, 674, 0, 666, 0, 430, 454, 669, 0, 660, 0, 468, 448, 0,
  458, 447, 253, 0, 260, 271, 260, 0, 438, 0, 464, 262, 248, 0]

theorem paths_eq : openPaths subDepth (top 17) = paths := by decide +kernel

theorem paths_len : paths.length = 34 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 17) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 9 13 14 17 19 25 29 31 35 38 42 46 47 50 52 56 59 60 61 64 65 66 69 74
  77 80 83 86 89 93 98 102

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 17) :=
  covered_of_runs_from hV (top_valid 17) paths_eq (by decide) (by decide)
    (fun i hi => a33 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor41.Part017
