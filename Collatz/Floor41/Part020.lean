import Collatz.Floor41.Defs

/-! Packed sieve from `2 ^ 40` to `2 ^ 41`: generated kernel checks, node 20 of 93 (68 runs). -/

namespace Collatz.Floor41.Part020

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor41

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  280, 152, 408, 88, 344, 56, 312, 440, 4, 260, 132, 388, 68, 324, 196, 452, 36, 292, 164, 420, 20,
  276, 148, 404, 84, 340, 28, 156, 412, 188, 444, 380, 252, 508]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 456, 438, 644, 0, 631, 436, 460, 0, 0, 464, 434, 256, 0, 266, 447, 0, 448, 263, 262, 0, 264,
  0, 260, 0, 435, 437, 681, 0, 655, 259, 281, 0, 0, 446, 432, 471, 0, 431, 681, 663, 0, 0, 658,
  643, 861, 0, 848, 459, 448, 0, 0, 257, 247, 461, 0, 442, 659, 655, 0, 251, 0, 245, 471, 467, 0,
  0, 635, 638, 463, 0, 433, 437, 437, 0, 0, 255, 257, 0, 275, 254, 429, 457, 0, 0, 262, 256, 450,
  0, 449, 270, 260, 0, 452, 0, 432, 654, 662, 0, 0, 426, 427]

theorem paths_eq : openPaths subDepth (top 20) = paths := by decide +kernel

theorem paths_len : paths.length = 34 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 20) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 5 7 11 15 19 25 27 29 31 36 39 40 43 44 45 47 48 52 56 58 63 67 68 71
  73 79 82 87 90 95 97 101 102

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 20) :=
  covered_of_runs_from hV (top_valid 20) paths_eq (by decide) (by decide)
    (fun i hi => a34 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor41.Part020
