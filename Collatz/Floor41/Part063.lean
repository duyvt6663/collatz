import Collatz.Floor41.Defs

/-! Packed sieve from `2 ^ 40` to `2 ^ 41`: generated kernel checks, node 63 of 93 (68 runs). -/

namespace Collatz.Floor41.Part063

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor41

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 320, 192, 448, 32, 288, 160, 416, 96, 352, 224, 480, 48, 304, 176, 432, 240, 496, 24, 152,
  408, 88, 344, 56, 312, 184, 84, 212, 468, 52, 308, 436, 244, 500]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 650, 663, 458, 0, 455, 439, 440, 0, 0, 263, 254, 432, 0, 451, 256, 265, 0, 0, 452, 439, 659,
  0, 649, 876, 837, 0, 0, 655, 698, 452, 0, 434, 652, 646, 0, 457, 428, 0, 0, 663, 677, 267, 0,
  272, 453, 454, 0, 464, 461, 0, 0, 294, 258, 431, 444, 0, 441, 0, 485, 634, 638, 0, 0, 276, 256,
  447, 0, 458, 267, 0, 257, 435, 438, 0, 0, 268, 263, 271, 250, 0, 432, 0, 439, 254, 255, 0, 0,
  477, 427, 651, 0, 671, 0, 441, 449, 0, 454, 441, 281, 0, 273]

theorem paths_eq : openPaths subDepth (top 63) = paths := by decide +kernel

theorem paths_len : paths.length = 34 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 63) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 5 7 12 16 21 23 24 25 28 29 32 34 37 41 44 46 49 54 57 60 61 65 68 72
  77 81 85 90 92 95 98 102

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 63) :=
  covered_of_runs_from hV (top_valid 63) paths_eq (by decide) (by decide)
    (fun i hi => a33 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor41.Part063
