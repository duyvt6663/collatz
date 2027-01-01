import Collatz.Floor41.Defs

/-! Packed sieve from `2 ^ 40` to `2 ^ 41`: generated kernel checks, node 41 of 93 (68 runs). -/

namespace Collatz.Floor41.Part041

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor41

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  2, 258, 66, 322, 194, 354, 226, 482, 70, 326, 454, 294, 166, 422, 102, 358, 78, 334, 206, 462,
  46, 302, 174, 430, 110, 366, 238, 494, 62, 318, 190, 446, 254, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  444, 0, 449, 275, 267, 0, 680, 647, 0, 0, 447, 430, 433, 0, 439, 264, 261, 0, 0, 259, 285, 451,
  0, 440, 0, 435, 440, 250, 0, 251, 0, 265, 244, 444, 445, 0, 0, 648, 666, 454, 0, 448, 431, 432,
  0, 0, 262, 292, 452, 456, 0, 0, 647, 659, 256, 0, 258, 449, 430, 0, 0, 276, 260, 447, 0, 471,
  657, 646, 0, 0, 450, 438, 633, 0, 660, 858, 866, 0, 0, 635, 625, 428, 0, 434, 671, 0, 645, 475,
  445, 0, 0, 448, 430, 300, 0, 255, 252, 0, 259, 440, 472, 0]

theorem paths_eq : openPaths subDepth (top 41) = paths := by decide +kernel

theorem paths_len : paths.length = 34 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 41) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 6 7 11 14 19 23 26 31 34 38 41 43 48 52 53 56 61 65 67 71 74 75 76 79
  80 83 86 88 92 96 100 102

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 41) :=
  covered_of_runs_from hV (top_valid 41) paths_eq (by decide) (by decide)
    (fun i hi => a33 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor41.Part041
