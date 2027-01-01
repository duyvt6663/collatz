import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 1 of 171 (112 runs). -/

namespace Collatz.Floor42.Part001

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  1, 257, 129, 385, 65, 321, 449, 33, 289, 161, 417, 97, 353, 225, 481, 17, 145, 401, 81, 337, 209,
  465, 9, 265, 393, 73, 329, 201, 457, 41, 169, 425, 397, 77, 205, 461, 349, 221, 477, 61, 317,
  125, 253, 509, 11, 267, 331, 203, 459, 43, 171, 427, 283, 155, 411, 91]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  756, 0, 717, 551, 537, 0, 0, 360, 367, 556, 0, 539, 352, 360, 0, 0, 559, 540, 375, 367, 0, 0,
  553, 543, 776, 0, 736, 550, 531, 0, 0, 337, 349, 726, 0, 744, 922, 927, 0, 0, 562, 538, 742, 0,
  741, 373, 373, 0, 358, 0, 358, 602, 559, 0, 0, 749, 762, 550, 0, 551, 351, 359, 0, 0, 552, 535,
  0, 354, 351, 533, 0, 551, 0, 353, 343, 351, 0, 353, 564, 559, 0, 0, 534, 544, 747, 0, 729, 374,
  366, 0, 361, 0, 351, 536, 539, 0, 359, 0, 356, 360, 363, 0, 354, 0, 365, 543, 551, 0, 360, 0,
  346, 548, 542, 0, 0, 343, 359, 544, 0, 535, 349, 348, 0, 536, 543, 0, 747, 0, 759, 546, 556, 0,
  353, 355, 0, 0, 532, 542, 548, 0, 546, 534, 552, 0, 0, 741, 732, 358, 0, 363, 0, 357, 364, 538,
  0, 558, 349, 0, 363, 579, 550, 0, 0, 362, 369, 347, 0, 345]

theorem paths_eq : openPaths subDepth (top 1) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 1) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 3 7 9 12 16 18 22 24 26 27 31 33 35 36 37 40 42 44 46 51 52 55 56 57
  60 64 67 69 73 77 79 83 84 86 88 93 96 100 105 108 111 115 117 120 123 126
  128 129 132 136 138 141 145 146 149 153 156 159 163 167 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 1) :=
  covered_of_runs_from hV (top_valid 1) paths_eq (by decide) (by decide)
    (fun i hi => a62 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part001
