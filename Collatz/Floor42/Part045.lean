import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 45 of 171 (112 runs). -/

namespace Collatz.Floor42.Part045

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  9, 265, 393, 201, 25, 281, 153, 57, 313, 441, 121, 377, 5, 261, 133, 389, 69, 325, 197, 357, 229,
  485, 13, 269, 141, 397, 333, 205, 461, 29, 285, 157, 413, 93, 349, 221, 477, 61, 317, 189, 445,
  125, 381, 253, 7, 263, 135, 71, 327, 359, 231, 487, 407, 87, 215, 471]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  347, 375, 0, 0, 552, 535, 360, 367, 0, 355, 368, 0, 0, 552, 535, 385, 0, 363, 354, 348, 0, 747,
  759, 0, 0, 563, 543, 532, 533, 0, 0, 374, 372, 546, 0, 530, 556, 0, 548, 727, 739, 0, 0, 532,
  537, 364, 0, 351, 568, 551, 0, 0, 348, 376, 355, 0, 360, 353, 355, 0, 0, 530, 539, 354, 0, 355,
  0, 365, 355, 543, 0, 547, 547, 528, 0, 0, 754, 744, 353, 364, 0, 0, 570, 550, 352, 0, 350, 536,
  0, 537, 736, 722, 0, 0, 931, 923, 749, 0, 752, 746, 740, 0, 0, 536, 553, 363, 0, 369, 544, 546,
  0, 0, 533, 564, 746, 0, 746, 551, 556, 0, 0, 359, 355, 537, 0, 538, 382, 376, 0, 0, 352, 357, 0,
  567, 553, 740, 0, 754, 538, 562, 0, 568, 0, 552, 383, 385, 0, 372, 0, 358, 558, 575, 0, 0, 351,
  362, 380, 0, 346, 345, 350, 0, 358, 0, 377, 548, 530, 0]

theorem paths_eq : openPaths subDepth (top 45) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 45) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 6 10 14 17 21 22 25 27 31 33 36 39 40 43 45 48 52 56 61 63 68 71 73 76
  77 79 83 86 89 90 91 94 95 96 98 99 100 103 105 108 112 114 116 117 121 123
  126 131 134 135 137 138 141 144 149 151 155 159 164 166 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 45) :=
  covered_of_runs_from hV (top_valid 45) paths_eq (by decide) (by decide)
    (fun i hi => a62 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part045
