import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 74 of 171 (112 runs). -/

namespace Collatz.Floor42.Part074

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  265, 137, 393, 73, 25, 153, 409, 313, 185, 441, 249, 505, 331, 203, 459, 43, 299, 107, 235, 491,
  59, 187, 443, 379, 23, 151, 407, 55, 311, 183, 439, 375, 247, 503, 15, 271, 143, 399, 79, 335,
  207, 463, 47, 303, 431, 111, 367, 239, 495, 63, 319, 191, 447, 127, 383, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 374, 357, 529, 0, 535, 373, 350, 0, 0, 356, 349, 0, 377, 374, 342, 364, 0, 0, 535, 536, 0,
  535, 525, 542, 0, 549, 741, 723, 0, 545, 536, 0, 0, 356, 343, 0, 363, 363, 538, 0, 545, 366, 356,
  0, 0, 556, 527, 362, 0, 344, 542, 0, 542, 0, 754, 761, 598, 0, 537, 379, 0, 370, 0, 353, 361,
  552, 0, 542, 0, 347, 360, 368, 0, 358, 0, 363, 367, 573, 0, 551, 0, 370, 360, 548, 0, 533, 552,
  539, 0, 0, 718, 753, 362, 373, 0, 0, 550, 529, 358, 0, 343, 523, 542, 0, 0, 759, 753, 539, 0,
  542, 363, 372, 0, 0, 754, 746, 896, 0, 931, 551, 540, 0, 0, 745, 789, 351, 0, 344, 556, 553, 0,
  371, 0, 362, 356, 371, 0, 0, 544, 539, 548, 0, 524, 756, 772, 0, 744, 727, 0, 0, 540, 542, 366,
  0, 374, 543, 547, 0, 0, 357, 343, 568, 0, 543, 0, 359, 377]

theorem paths_eq : openPaths subDepth (top 74) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 74) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 6 11 15 19 22 24 27 28 30 34 38 41 43 47 50 53 55 56 57 60 65 68 71 76
  78 82 84 87 91 92 94 98 101 103 106 107 108 111 115 116 117 119 120 124 125
  128 130 134 139 141 144 145 147 148 151 153 156 160 162 166 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 74) :=
  covered_of_runs_from hV (top_valid 74) paths_eq (by decide) (by decide)
    (fun i hi => a62 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part074
