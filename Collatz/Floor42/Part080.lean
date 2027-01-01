import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 80 of 171 (112 runs). -/

namespace Collatz.Floor42.Part080

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  1, 257, 385, 33, 289, 161, 97, 353, 433, 113, 241, 497, 35, 291, 419, 227, 147, 403, 83, 339,
  467, 51, 307, 179, 39, 295, 167, 423, 359, 231, 487, 279, 151, 407, 87, 343, 215, 471, 55, 311,
  183, 439, 119, 375, 247, 503, 31, 287, 159, 415, 95, 351, 223, 383, 255, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  366, 0, 361, 536, 531, 0, 347, 0, 361, 0, 530, 527, 744, 0, 731, 540, 535, 0, 543, 0, 531, 366,
  362, 0, 386, 0, 362, 381, 352, 0, 354, 0, 367, 557, 534, 0, 350, 353, 0, 0, 534, 546, 358, 369,
  0, 353, 361, 0, 0, 360, 364, 543, 0, 554, 737, 735, 0, 0, 541, 533, 548, 550, 0, 0, 545, 580,
  365, 0, 372, 343, 356, 0, 0, 359, 355, 539, 0, 537, 542, 548, 0, 0, 748, 781, 343, 346, 0, 0,
  556, 538, 340, 0, 369, 0, 372, 367, 536, 0, 540, 354, 369, 0, 0, 543, 558, 759, 0, 738, 552, 563,
  0, 0, 350, 349, 547, 0, 551, 762, 719, 0, 0, 917, 940, 714, 0, 742, 762, 771, 0, 0, 528, 520,
  380, 0, 381, 554, 537, 0, 533, 0, 548, 740, 750, 0, 0, 566, 553, 359, 0, 348, 562, 536, 0, 0,
  353, 347, 357, 0, 381, 346, 371, 0, 0, 569, 551, 353, 0, 363]

theorem paths_eq : openPaths subDepth (top 80) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 80) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 6 10 12 14 15 18 21 26 30 33 36 40 42 46 51 54 55 58 60 64 66 70 75 78
  82 83 85 89 92 96 99 103 105 107 108 112 114 117 118 121 122 123 125 126 127
  130 132 135 138 141 142 145 147 150 154 158 163 165 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 80) :=
  covered_of_runs_from hV (top_valid 80) paths_eq (by decide) (by decide)
    (fun i hi => a60 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part080
