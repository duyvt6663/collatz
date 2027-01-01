import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 131 of 171 (112 runs). -/

namespace Collatz.Floor42.Part131

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  9, 265, 137, 457, 25, 281, 409, 57, 313, 185, 121, 377, 75, 331, 203, 171, 427, 107, 363, 491,
  59, 315, 443, 251, 23, 279, 407, 55, 311, 183, 439, 119, 375, 247, 15, 271, 143, 399, 79, 335,
  207, 463, 303, 175, 431, 111, 367, 239, 495, 63, 319, 191, 447, 383, 255, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 543, 528, 351, 0, 356, 358, 387, 0, 383, 0, 375, 366, 0, 354, 546, 534, 0, 362, 0, 353, 0,
  543, 533, 740, 0, 739, 569, 546, 0, 543, 0, 528, 368, 358, 0, 0, 571, 537, 361, 0, 377, 376, 350,
  0, 0, 370, 358, 531, 0, 547, 742, 764, 0, 0, 564, 527, 545, 541, 0, 384, 356, 0, 0, 572, 539,
  357, 372, 0, 353, 363, 0, 358, 354, 0, 0, 543, 536, 398, 352, 0, 538, 0, 592, 748, 762, 0, 0,
  551, 555, 366, 0, 358, 547, 582, 0, 0, 342, 363, 379, 0, 355, 0, 548, 533, 356, 0, 363, 757, 723,
  0, 0, 531, 532, 542, 0, 557, 751, 730, 0, 0, 935, 933, 737, 0, 729, 0, 368, 348, 540, 0, 536,
  365, 352, 0, 0, 543, 550, 772, 0, 744, 527, 540, 0, 0, 364, 363, 0, 384, 371, 552, 0, 566, 547,
  561, 0, 0, 752, 724, 348, 354, 0, 0, 568, 542, 345, 0, 387]

theorem paths_eq : openPaths subDepth (top 131) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 131) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 7 12 15 18 22 24 26 27 30 33 37 39 43 48 51 52 55 57 60 64 66 70 76 78
  81 84 85 88 90 93 97 101 104 107 109 112 114 117 118 121 122 123 125 128 131
  133 137 138 140 141 145 149 152 154 157 158 160 164 167 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 131) :=
  covered_of_runs_from hV (top_valid 131) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part131
