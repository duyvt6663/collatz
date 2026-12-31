import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 29 of 171 (112 runs). -/

namespace Collatz.Floor42.Part029

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 192, 448, 32, 288, 352, 224, 480, 304, 176, 432, 112, 418, 98, 226, 482, 18, 274, 146, 82,
  338, 370, 242, 498, 38, 166, 422, 102, 358, 230, 486, 22, 278, 150, 406, 86, 342, 470, 54, 310,
  182, 438, 118, 374, 246, 502, 30, 286, 414, 94, 350, 222, 478, 62, 190, 446]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 353, 363, 365, 378, 0, 0, 521, 543, 361, 0, 348, 557, 550, 0, 0, 532, 536, 525, 0, 544, 753,
  717, 0, 0, 355, 362, 527, 0, 540, 368, 358, 0, 0, 360, 353, 0, 382, 361, 359, 0, 367, 0, 361,
  382, 552, 0, 550, 553, 561, 0, 0, 739, 721, 572, 0, 535, 0, 535, 537, 350, 0, 352, 0, 365, 366,
  533, 0, 552, 340, 382, 0, 363, 0, 350, 0, 369, 363, 598, 0, 531, 750, 751, 0, 0, 531, 560, 351,
  0, 361, 538, 548, 0, 0, 745, 750, 554, 0, 564, 379, 356, 0, 0, 541, 547, 353, 0, 364, 534, 555,
  0, 368, 0, 358, 536, 566, 0, 0, 753, 729, 533, 0, 529, 362, 350, 0, 0, 743, 749, 902, 0, 894,
  546, 534, 0, 0, 725, 757, 360, 353, 0, 0, 544, 556, 364, 348, 0, 0, 350, 350, 551, 0, 553, 568,
  574, 0, 0, 724, 719, 367, 0, 348, 0, 360, 352, 550, 0, 542]

theorem paths_eq : openPaths subDepth (top 29) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 29) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 8 11 13 17 20 21 22 26 29 31 37 41 45 48 52 53 54 58 60 65 68 70 76 78
  81 82 85 87 90 94 95 96 99 103 105 108 111 114 118 119 120 123 127 128 129
  131 132 136 137 139 143 145 150 153 157 158 161 165 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 29) :=
  covered_of_runs_from hV (top_valid 29) paths_eq (by decide) (by decide)
    (fun i hi => a60 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part029
