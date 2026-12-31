import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 73 of 171 (112 runs). -/

namespace Collatz.Floor42.Part073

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
  368, 367, 0, 0, 550, 564, 365, 352, 0, 589, 0, 539, 745, 745, 0, 0, 532, 535, 526, 561, 0, 0,
  369, 380, 363, 345, 0, 0, 373, 366, 351, 362, 0, 0, 549, 542, 0, 347, 350, 534, 0, 562, 0, 351,
  373, 0, 365, 372, 363, 0, 354, 537, 547, 0, 0, 752, 783, 544, 0, 543, 0, 519, 546, 530, 0, 531,
  359, 366, 0, 0, 368, 356, 374, 0, 352, 546, 549, 0, 0, 533, 553, 733, 0, 748, 0, 378, 361, 549,
  0, 527, 354, 361, 0, 376, 0, 370, 549, 560, 0, 0, 363, 362, 531, 0, 540, 715, 728, 0, 0, 542,
  543, 364, 0, 365, 551, 543, 0, 0, 737, 734, 917, 0, 914, 745, 723, 0, 0, 743, 714, 553, 0, 545,
  362, 363, 0, 0, 522, 585, 536, 543, 0, 0, 738, 734, 535, 0, 545, 362, 397, 0, 0, 545, 544, 394,
  0, 378, 354, 348, 0, 0, 367, 354, 546, 0, 534, 360, 365, 0]

theorem paths_eq : openPaths subDepth (top 73) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 73) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 6 9 12 13 16 18 22 25 30 34 37 39 43 47 51 55 56 57 61 63 66 71 75 79
  81 83 86 89 91 96 100 102 105 106 109 111 114 118 119 120 122 123 124 127
  128 129 132 136 138 142 143 144 147 151 153 157 162 165 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 73) :=
  covered_of_runs_from hV (top_valid 73) paths_eq (by decide) (by decide)
    (fun i hi => a60 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part073
