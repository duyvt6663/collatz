import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 98 of 171 (112 runs). -/

namespace Collatz.Floor42.Part098

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  261, 133, 389, 197, 453, 101, 357, 485, 21, 85, 341, 213, 3, 259, 131, 387, 323, 195, 451, 99,
  355, 483, 11, 267, 139, 395, 75, 331, 459, 27, 283, 155, 411, 91, 347, 219, 475, 59, 315, 187,
  443, 379, 251, 507, 7, 135, 391, 327, 279, 151, 407, 55, 183, 439, 247, 503]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  540, 0, 532, 556, 541, 0, 0, 721, 714, 0, 535, 532, 372, 0, 362, 0, 370, 370, 546, 0, 549, 0,
  364, 364, 356, 0, 360, 570, 548, 0, 0, 360, 353, 360, 0, 350, 361, 0, 356, 555, 542, 0, 0, 543,
  544, 730, 0, 747, 0, 351, 350, 548, 0, 539, 343, 377, 0, 360, 0, 355, 556, 547, 0, 376, 0, 362,
  0, 733, 722, 559, 0, 586, 355, 351, 0, 0, 532, 535, 368, 0, 368, 524, 557, 0, 354, 0, 382, 725,
  0, 753, 907, 923, 0, 0, 544, 542, 733, 0, 751, 550, 542, 0, 0, 366, 346, 743, 0, 737, 556, 534,
  0, 0, 352, 353, 569, 0, 544, 548, 557, 0, 0, 733, 727, 360, 363, 0, 0, 553, 552, 356, 0, 366,
  350, 347, 0, 366, 0, 349, 529, 523, 0, 371, 0, 351, 383, 0, 363, 531, 546, 0, 0, 369, 354, 544,
  531, 0, 779, 0, 725, 550, 556, 0, 356, 359, 0, 0, 556, 540]

theorem paths_eq : openPaths subDepth (top 98) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 98) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 7 8 10 12 17 20 23 27 31 35 39 43 45 47 50 53 55 60 63 67 68 69 72 76
  78 81 84 87 89 90 91 94 96 98 99 103 105 107 108 112 114 117 121 122 124
  128 131 135 138 141 146 148 152 154 156 158 159 162 166 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 98) :=
  covered_of_runs_from hV (top_valid 98) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part098
