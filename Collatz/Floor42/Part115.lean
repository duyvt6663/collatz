import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 115 of 171 (112 runs). -/

namespace Collatz.Floor42.Part115

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  32, 288, 160, 416, 96, 352, 224, 16, 272, 144, 80, 336, 208, 464, 48, 304, 176, 432, 112, 368,
  240, 496, 24, 280, 152, 408, 88, 216, 472, 120, 376, 248, 12, 268, 332, 204, 460, 44, 172, 428,
  284, 156, 412, 92, 298, 106, 362, 490, 26, 154, 410, 218, 474, 122, 378, 250]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 565, 524, 716, 0, 727, 541, 544, 0, 0, 369, 350, 562, 0, 542, 354, 408, 0, 0, 364, 373, 538,
  543, 0, 0, 362, 350, 397, 0, 365, 0, 554, 536, 363, 0, 351, 767, 746, 0, 0, 545, 543, 906, 0,
  918, 729, 732, 0, 0, 733, 750, 557, 0, 542, 389, 362, 0, 0, 532, 521, 526, 0, 531, 719, 747, 0,
  543, 0, 548, 388, 356, 0, 0, 751, 722, 557, 0, 542, 371, 352, 0, 370, 0, 363, 557, 545, 0, 547,
  0, 550, 371, 353, 0, 0, 345, 388, 367, 0, 347, 566, 550, 0, 0, 559, 548, 527, 0, 532, 738, 735,
  0, 0, 366, 357, 346, 370, 0, 0, 524, 538, 0, 371, 360, 527, 0, 525, 354, 372, 0, 0, 359, 369,
  353, 363, 0, 400, 357, 0, 0, 531, 533, 366, 389, 0, 0, 537, 573, 760, 735, 0, 0, 547, 522, 0,
  359, 369, 557, 0, 548, 0, 551, 538, 368, 0, 369, 365, 350, 0]

theorem paths_eq : openPaths subDepth (top 115) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 115) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 5 6 10 12 15 20 22 26 31 33 36 37 40 42 44 45 46 49 50 51 54 58 60 63
  64 66 69 73 74 75 78 83 85 89 91 96 99 103 105 108 109 113 118 121 123 126
  131 135 139 141 145 147 148 151 154 156 160 162 166 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 115) :=
  covered_of_runs_from hV (top_valid 115) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part115
