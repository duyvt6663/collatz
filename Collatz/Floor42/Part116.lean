import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 116 of 171 (112 runs). -/

namespace Collatz.Floor42.Part116

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  16, 272, 400, 48, 304, 176, 432, 112, 368, 240, 8, 264, 136, 392, 72, 328, 200, 456, 296, 168,
  424, 104, 360, 232, 488, 56, 312, 184, 440, 376, 248, 504, 68, 324, 196, 164, 420, 100, 356, 484,
  52, 308, 436, 244, 2, 258, 130, 450, 18, 274, 402, 50, 306, 178, 114, 370]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 358, 358, 538, 0, 546, 0, 368, 398, 538, 568, 0, 0, 753, 734, 542, 0, 544, 359, 368, 0, 0,
  563, 568, 414, 0, 361, 358, 345, 0, 557, 0, 549, 353, 353, 0, 0, 757, 752, 530, 0, 545, 524, 553,
  0, 0, 776, 763, 940, 0, 935, 715, 744, 0, 349, 0, 364, 551, 544, 0, 0, 346, 351, 542, 0, 570,
  742, 740, 0, 0, 537, 525, 360, 0, 368, 365, 0, 359, 544, 563, 0, 0, 534, 538, 742, 0, 717, 0,
  357, 357, 539, 0, 550, 374, 356, 0, 535, 0, 559, 369, 352, 0, 0, 347, 354, 369, 0, 369, 536, 523,
  0, 0, 743, 735, 558, 0, 596, 0, 543, 543, 0, 357, 376, 552, 0, 529, 0, 365, 377, 0, 358, 350,
  549, 0, 549, 350, 356, 0, 0, 352, 356, 365, 361, 0, 388, 363, 0, 0, 549, 535, 378, 371, 0, 567,
  0, 541, 731, 747, 0, 0, 546, 532, 538, 540, 0, 0, 362, 347]

theorem paths_eq : openPaths subDepth (top 116) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 116) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 7 9 13 14 15 18 22 24 28 32 34 38 39 42 46 47 48 50 51 52 56 58 62 65
  66 67 70 72 77 79 83 84 86 89 92 94 98 100 105 108 112 113 114 118 121 123
  127 131 134 136 141 145 149 151 155 156 157 160 162 166 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 116) :=
  covered_of_runs_from hV (top_valid 116) paths_eq (by decide) (by decide)
    (fun i hi => a62 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part116
