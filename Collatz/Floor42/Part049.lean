import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 49 of 171 (112 runs). -/

namespace Collatz.Floor42.Part049

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  420, 100, 228, 484, 20, 276, 148, 84, 340, 372, 244, 500, 18, 274, 146, 402, 82, 338, 210, 370,
  242, 498, 266, 138, 394, 74, 330, 202, 458, 42, 298, 170, 426, 106, 362, 234, 490, 26, 282, 154,
  410, 346, 218, 474, 134, 390, 70, 326, 454, 38, 294, 166, 22, 278, 406, 214]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 352, 351, 366, 0, 346, 0, 364, 358, 554, 0, 547, 569, 534, 0, 0, 733, 743, 541, 0, 532, 0,
  561, 554, 356, 0, 346, 0, 359, 368, 550, 0, 541, 376, 357, 0, 0, 546, 549, 751, 0, 733, 548, 534,
  0, 0, 345, 369, 568, 0, 543, 372, 361, 0, 0, 360, 347, 362, 0, 347, 563, 569, 0, 0, 366, 352,
  346, 362, 0, 0, 539, 529, 351, 0, 430, 537, 551, 0, 0, 780, 729, 551, 0, 540, 351, 362, 0, 0,
  531, 544, 733, 0, 728, 927, 915, 0, 0, 754, 747, 726, 0, 740, 555, 549, 0, 0, 347, 348, 557, 0,
  559, 382, 356, 0, 0, 550, 543, 540, 0, 532, 760, 741, 0, 367, 0, 382, 560, 538, 0, 0, 381, 352,
  359, 352, 0, 0, 573, 557, 752, 0, 740, 553, 539, 0, 540, 0, 543, 536, 551, 0, 0, 351, 391, 351,
  0, 363, 346, 0, 351, 545, 560, 0, 366, 0, 357, 353, 0, 373]

theorem paths_eq : openPaths subDepth (top 49) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 49) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 9 12 16 17 18 22 24 29 32 34 38 39 41 42 46 48 51 56 60 64 67 71 74 76
  79 80 81 84 88 90 92 93 94 97 98 99 101 102 106 108 111 115 117 120 121 125
  127 131 136 138 140 141 144 147 151 155 159 162 167 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 49) :=
  covered_of_runs_from hV (top_valid 49) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part049
