import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 23 of 171 (112 runs). -/

namespace Collatz.Floor42.Part023

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  8, 136, 392, 328, 280, 152, 408, 56, 184, 440, 248, 504, 4, 260, 132, 388, 324, 196, 452, 100,
  356, 484, 12, 268, 140, 396, 76, 332, 460, 28, 284, 156, 412, 92, 348, 220, 476, 60, 316, 188,
  444, 380, 252, 508, 262, 134, 390, 198, 454, 102, 358, 486, 22, 86, 342, 214]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  352, 0, 365, 0, 383, 367, 542, 0, 543, 0, 368, 349, 0, 344, 364, 541, 0, 561, 358, 351, 0, 544,
  0, 542, 0, 718, 715, 558, 0, 547, 355, 0, 354, 544, 545, 0, 0, 365, 372, 553, 0, 535, 533, 539,
  0, 0, 736, 733, 392, 348, 0, 0, 531, 576, 351, 0, 356, 0, 350, 363, 530, 0, 546, 0, 358, 369,
  743, 744, 0, 0, 536, 522, 364, 0, 357, 553, 546, 0, 0, 344, 353, 559, 0, 551, 0, 358, 362, 0,
  723, 740, 914, 0, 932, 536, 561, 0, 0, 747, 769, 529, 0, 555, 358, 382, 0, 0, 736, 735, 543, 0,
  529, 366, 361, 0, 0, 573, 544, 569, 0, 533, 722, 766, 0, 377, 0, 350, 537, 528, 0, 0, 352, 359,
  0, 539, 533, 556, 0, 540, 731, 760, 0, 539, 546, 0, 0, 353, 372, 353, 345, 0, 0, 568, 535, 357,
  352, 0, 0, 354, 369, 526, 0, 541, 364, 351, 0, 0, 371, 366]

theorem paths_eq : openPaths subDepth (top 23) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 23) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 8 11 15 18 21 25 26 27 30 33 37 39 42 46 47 49 53 56 60 64 66 67 70 72
  75 79 81 85 88 89 90 92 93 97 98 99 102 106 107 108 111 115 117 120 121 125
  127 131 134 137 138 139 141 145 148 152 154 159 162 167 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 23) :=
  covered_of_runs_from hV (top_valid 23) paths_eq (by decide) (by decide)
    (fun i hi => a62 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part023
