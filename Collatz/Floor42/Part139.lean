import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 139 of 171 (112 runs). -/

namespace Collatz.Floor42.Part139

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  417, 97, 225, 481, 17, 273, 145, 81, 337, 369, 241, 497, 37, 165, 421, 101, 357, 229, 485, 21,
  277, 149, 405, 85, 341, 469, 53, 309, 181, 437, 117, 373, 245, 501, 29, 285, 413, 93, 349, 221,
  477, 61, 189, 445, 303, 175, 431, 111, 31, 287, 351, 223, 479, 63, 191, 447]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  359, 0, 344, 380, 358, 0, 368, 0, 355, 567, 546, 0, 0, 541, 526, 734, 0, 714, 520, 563, 0, 542,
  0, 546, 353, 354, 0, 360, 0, 363, 543, 537, 0, 0, 345, 359, 400, 355, 0, 363, 0, 398, 553, 544,
  0, 0, 729, 734, 554, 0, 533, 353, 358, 0, 0, 555, 545, 734, 0, 749, 542, 542, 0, 0, 362, 378,
  545, 0, 531, 353, 348, 0, 0, 546, 539, 381, 383, 0, 0, 557, 540, 756, 0, 730, 553, 524, 0, 0,
  362, 349, 747, 0, 729, 910, 905, 0, 0, 556, 523, 741, 0, 741, 0, 349, 363, 534, 0, 544, 0, 359,
  377, 345, 0, 348, 531, 546, 0, 0, 536, 546, 751, 0, 729, 387, 350, 0, 381, 0, 361, 587, 537, 0,
  373, 0, 373, 567, 538, 0, 0, 359, 359, 366, 0, 359, 361, 358, 0, 0, 555, 561, 542, 0, 561, 533,
  560, 0, 0, 736, 756, 357, 0, 363, 0, 352, 373, 543, 0, 571]

theorem paths_eq : openPaths subDepth (top 139) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 139) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 9 13 15 17 18 21 24 29 31 35 39 42 46 47 48 51 55 57 59 60 64 66 69 73
  75 79 81 83 84 88 90 92 93 94 97 99 101 104 107 110 114 118 120 122 124 129
  132 135 139 143 148 150 153 157 158 161 165 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 139) :=
  covered_of_runs_from hV (top_valid 139) paths_eq (by decide) (by decide)
    (fun i hi => a59 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part139
