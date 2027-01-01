import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 94 of 171 (112 runs). -/

namespace Collatz.Floor42.Part094

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  32, 288, 160, 416, 96, 224, 480, 16, 144, 400, 80, 336, 208, 464, 48, 304, 176, 432, 112, 368,
  240, 496, 24, 280, 152, 408, 88, 344, 472, 120, 248, 504, 140, 396, 76, 332, 204, 44, 300, 428,
  28, 284, 156, 476, 170, 362, 234, 490, 26, 282, 410, 90, 346, 122, 250, 506]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  536, 545, 0, 0, 351, 367, 762, 0, 756, 552, 532, 0, 0, 372, 341, 375, 357, 0, 0, 542, 549, 343,
  0, 356, 0, 340, 362, 547, 0, 549, 732, 732, 0, 0, 537, 541, 372, 0, 360, 556, 558, 0, 0, 736,
  743, 539, 0, 539, 775, 749, 0, 0, 903, 932, 525, 0, 545, 729, 762, 0, 0, 530, 539, 385, 0, 355,
  0, 756, 744, 549, 0, 602, 350, 364, 0, 0, 573, 558, 362, 0, 381, 544, 580, 0, 369, 0, 356, 0,
  357, 345, 386, 351, 0, 0, 539, 541, 537, 540, 0, 0, 357, 351, 525, 0, 554, 730, 734, 0, 0, 534,
  531, 364, 382, 0, 0, 543, 550, 375, 372, 0, 539, 0, 543, 390, 370, 0, 0, 358, 376, 352, 402, 0,
  366, 369, 0, 345, 351, 0, 0, 562, 533, 345, 0, 362, 721, 755, 0, 0, 528, 536, 533, 535, 0, 0,
  367, 356, 552, 0, 530, 368, 349, 0, 350, 0, 364, 554, 551, 0]

theorem paths_eq : openPaths subDepth (top 94) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 94) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 6 8 9 13 16 20 23 27 30 31 34 36 39 43 44 45 48 49 52 53 54 57 58 61
  63 67 68 69 72 76 78 81 84 89 94 96 100 102 105 106 109 111 115 117 120 123
  128 132 136 140 143 145 148 150 154 156 159 164 166 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 94) :=
  covered_of_runs_from hV (top_valid 94) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part094
