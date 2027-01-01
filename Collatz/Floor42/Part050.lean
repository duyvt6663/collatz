import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 50 of 171 (112 runs). -/

namespace Collatz.Floor42.Part050

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 256, 128, 64, 320, 192, 448, 288, 160, 416, 264, 136, 392, 72, 328, 200, 456, 24, 280, 152,
  408, 88, 344, 216, 472, 56, 312, 184, 120, 376, 248, 504, 132, 324, 196, 452, 84, 212, 468, 52,
  308, 372, 244, 500, 2, 258, 66, 194, 450, 290, 162, 418, 18, 146, 402, 338]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  584, 554, 0, 0, 358, 364, 375, 0, 362, 0, 576, 558, 359, 0, 353, 727, 716, 0, 0, 538, 523, 350,
  373, 0, 0, 534, 552, 350, 0, 344, 344, 343, 0, 0, 547, 547, 373, 0, 367, 567, 542, 0, 0, 721,
  763, 565, 0, 566, 348, 353, 0, 745, 769, 0, 0, 546, 578, 371, 0, 353, 552, 542, 0, 0, 940, 904,
  731, 0, 758, 759, 756, 0, 0, 570, 544, 528, 0, 543, 363, 362, 0, 0, 358, 351, 521, 539, 0, 0,
  353, 349, 735, 0, 743, 526, 534, 0, 359, 379, 0, 387, 354, 0, 0, 534, 551, 380, 0, 351, 368, 352,
  0, 376, 0, 401, 559, 557, 0, 0, 380, 363, 573, 0, 538, 525, 559, 0, 0, 543, 540, 757, 0, 736,
  539, 0, 546, 373, 360, 0, 547, 559, 0, 738, 0, 726, 557, 552, 0, 388, 0, 364, 548, 540, 0, 0,
  355, 370, 359, 371, 0, 356, 0, 357, 527, 546, 0, 347, 0, 385]

theorem paths_eq : openPaths subDepth (top 50) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 50) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 8 11 14 16 19 21 25 27 31 35 38 40 43 44 45 48 51 52 55 57 60 64 65 66
  68 69 70 73 75 78 83 85 89 92 93 96 100 104 107 111 114 118 120 123 127 129
  131 132 135 138 141 143 144 147 150 154 157 162 165 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 50) :=
  covered_of_runs_from hV (top_valid 50) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part050
