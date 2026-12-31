import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 112 of 171 (112 runs). -/

namespace Collatz.Floor42.Part112

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  256, 128, 384, 64, 16, 144, 400, 304, 176, 432, 240, 496, 4, 260, 132, 388, 68, 324, 196, 20,
  276, 148, 404, 84, 340, 212, 468, 52, 308, 180, 436, 116, 244, 500, 92, 348, 220, 60, 188, 444,
  124, 380, 252, 508, 270, 78, 334, 462, 94, 350, 222, 190, 446, 126, 382, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  364, 368, 0, 0, 575, 538, 363, 0, 348, 351, 350, 0, 371, 353, 0, 354, 0, 355, 548, 545, 0, 539,
  535, 0, 0, 540, 542, 748, 0, 751, 553, 0, 525, 364, 366, 0, 537, 559, 0, 0, 751, 714, 525, 0,
  568, 356, 373, 0, 0, 535, 529, 360, 0, 374, 362, 353, 0, 0, 940, 938, 734, 0, 736, 797, 715, 0,
  0, 543, 549, 355, 0, 344, 533, 559, 0, 0, 528, 571, 721, 0, 736, 541, 531, 0, 0, 352, 357, 762,
  0, 750, 552, 534, 0, 0, 372, 358, 353, 347, 0, 0, 547, 541, 0, 568, 550, 353, 0, 375, 373, 355,
  0, 365, 0, 355, 0, 379, 373, 556, 0, 539, 763, 746, 0, 0, 547, 554, 363, 0, 362, 547, 530, 0,
  375, 0, 352, 366, 0, 367, 533, 555, 0, 349, 0, 369, 540, 550, 0, 0, 348, 370, 352, 0, 359, 363,
  371, 0, 0, 542, 533, 733, 0, 735, 526, 547, 0, 547, 0, 587]

theorem paths_eq : openPaths subDepth (top 112) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 112) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 6 10 15 18 21 25 27 29 30 33 36 40 41 42 45 49 51 55 58 59 60 62 63 64
  67 69 72 76 78 80 81 85 87 89 90 94 97 101 104 107 111 116 119 120 121 124
  126 129 132 137 139 143 145 149 153 157 159 161 162 165 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 112) :=
  covered_of_runs_from hV (top_valid 112) paths_eq (by decide) (by decide)
    (fun i hi => a62 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part112
