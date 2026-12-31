import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 35 of 171 (112 runs). -/

namespace Collatz.Floor42.Part035

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  324, 196, 452, 36, 292, 100, 228, 484, 52, 180, 436, 372, 322, 194, 450, 34, 290, 162, 98, 354,
  226, 482, 298, 170, 426, 106, 362, 234, 490, 26, 282, 154, 410, 90, 346, 218, 58, 314, 186, 442,
  122, 378, 250, 506, 166, 358, 230, 486, 22, 278, 406, 86, 342, 118, 246, 502]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  370, 347, 0, 0, 555, 535, 357, 0, 396, 585, 536, 0, 0, 374, 353, 0, 556, 547, 736, 727, 0, 0,
  586, 527, 0, 364, 353, 358, 391, 0, 0, 560, 531, 345, 360, 0, 0, 357, 368, 564, 0, 536, 360, 358,
  0, 0, 543, 536, 355, 0, 359, 354, 354, 0, 524, 0, 567, 347, 376, 0, 0, 752, 739, 541, 0, 612, 0,
  349, 367, 557, 0, 541, 346, 357, 0, 0, 557, 539, 751, 0, 725, 552, 545, 0, 0, 368, 364, 565, 0,
  533, 775, 747, 0, 0, 536, 539, 344, 0, 345, 539, 564, 0, 0, 377, 375, 368, 0, 363, 0, 746, 726,
  538, 0, 587, 366, 360, 0, 0, 517, 557, 914, 0, 931, 733, 749, 0, 0, 733, 732, 568, 0, 555, 0,
  345, 390, 0, 359, 348, 568, 0, 554, 358, 377, 0, 0, 722, 782, 543, 0, 564, 0, 568, 543, 371, 0,
  340, 543, 556, 0, 0, 357, 353, 350, 362, 0, 0, 536, 552]

theorem paths_eq : openPaths subDepth (top 35) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 35) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 6 9 13 16 18 19 22 25 28 32 34 39 42 46 48 52 56 58 62 63 67 69 72 76
  78 80 81 85 87 90 91 94 96 99 103 107 110 111 114 118 120 122 123 124 127
  128 129 133 137 140 142 146 147 151 153 156 160 163 167 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 35) :=
  covered_of_runs_from hV (top_valid 35) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part035
