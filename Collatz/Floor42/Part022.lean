import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 22 of 171 (112 runs). -/

namespace Collatz.Floor42.Part022

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  160, 352, 224, 480, 16, 272, 400, 80, 336, 112, 240, 496, 130, 386, 66, 322, 194, 34, 290, 418,
  18, 274, 146, 466, 6, 134, 390, 70, 326, 198, 454, 38, 294, 166, 422, 102, 358, 230, 486, 22,
  278, 150, 406, 86, 214, 470, 14, 270, 142, 398, 78, 334, 462, 110, 238, 494]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  350, 0, 352, 382, 0, 354, 546, 547, 0, 0, 371, 359, 747, 0, 744, 535, 545, 0, 546, 0, 561, 378,
  369, 0, 0, 541, 546, 355, 0, 356, 0, 360, 355, 552, 0, 545, 530, 0, 548, 349, 353, 0, 0, 561,
  567, 725, 0, 727, 537, 533, 0, 345, 0, 377, 569, 561, 0, 352, 0, 357, 0, 593, 543, 345, 0, 355,
  355, 347, 0, 364, 0, 355, 0, 376, 369, 362, 360, 0, 0, 553, 541, 742, 0, 755, 546, 538, 0, 0,
  384, 366, 536, 0, 547, 734, 747, 0, 0, 568, 552, 732, 0, 740, 905, 944, 0, 0, 565, 531, 721, 0,
  759, 536, 549, 0, 0, 363, 366, 573, 0, 549, 346, 357, 0, 0, 758, 739, 559, 0, 525, 372, 356, 0,
  350, 0, 361, 530, 541, 0, 749, 731, 0, 0, 551, 598, 356, 0, 355, 580, 545, 0, 0, 349, 356, 561,
  0, 529, 0, 356, 358, 340, 361, 0, 352, 0, 362, 546, 555, 0]

theorem paths_eq : openPaths subDepth (top 22) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 22) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 7 11 14 15 18 21 25 27 32 35 38 40 44 45 47 48 51 54 57 61 63 67 73 76
  80 81 83 84 88 90 93 94 97 99 101 102 103 106 108 110 111 115 117 120 124
  125 126 129 134 136 138 139 142 144 147 151 153 157 160 165 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 22) :=
  covered_of_runs_from hV (top_valid 22) paths_eq (by decide) (by decide)
    (fun i hi => a62 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part022
